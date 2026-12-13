(* ========================================================================= *)
(* Isomorphisms and automorphisms of Weierstrass curves, and the             *)
(* j-invariant.                                                              *)
(*                                                                           *)
(* The admissible changes of variables (u,r,s,t), u nonzero, form a group    *)
(* ec_cov_group f acting on Weierstrass curves on the right (EC_COV_GROUP,   *)
(* EC_COV_MUL, EC_COV_INV). Two curves are isomorphic (ec_isomorphic) if a   *)
(* change of variables takes one to the other. This is an equivalence        *)
(* relation that preserves nonsingularity and j (EC_ISOMORPHIC_REFL,         *)
(* EC_ISOMORPHIC_SYM, EC_ISOMORPHIC_TRANS, EC_ISOMORPHIC_JINV). The          *)
(* automorphisms ec_aut E are the changes of variables fixing E. They form a *)
(* subgroup ec_aut_group E, conjugate for isomorphic curves (EC_AUT_CONJ,    *)
(* EC_AUT_ISOMORPHIC). It contains [1] and [-1] (EC_AUT_ID_NEG) and acts on  *)
(* the points by group automorphisms (EC_AUT_POINTS).                        *)
(*                                                                           *)
(* Normal forms: y^2 = x^3 + A x + B if the characteristic is not 2 or 3     *)
(* (EC_SHORT_FORM); y^2 = x^3 + b2 x^2 + b6 (j <> 0) or                      *)
(* y^2 = x^3 + b4 x + b6 (j = 0) in characteristic 3 (EC_CHAR3_FORM);        *)
(* y^2 + x y = x^3 + b2 x^2 + b6 (j <> 0) or y^2 + b3 y = x^3 + b4 x + b6    *)
(* (j = 0) in characteristic 2 (EC_CHAR2_FORM). Their automorphisms are      *)
(* found explicitly (EC_AUT_SHORT, EC_AUT_CHAR3_J, EC_AUT_CHAR3_0,           *)
(* EC_AUT_CHAR2_J, EC_AUT_CHAR2_0).                                          *)
(*                                                                           *)
(* Every element of a field is the j-invariant of a nonsingular curve        *)
(* (EC_JINV_EXISTS). Over an algebraically closed field two nonsingular      *)
(* curves are isomorphic if and only if they have the same j-invariant       *)
(* (EC_JINV_ISOMORPHIC).                                                     *)
(*                                                                           *)
(* If j is not 0 or 1728, the only automorphisms are [1] and [-1], over any  *)
(* field (EC_AUT_GENERIC). Over an algebraically closed field the number of  *)
(* automorphisms is 2 if j is not 0 or 1728. Otherwise it is 24 in           *)
(* characteristic 2, 12 in characteristic 3, 6 if j = 0 and 4 if j = 1728    *)
(* (EC_AUT_CARD). The group is cyclic except when j = 0 in characteristic 2  *)
(* or 3 (EC_AUT_CYCLIC, EC_AUT_INTEGER_MOD_GROUP), and in those cases it is  *)
(* not abelian (EC_AUT_NONABELIAN).                                          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/minimal.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecjinv_iface = !the_interface;;
let ellport_ecjinv_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Changes of variables, isomorphism and automorphisms.                      *)
(* ------------------------------------------------------------------------- *)

(* The admissible changes of variables over f: u a unit, r, s, t in f.       *)

let ec_covs = new_definition
 `ec_covs (f:A ring) =
        {(u,r,s,t) | u IN ring_carrier f /\ ~(u = ring_0 f) /\
                     r IN ring_carrier f /\ s IN ring_carrier f /\
                     t IN ring_carrier f}`;;

(* Composition, matching EC_COV_COMPOSE:                                     *)
(* ec_cov (ec_cov E g) h = ec_cov E (ec_cov_mul f g h).                      *)

let ec_cov_mul = define
 `ec_cov_mul (f:A ring) (u1:A,r1:A,s1:A,t1:A) (u2:A,r2:A,s2:A,t2:A) =
        (ring_mul f u1 u2,
         ring_add f r1 (ring_mul f (ring_pow f u1 2) r2),
         ring_add f s1 (ring_mul f u1 s2),
         ring_add f t1
          (ring_add f (ring_mul f (ring_pow f u1 2) (ring_mul f s1 r2))
                      (ring_mul f (ring_pow f u1 3) t2)))`;;

(* The inverse, matching EC_COV_INVERSE.                                     *)

let ec_cov_inv = define
 `ec_cov_inv (f:A ring) (u:A,r:A,s:A,t:A) =
        (ring_inv f u,
         ring_neg f (ring_mul f r (ring_pow f (ring_inv f u) 2)),
         ring_neg f (ring_mul f s (ring_inv f u)),
         ring_mul f (ring_sub f (ring_mul f r s) t)
                    (ring_pow f (ring_inv f u) 3))`;;

let ec_cov_group = new_definition
 `ec_cov_group (f:A ring) =
        group(ec_covs f,(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
              ec_cov_inv f,ec_cov_mul f)`;;

(* Isomorphism of Weierstrass curves: some admissible change of variables    *)
(* takes one to the other.                                                   *)

let ec_isomorphic = define
 `ec_isomorphic (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (f',b1,b2,b3,b4,b6) <=>
        ?u r s t. (u,r,s,t) IN ec_covs f /\
                  ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f',b1,b2,b3,b4,b6)`;;

(* The automorphisms: changes of variables fixing the curve, as a set and    *)
(* as a subgroup of ec_cov_group f.                                          *)

let ec_aut = define
 `ec_aut (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        {(u,r,s,t) | (u,r,s,t) IN ec_covs f /\
                     ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) =
                     (f,a1,a2,a3,a4,a6)}`;;

let ec_aut_group = define
 `ec_aut_group (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        subgroup_generated (ec_cov_group f) (ec_aut(f,a1,a2,a3,a4,a6))`;;

(* ------------------------------------------------------------------------- *)
(* Membership in ec_covs and ec_aut.                                         *)
(* ------------------------------------------------------------------------- *)

let IN_EC_COVS = prove
 (`!f u r s t:A.
        (u,r,s,t) IN ec_covs f <=>
        u IN ring_carrier f /\ ~(u = ring_0 f) /\
        r IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f`,
  REWRITE_TAC[ec_covs; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let IN_EC_AUT = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) <=>
        (u,r,s,t) IN ec_covs f /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,a1,a2,a3,a4,a6)`,
  REWRITE_TAC[ec_aut; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let IN_EC_AUT_GEN = prove
 (`!f a1 a2 a3 a4 a6 g:A#A#A#A.
        g IN ec_aut(f,a1,a2,a3,a4,a6) <=>
        g IN ec_covs f /\ ec_cov(f,a1,a2,a3,a4,a6) g = (f,a1,a2,a3,a4,a6)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_AUT]);;

(* ------------------------------------------------------------------------- *)
(* The group of changes of variables.                                        *)
(* ------------------------------------------------------------------------- *)

let EC_COVS_ID = prove
 (`!f:A ring.
        field f ==> (ring_1 f,ring_0 f,ring_0 f,ring_0 f) IN ec_covs f`,
  SIMP_TAC[IN_EC_COVS; RING_0; RING_1; FIELD_NONTRIVIAL]);;

let EC_COVS_INV = prove
 (`!f g:A#A#A#A.
        field f /\ g IN ec_covs f ==> ec_cov_inv f g IN ec_covs f`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS; ec_cov_inv] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let EC_COVS_MUL = prove
 (`!f g h:A#A#A#A.
        field f /\ g IN ec_covs f /\ h IN ec_covs f
        ==> ec_cov_mul f g h IN ec_covs f`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS; ec_cov_mul] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let EC_COV_GROUP = prove
 (`!f:A ring.
        field f
        ==> group_carrier(ec_cov_group f) = ec_covs f /\
            group_id(ec_cov_group f) = (ring_1 f,ring_0 f,ring_0 f,ring_0 f) /\
            group_inv(ec_cov_group f) = ec_cov_inv f /\
            group_mul(ec_cov_group f) = ec_cov_mul f`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl ec_cov_group)))))
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[GSYM ec_cov_group] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[EC_COVS_ID; EC_COVS_INV; EC_COVS_MUL] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS; ec_cov_mul; ec_cov_inv;
                PAIR_EQ] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN RING_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN RING_TAC;
      MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul f u (ring_inv f u) = ring_1 (f:A ring)`
      MP_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv f u IN ring_carrier (f:A ring)` MP_TAC THENL
       [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      SPEC_TAC(`ring_inv f u:A`,`v:A`) THEN GEN_TAC THEN
      REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN RING_TAC];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[group_carrier; group_id; group_inv; group_mul]]);;

(* ------------------------------------------------------------------------- *)
(* The action on curves.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_COV_COEFFS = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_covs f
        ==> ?b1 b2 b3 b4 b6.
              ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6) /\
              b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
              b3 IN ring_carrier f /\ b4 IN ring_carrier f /\
              b6 IN ring_carrier f`,
  REWRITE_TAC[IN_EC_COVS] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov] THEN
  W(fun (asl,w) -> MAP_EVERY EXISTS_TAC
     (tl(striplist dest_pair (lhand(lhand(snd(strip_exists w))))))) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let EC_COV_MUL = prove
 (`!f a1 a2 a3 a4 a6:A g h.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ec_covs f /\ h IN ec_covs f
        ==> ec_cov (ec_cov(f,a1,a2,a3,a4,a6) g) h =
            ec_cov(f,a1,a2,a3,a4,a6) (ec_cov_mul f g h)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS; ec_cov_mul] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_COV_COMPOSE THEN
  ASM_REWRITE_TAC[]);;

let EC_COV_INV = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ec_covs f
        ==> ec_cov_inv f g IN ec_covs f /\
            ec_cov (ec_cov(f,a1,a2,a3,a4,a6) g) (ec_cov_inv f g) =
            (f,a1,a2,a3,a4,a6)`,
  SIMP_TAC[EC_COVS_INV] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_COVS; ec_cov_inv] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EC_COV_INVERSE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The changes of variables act on the curves over f. The action is on the   *)
(* right (EC_COV_MUL), so it is a group action of the opposite group. The    *)
(* automorphisms of E form its stabilizer, and the curves isomorphic to E    *)
(* its orbit.                                                                *)
(* ------------------------------------------------------------------------- *)

let EC_COV_GROUP_ACTION = prove
 (`!f:A ring.
        field f
        ==> group_action (opposite_group(ec_cov_group f))
             ({f} CROSS ring_carrier f CROSS ring_carrier f CROSS
              ring_carrier f CROSS ring_carrier f CROSS ring_carrier f)
             (\g E. ec_cov E g)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_action; OPPOSITE_GROUP; EC_COV_GROUP] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_SING] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o rhs o concl)) THENL
   [W(MP_TAC o PART_MATCH (lhs o lhand o snd o strip_exists o rand)
      EC_COV_COEFFS o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_CROSS; IN_SING];
    ASM_SIMP_TAC[EC_COV_ID];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EC_COV_MUL THEN ASM_REWRITE_TAC[]]);;

let EC_AUT_GROUP_STABILIZER = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f
        ==> ec_aut(f,a1,a2,a3,a4,a6) =
            group_stabilizer (opposite_group(ec_cov_group f))
             (\g E. ec_cov E g) (f,a1,a2,a3,a4,a6)`,
  SIMP_TAC[group_stabilizer; OPPOSITE_GROUP; EC_COV_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_EC_AUT_GEN]);;

(* ------------------------------------------------------------------------- *)
(* Automorphisms form a subgroup.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_SUBGROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_aut(f,a1,a2,a3,a4,a6) subgroup_of ec_cov_group f`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM SUBGROUP_OF_OPPOSITE_GROUP] THEN
  ASM_SIMP_TAC[EC_AUT_GROUP_STABILIZER] THEN
  MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
  EXISTS_TAC `{f:A ring} CROSS ring_carrier f CROSS ring_carrier f CROSS
              ring_carrier f CROSS ring_carrier f CROSS ring_carrier f` THEN
  ASM_SIMP_TAC[EC_COV_GROUP_ACTION; IN_CROSS; IN_SING]);;

let EC_AUT_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> group_carrier(ec_aut_group(f,a1,a2,a3,a4,a6)) =
            ec_aut(f,a1,a2,a3,a4,a6) /\
            group_id(ec_aut_group(f,a1,a2,a3,a4,a6)) =
            (ring_1 f,ring_0 f,ring_0 f,ring_0 f) /\
            group_inv(ec_aut_group(f,a1,a2,a3,a4,a6)) = ec_cov_inv f /\
            group_mul(ec_aut_group(f,a1,a2,a3,a4,a6)) = ec_cov_mul f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_aut_group] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; EC_AUT_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED; EC_COV_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphism of curves is an equivalence relation and preserves j.         *)
(* ------------------------------------------------------------------------- *)

let EC_ISOMORPHIC_ALT = prove
 (`!f a1 a2 a3 a4 a6 f' b1 b2 b3 b4 b6:A.
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f',b1,b2,b3,b4,b6) <=>
        ?g. g IN ec_covs f /\
            ec_cov(f,a1,a2,a3,a4,a6) g = (f',b1,b2,b3,b4,b6)`,
  REWRITE_TAC[ec_isomorphic; EXISTS_PAIR_THM]);;

let EC_ISOMORPHIC_COEFFS = prove
 (`!f a1 a2 a3 a4 a6 f' b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f',b1,b2,b3,b4,b6)
        ==> f' = f /\
            b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
            b3 IN ring_carrier f /\ b4 IN ring_carrier f /\
            b6 IN ring_carrier f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_isomorphic] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_COEFFS) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]);;

let EC_ISOMORPHIC_GROUP_ORBIT = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_isomorphic(f,a1,a2,a3,a4,a6) =
            group_orbit (opposite_group(ec_cov_group f))
             ({f} CROSS ring_carrier f CROSS ring_carrier f CROSS
              ring_carrier f CROSS ring_carrier f CROSS ring_carrier f)
             (\g E. ec_cov E g) (f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`f':A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`] THEN
  ASM_SIMP_TAC[group_orbit; OPPOSITE_GROUP; EC_COV_GROUP; IN_CROSS; IN_SING;
               GSYM EC_ISOMORPHIC_ALT] THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `f':A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_ISOMORPHIC_COEFFS) THEN
  ASM_SIMP_TAC[]);;

let EC_ISOMORPHIC_REFL = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_isomorphic (f,a1,a2,a3,a4,a6) (f,a1,a2,a3,a4,a6)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EC_ISOMORPHIC_GROUP_ORBIT] THEN
  MATCH_MP_TAC GROUP_ORBIT_REFL THEN
  ASM_SIMP_TAC[EC_COV_GROUP_ACTION; IN_CROSS; IN_SING]);;

let EC_ISOMORPHIC_SYM = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6)
        ==> ec_isomorphic (f,b1,b2,b3,b4,b6) (f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_ISOMORPHIC_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_isomorphic (f,a1,a2,a3,a4,a6) (f:A ring,b1,b2,b3,b4,b6)` THEN
  ASM_SIMP_TAC[EC_ISOMORPHIC_GROUP_ORBIT] THEN
  ASM_MESON_TAC[GROUP_ORBIT_SYM; EC_COV_GROUP_ACTION]);;

let EC_ISOMORPHIC_TRANS = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 c1 c2 c3 c4 c6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6) /\
        ec_isomorphic (f,b1,b2,b3,b4,b6) (f,c1,c2,c3,c4,c6)
        ==> ec_isomorphic (f,a1,a2,a3,a4,a6) (f,c1,c2,c3,c4,c6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_ISOMORPHIC_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_isomorphic (f,b1,b2,b3,b4,b6) (f:A ring,c1,c2,c3,c4,c6)` THEN
  UNDISCH_TAC
   `ec_isomorphic (f,a1,a2,a3,a4,a6) (f:A ring,b1,b2,b3,b4,b6)` THEN
  ASM_SIMP_TAC[EC_ISOMORPHIC_GROUP_ORBIT] THEN
  ASM_SMT_TAC[GROUP_ORBIT_TRANS; EC_COV_GROUP_ACTION]);;

let EC_ISOMORPHIC_JINV = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6)
        ==> ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
            ec_jinv(f,b1,b2,b3,b4,b6) = ec_jinv(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_isomorphic; IN_EC_COVS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[EC_COV_JINV; EC_COV_INVARIANTS] THEN
  SUBGOAL_THEN `ec_disc(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_INV; RING_POW; FIELD_INV_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Automorphism groups of isomorphic curves are conjugate.                   *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CONJ = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ec_covs f /\
        ec_cov(f,a1,a2,a3,a4,a6) g = (f,b1,b2,b3,b4,b6)
        ==> ec_aut(f,b1,b2,b3,b4,b6) =
            IMAGE (\h. ec_cov_mul f (ec_cov_inv f g) (ec_cov_mul f h g))
                  (ec_aut(f,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
    b4 IN ring_carrier f /\ (b6:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
          EC_ISOMORPHIC_COEFFS) THEN
    REWRITE_TAC[EC_ISOMORPHIC_ALT] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_cov_inv f (g:A#A#A#A) IN ec_covs f /\
    ec_cov(f,b1,b2,b3,b4,b6) (ec_cov_inv f g) = (f,a1,a2,a3,a4,a6)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:A#A#A#A`] EC_COV_INV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h k. h IN ec_covs (f:A ring) /\ k IN ec_covs f
           ==> ec_cov(f,a1,a2,a3,a4,a6) (ec_cov_mul f h k) =
               ec_cov (ec_cov(f,a1,a2,a3,a4,a6) h) k) /\
    (!h k. h IN ec_covs f /\ k IN ec_covs f
           ==> ec_cov(f,b1,b2,b3,b4,b6) (ec_cov_mul f h k) =
               ec_cov (ec_cov(f,b1,b2,b3,b4,b6) h) k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_COV_MUL]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_EC_AUT_GEN] THEN
  X_GEN_TAC `k:A#A#A#A` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC
     `ec_cov_mul f g (ec_cov_mul f k (ec_cov_inv f (g:A#A#A#A)))` THEN
    ASM_SIMP_TAC[EC_COVS_MUL; EC_COVS_INV] THEN
    MP_TAC(ISPECL [`ec_cov_group f:(A#A#A#A)group`; `g:A#A#A#A`;
                   `k:A#A#A#A`]
     (GROUP_RULE
       `group_mul H (group_inv H x)
          (group_mul H (group_mul H x (group_mul H y (group_inv H x))) x) =
        y:A`)) THEN
    ASM_SIMP_TAC[EC_COV_GROUP];
    DISCH_THEN(X_CHOOSE_THEN `h:A#A#A#A`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[EC_COVS_MUL; EC_COVS_INV]]);;

let EC_AUT_ISOMORPHIC = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6)
        ==> ec_aut_group(f,a1,a2,a3,a4,a6) isomorphic_group
            ec_aut_group(f,b1,b2,b3,b4,b6) /\
            (FINITE(ec_aut(f,a1,a2,a3,a4,a6)) <=>
             FINITE(ec_aut(f,b1,b2,b3,b4,b6))) /\
            (FINITE(ec_aut(f,a1,a2,a3,a4,a6))
             ==> CARD(ec_aut(f,a1,a2,a3,a4,a6)) =
                 CARD(ec_aut(f,b1,b2,b3,b4,b6)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EC_ISOMORPHIC_ALT; ec_aut_group] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:A#A#A#A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `g:A#A#A#A`]
        EC_AUT_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ec_cov_inv f (g:A#A#A#A) IN group_carrier(ec_cov_group f) /\
    ec_aut(f,a1,a2,a3,a4,a6) SUBSET group_carrier(ec_cov_group f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_COV_GROUP; EC_COVS_INV; SUBSET; IN_EC_AUT_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\h. ec_cov_mul f (ec_cov_inv f g) (ec_cov_mul f h g))
          (ec_aut(f,a1,a2,a3,a4,a6)) =
    IMAGE (group_conjugation (ec_cov_group f) (ec_cov_inv f (g:A#A#A#A)))
          (ec_aut(f,a1,a2,a3,a4,a6))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IMAGE_EQ THEN REWRITE_TAC[IN_EC_AUT_GEN] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[group_conjugation] THEN
    MP_TAC(ISPECL [`ec_cov_group f:(A#A#A#A)group`; `g:A#A#A#A`]
       GROUP_INV_INV) THEN
    ASM_SIMP_TAC[EC_COV_GROUP];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[isomorphic_group] THEN
    EXISTS_TAC
     `group_conjugation (ec_cov_group f) (ec_cov_inv f (g:A#A#A#A))` THEN
    MATCH_MP_TAC GROUP_ISOMORPHISM_BETWEEN_SUBGROUPS THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_CONJUGATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ec_aut(f,a1,a2,a3,a4,a6) /\ y IN ec_aut(f,a1,a2,a3,a4,a6) /\
          group_conjugation (ec_cov_group f) (ec_cov_inv f g) x =
          group_conjugation (ec_cov_group f) (ec_cov_inv f (g:A#A#A#A)) y
          ==> x = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A#A#A#A`; `y:A#A#A#A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:A#A#A#A) IN group_carrier(ec_cov_group f) /\
      (y:A#A#A#A) IN group_carrier(ec_cov_group f)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ec_cov_group f:(A#A#A#A)group`;
                   `ec_cov_inv f (g:A#A#A#A)`; `x:A#A#A#A`; `y:A#A#A#A`]
       GROUP_CONJUGATION_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP FINITE_IMAGE_INJ_EQ) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The automorphisms [1] and [-1], and the action on points.                 *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_ID_NEG = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ring_1 f,ring_0 f,ring_0 f,ring_0 f) IN
            ec_aut(f,a1,a2,a3,a4,a6) /\
            (ring_neg f (ring_1 f),ring_0 f,ring_neg f a1,ring_neg f a3) IN
            ec_aut(f,a1,a2,a3,a4,a6) /\
            ~((ring_neg f (ring_1 f),ring_0 f,ring_neg f a1,ring_neg f a3) =
              (ring_1 f,ring_0 f,ring_0 f,ring_0 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[IN_EC_AUT] THEN
  ASM_SIMP_TAC[EC_COVS_ID; EC_COV_ID] THEN
  ASM_SIMP_TAC[IN_EC_COVS; RING_NEG; RING_0; RING_1; RING_NEG_EQ_0;
               FIELD_NONTRIVIAL] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_inv f (ring_neg f (ring_1 f)) = ring_neg f (ring_1 (f:A ring))`
    (fun th -> REWRITE_TAC[ec_cov; PAIR_EQ; ring_div] THEN
               SIMP_TAC[RING_INV_POW; RING_NEG; RING_1; th])
    THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN SIMP_TAC[RING_NEG; RING_1] THEN
      RING_TAC;
      REPEAT CONJ_TAC THEN RING_TAC];
    REWRITE_TAC[PAIR_EQ] THEN ASM_SIMP_TAC[RING_NEG_EQ_0] THEN STRIP_TAC THEN
    UNDISCH_TAC `~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 (f:A ring))` THEN
    ASM_REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC]);;

let EC_AUT_POINTS = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> group_automorphism (ec_group(f,a1,a2,a3,a4,a6))
                               (ec_cov_point f g)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_AUT; IN_EC_COVS] THEN
  MAP_EVERY X_GEN_TAC [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                       `u:A`; `r:A`; `s:A`; `t:A`] THEN
  STRIP_TAC THEN REWRITE_TAC[group_automorphism] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_GROUP_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts about fields.                                             *)
(* ------------------------------------------------------------------------- *)

let FIELD_OF_NUM_NZ23 = prove
 (`!f:A ring m n.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3)
        ==> ~(ring_of_num f (2 EXP m * 3 EXP n) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num f 2 = ring_0 (f:A ring)) /\ ~(ring_of_num f 3 = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_SIMP_TAC[RING_CHAR_DIVIDES_PRIME; PRIME_2; PRIME_CONV `prime 3`];
    ASM_SIMP_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_OF_NUM; RING_POW]]);;

let EC_CHAR23_1728 = prove
 (`!f:A ring.
        field f /\ (ring_char f = 2 \/ ring_char f = 3)
        ==> ring_of_num f 1728 = ring_0 f`,
  REWRITE_TAC[RING_OF_NUM_EQ_0] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC DIVIDES_CONV);;

(* ------------------------------------------------------------------------- *)
(* Short forms when 2 and 3 are invertible.                                  *)
(* ------------------------------------------------------------------------- *)

let EC_SHORT_FORM_COV = prove
 (`!f a1 a2 a3 a4 a6 v:A.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        v IN ring_carrier f /\ ring_mul f (ring_of_num f 6) v = ring_1 f
        ==> ec_cov(f,a1,a2,a3,a4,a6)
             (v,
              ring_neg f (ring_mul f (ring_of_num f 3)
                (ring_mul f (ring_pow f v 2) (ec_b2(f,a1,a2,a3,a4,a6)))),
              ring_neg f (ring_mul f (ring_of_num f 3) (ring_mul f v a1)),
              ring_mul f (ring_of_num f 9)
               (ring_mul f (ring_pow f v 3)
                 (ring_sub f
                   (ring_add f (ring_pow f a1 3)
                     (ring_mul f (ring_of_num f 4) (ring_mul f a1 a2)))
                   (ring_mul f (ring_of_num f 12) a3)))) =
            (f,ring_0 f,ring_0 f,ring_0 f,
             ring_neg f
              (ring_mul f (ring_of_num f 27) (ec_c4(f,a1,a2,a3,a4,a6))),
             ring_neg f
              (ring_mul f (ring_of_num f 54) (ec_c6(f,a1,a2,a3,a4,a6))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv f v = ring_of_num f 6:A` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[ec_cov; ec_c4; ec_c6; ec_b2; ec_b4; ec_b6; ring_div;
              PAIR_EQ] THEN
  ASM_SIMP_TAC[RING_INV_POW] THEN
  UNDISCH_THEN `ring_inv f v = ring_of_num f 6:A` (K ALL_TAC) THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_SHORT_FORM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ?g A B. g IN ec_covs f /\
                    A IN ring_carrier f /\ B IN ring_carrier f /\
                    ec_cov(f,a1,a2,a3,a4,a6) g =
                    (f,ring_0 f,ring_0 f,ring_0 f,A,B)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV
   (SPECL [`f:A ring`; `1:num`; `1:num`] FIELD_OF_NUM_NZ23)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `v = ring_inv f (ring_of_num f 6):A` THEN
  SUBGOAL_THEN
   `v IN ring_carrier f /\ ~(v = ring_0 f) /\
    ring_mul f (ring_of_num f 6) v = ring_1 (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_INV_EQ_0; FIELD_MUL_RINV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(v,
      ring_neg f (ring_mul f (ring_of_num f 3)
        (ring_mul f (ring_pow f v 2) (ec_b2(f,a1,a2,a3,a4,a6)))),
      ring_neg f (ring_mul f (ring_of_num f 3) (ring_mul f v a1)),
      ring_mul f (ring_of_num f 9)
       (ring_mul f (ring_pow f v 3)
         (ring_sub f
           (ring_add f (ring_pow f a1 3)
             (ring_mul f (ring_of_num f 4) (ring_mul f a1 a2)))
           (ring_mul f (ring_of_num f 12) a3)))):A#A#A#A`;
    `ring_neg f (ring_mul f (ring_of_num f 27)
       (ec_c4(f,a1,a2,a3,a4,a6))):A`;
    `ring_neg f (ring_mul f (ring_of_num f 54)
       (ec_c6(f,a1,a2,a3,a4,a6))):A`] THEN
  ASM_SIMP_TAC[EC_SHORT_FORM_COV; IN_EC_COVS] THEN
  REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
  REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

let EC_SHORT_INVARIANTS = prove
 (`!f A B:A.
        A IN ring_carrier f /\ B IN ring_carrier f
        ==> ec_c4(f,ring_0 f,ring_0 f,ring_0 f,A,B) =
            ring_neg f (ring_mul f (ring_of_num f 48) A) /\
            ec_c6(f,ring_0 f,ring_0 f,ring_0 f,A,B) =
            ring_neg f (ring_mul f (ring_of_num f 864) B) /\
            ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B) =
            ring_neg f
             (ring_mul f (ring_of_num f 16)
               (ring_add f (ring_mul f (ring_of_num f 4) (ring_pow f A 3))
                           (ring_mul f (ring_of_num f 27) (ring_pow f B 2))))`,
  REWRITE_TAC[ec_c4; ec_c6; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_SHORT_JINV = prove
 (`!f A B A' B':A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        A IN ring_carrier f /\ B IN ring_carrier f /\
        A' IN ring_carrier f /\ B' IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B) = ring_0 f) /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A',B') = ring_0 f)
        ==> (ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,A,B) = ring_0 f <=>
             A = ring_0 f) /\
            (ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,A,B) = ring_of_num f 1728 <=>
             B = ring_0 f) /\
            (ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,A,B) =
             ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,A',B') <=>
             ring_mul f (ring_pow f A 3) (ring_pow f B' 2) =
             ring_mul f (ring_pow f A' 3) (ring_pow f B 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun (m,n) ->
    MP_TAC(CONV_RULE NUM_REDUCE_CONV
     (SPECL [`f:A ring`; mk_small_numeral m; mk_small_numeral n]
            FIELD_OF_NUM_NZ23)))
   [12,3; 10,6; 16,6] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ec_c4(f,ring_0 f,ring_0 f,ring_0 f,A,B) IN ring_carrier f /\
    ec_c4(f,ring_0 f,ring_0 f,ring_0 f,A',B') IN ring_carrier f /\
    ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B) IN ring_carrier f /\
    ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A',B') IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_SHORT_INVARIANTS] THEN REPEAT CONJ_TAC THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ec_jinv] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_DIV_EQ_RMUL; RING_POW; RING_0] THEN
    TRANS_TAC EQ_TRANS `ring_pow f A 3 = ring_0 (f:A ring)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
      MAP_EVERY EXISTS_TAC
       [`f:A ring`; `ring_neg f (ring_of_num f 110592):A`];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   ARITH_EQ]];
    ASM_SIMP_TAC[FIELD_DIV_EQ_RMUL; RING_POW; RING_OF_NUM] THEN
    TRANS_TAC EQ_TRANS `ring_pow f B 2 = ring_0 (f:A ring)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
      MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num f 746496:A`];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   ARITH_EQ]];
    ASM_SIMP_TAC[FIELD_DIV_EQ_DIV; RING_POW] THEN
    MATCH_MP_TAC FIELD_EQ_SCALE_LEMMA THEN
    MAP_EVERY EXISTS_TAC [`f:A ring`; `ring_of_num f 47775744:A`]] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_NEG; RING_POW; RING_MUL;
               RING_0] THEN
  REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A change of variables keeps the discriminant nonzero.                     *)
(* ------------------------------------------------------------------------- *)

let EC_COV_DISC_NZ = prove
 (`!f a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6:A.
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,b1,b2,b3,b4,b6) /\
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f) /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[EC_COV_INVARIANTS] THEN
  SUBGOAL_THEN `ec_disc(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN]]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 3. Here and in characteristic 2 the RING_TAC calls have    *)
(* the characteristic as their only hypothesis: the changes of variables are *)
(* computed for arbitrary parameters (EC_CHAR3_COV, EC_CHAR2_COV) and        *)
(* specialized afterwards.                                                   *)
(* ------------------------------------------------------------------------- *)

let EC_CHAR3_JINV = prove
 (`!f b2 b4 b6:A.
        field f /\ ring_char f = 3 /\
        b2 IN ring_carrier f /\ b4 IN ring_carrier f /\ b6 IN ring_carrier f
        ==> ec_disc(f,ring_0 f,b2,ring_0 f,ring_0 f,b6) =
            ring_neg f (ring_mul f (ring_pow f b2 3) b6) /\
            ec_jinv(f,ring_0 f,b2,ring_0 f,ring_0 f,b6) =
            ring_neg f (ring_div f (ring_pow f b2 3) b6) /\
            ec_disc(f,ring_0 f,ring_0 f,ring_0 f,b4,b6) =
            ring_neg f (ring_pow f b4 3) /\
            ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,b4,b6) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 3 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c4(f,ring_0 f,b2,ring_0 f,ring_0 f,b6:A) = ring_pow f b2 2 /\
    ec_disc(f,ring_0 f,b2,ring_0 f,ring_0 f,b6) =
    ring_neg f (ring_mul f (ring_pow f b2 3) b6) /\
    ec_c4(f,ring_0 f,ring_0 f,ring_0 f,b4,b6) = ring_0 f /\
    ec_disc(f,ring_0 f,ring_0 f,ring_0 f,b4,b6) =
    ring_neg f (ring_pow f b4 3)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ASM_REWRITE_TAC[ec_jinv]] THEN
  CONJ_TAC THENL
   [REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN FIELD_TAC;
    REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; ring_div] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC]);;

let EC_CHAR3_JINV_EQ_0 = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ring_char f = 3 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f <=>
             ring_add f a2 (ring_pow f a1 2) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 3 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c4(f,a1,a2,a3,a4,a6:A) =
    ring_pow f (ring_add f a2 (ring_pow f a1 2)) 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ring_add f a2 (ring_pow f a1 2) IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ec_jinv; FIELD_DIV_EQ_0; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ]);;

let EC_CHAR3_COV = prove
 (`!f a1 a2 a3 a4 a6 r:A.
        ring_char f = 3 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\ r IN ring_carrier f
        ==> ?b6. b6 IN ring_carrier f /\
                 ec_cov(f,a1,a2,a3,a4,a6)
                  (ring_1 f,r,a1,ring_add f a3 (ring_mul f a1 r)) =
                 (f,ring_0 f,ring_add f a2 (ring_pow f a1 2),ring_0 f,
                  ring_sub f (ring_sub f a4 (ring_mul f a1 a3))
                             (ring_mul f r (ring_add f a2 (ring_pow f a1 2))),
                  b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 3 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_add f
     (ring_add f
       (ring_add f (ring_add f a6 (ring_pow f a3 2))
                   (ring_mul f r (ring_sub f a4 (ring_mul f a1 a3))))
       (ring_mul f (ring_pow f r 2) (ring_add f a2 (ring_pow f a1 2))))
     (ring_pow f r 3):A` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_CHAR3_FORM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ring_char f = 3 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f)
             ==> ?g b2 b6. g IN ec_covs f /\
                           b2 IN ring_carrier f /\ b6 IN ring_carrier f /\
                           ~(b2 = ring_0 f) /\ ~(b6 = ring_0 f) /\
                           ec_cov(f,a1,a2,a3,a4,a6) g =
                           (f,ring_0 f,b2,ring_0 f,ring_0 f,b6)) /\
            (ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f
             ==> ?g b4 b6. g IN ec_covs f /\
                           b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
                           ~(b4 = ring_0 f) /\
                           ec_cov(f,a1,a2,a3,a4,a6) g =
                           (f,ring_0 f,ring_0 f,ring_0 f,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EC_CHAR3_JINV_EQ_0] THEN
  ABBREV_TAC `c2 = ring_add f a2 (ring_pow f a1 2):A` THEN
  ABBREV_TAC `c4 = ring_sub f a4 (ring_mul f a1 a3):A` THEN
  SUBGOAL_THEN `c2 IN ring_carrier f /\ c4 IN ring_carrier (f:A ring)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c2"; "c4"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [ABBREV_TAC `r = ring_div f c4 c2:A` THEN
    SUBGOAL_THEN `r IN ring_carrier f /\ ring_mul f r c2 = (c4:A)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ASM_SIMP_TAC[RING_DIV; FIELD_DIV_RMUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `r:A`]
       EC_CHAR3_COV) THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN
    DISCH_THEN(X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] EC_COV_DISC_NZ)) THEN
    ASM_SIMP_TAC[RING_1; RING_ADD; RING_MUL; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`f:A ring`; `c2:A`; `c2:A`; `b6:A`] EC_CHAR3_JINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 ARITH_EQ; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(ring_1 f,r,a1,ring_add f a3 (ring_mul f a1 r)):A#A#A#A`;
      `c2:A`; `b6:A`] THEN
    ASM_SIMP_TAC[IN_EC_COVS; RING_1; RING_ADD; RING_MUL; FIELD_NONTRIVIAL];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_0 f:A`] EC_CHAR3_COV) THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_SUB_RZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] EC_COV_DISC_NZ)) THEN
    ASM_SIMP_TAC[RING_1; RING_0; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`f:A ring`; `c4:A`; `c4:A`; `b6:A`] EC_CHAR3_JINV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; ARITH_EQ] THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(ring_1 f,ring_0 f,a1,a3):A#A#A#A`; `c4:A`; `b6:A`] THEN
    ASM_SIMP_TAC[IN_EC_COVS; RING_1; RING_0; FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 2.                                                         *)
(* ------------------------------------------------------------------------- *)

let EC_CHAR2_JINV = prove
 (`!f b2 b3 b4 b6:A.
        field f /\ ring_char f = 2 /\
        b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f
        ==> ec_disc(f,ring_1 f,b2,ring_0 f,ring_0 f,b6) = b6 /\
            ec_jinv(f,ring_1 f,b2,ring_0 f,ring_0 f,b6) = ring_inv f b6 /\
            ec_disc(f,ring_0 f,ring_0 f,b3,b4,b6) = ring_pow f b3 4 /\
            ec_jinv(f,ring_0 f,ring_0 f,b3,b4,b6) = ring_0 f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_c4(f,ring_1 f,b2,ring_0 f,ring_0 f,b6:A) = ring_1 f /\
    ec_disc(f,ring_1 f,b2,ring_0 f,ring_0 f,b6) = b6 /\
    ec_c4(f,ring_0 f,ring_0 f,b3,b4,b6) = ring_0 f /\
    ec_disc(f,ring_0 f,ring_0 f,b3,b4,b6) = ring_pow f b3 4`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THEN RING_TAC;
    ASM_REWRITE_TAC[ec_jinv]] THEN
  ASM_SIMP_TAC[RING_POW_ONE; RING_1_DIV; RING_POW_ZERO; ARITH_EQ] THEN
  REWRITE_TAC[ring_div] THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN RING_CARRIER_TAC);;

let EC_CHAR2_JINV_EQ_0 = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ring_char f = 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f <=> a1 = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  SUBGOAL_THEN `ec_c4(f,a1,a2,a3,a4,a6:A) = ring_pow f a1 4` ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_b2; ec_b4] THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ec_disc(f,a1,a2,a3,a4,a6) IN ring_carrier (f:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ec_jinv; FIELD_DIV_EQ_0; RING_POW;
               INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               ARITH_EQ]);;

let EC_CHAR2_COV = prove
 (`!f a1 a2 a3 a4 a6 r t:A.
        ring_char f = 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        r IN ring_carrier f /\ t IN ring_carrier f
        ==> ?b6. b6 IN ring_carrier f /\
                 ec_cov(f,a1,a2,a3,a4,a6) (ring_1 f,r,ring_0 f,t) =
                 (f,a1,ring_add f a2 r,ring_add f a3 (ring_mul f r a1),
                  ring_add f (ring_add f a4 (ring_mul f t a1))
                             (ring_pow f r 2),
                  b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2 = ring_0 (f:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_NUM_CHAR]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_add f
     (ring_add f
       (ring_add f
         (ring_add f (ring_add f (ring_add f a6 (ring_mul f r a4))
                                 (ring_mul f (ring_pow f r 2) a2))
                     (ring_pow f r 3))
         (ring_mul f t a3))
       (ring_pow f t 2))
     (ring_mul f r (ring_mul f t a1)):A` THEN
  CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  REWRITE_TAC[ec_cov; ring_div; RING_POW_ONE; RING_INV_1; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let EC_CHAR2_FORM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ ring_char f = 2 /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f)
             ==> ?g b2 b6. g IN ec_covs f /\
                           b2 IN ring_carrier f /\ b6 IN ring_carrier f /\
                           ~(b6 = ring_0 f) /\
                           ec_cov(f,a1,a2,a3,a4,a6) g =
                           (f,ring_1 f,b2,ring_0 f,ring_0 f,b6)) /\
            (ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f
             ==> ?g b3 b4 b6. g IN ec_covs f /\
                              b3 IN ring_carrier f /\ b4 IN ring_carrier f /\
                              b6 IN ring_carrier f /\ ~(b3 = ring_0 f) /\
                              ec_cov(f,a1,a2,a3,a4,a6) g =
                              (f,ring_0 f,ring_0 f,b3,b4,b6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[EC_CHAR2_JINV_EQ_0] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `?e2 e3 e4 e6:A.
        e2 IN ring_carrier f /\ e3 IN ring_carrier f /\
        e4 IN ring_carrier f /\ e6 IN ring_carrier f /\
        ec_cov(f,a1,a2,a3,a4,a6) (a1,ring_0 f,ring_0 f,ring_0 f) =
        (f,ring_1 f,e2,e3,e4,e6)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_div f a2 (ring_pow f a1 2):A`;
        `ring_div f a3 (ring_pow f a1 3):A`;
        `ring_div f a4 (ring_pow f a1 4):A`;
        `ring_div f a6 (ring_pow f a1 6):A`] THEN
      ASM_SIMP_TAC[EC_COV_SCALE; RING_DIV; RING_POW; PAIR_EQ] THEN
      ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV];
      ALL_TAC] THEN
    ABBREV_TAC `r = ring_neg f e3:A` THEN
    ABBREV_TAC `t = ring_neg f (ring_add f e4 (ring_pow f r 2)):A` THEN
    SUBGOAL_THEN `r IN ring_carrier f /\ t IN ring_carrier (f:A ring)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["t"; "r"] THEN CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `e2:A`; `e3:A`; `e4:A`; `e6:A`;
                   `r:A`; `t:A`] EC_CHAR2_COV) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    SUBGOAL_THEN
     `ring_add f e3 (ring_mul f r (ring_1 f)) = ring_0 f /\
      ring_add f (ring_add f e4 (ring_mul f t (ring_1 f))) (ring_pow f r 2) =
      ring_0 (f:A ring)`
    (fun th -> REWRITE_TAC[th]) THENL
     [MAP_EVERY EXPAND_TAC ["t"; "r"] THEN CONJ_TAC THEN RING_TAC;
      DISCH_THEN(X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `a1:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                   `ring_1 f:A`; `r:A`; `ring_0 f:A`; `t:A`]
       EC_COV_COMPOSE) THEN
    ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL; RING_MUL_RID;
                 RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_POW; RING_MUL] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] EC_COV_DISC_NZ)) THEN
    ASM_SIMP_TAC[RING_0; RING_MUL; RING_POW] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_add f e2 r:A`; `b6:A`; `b6:A`; `b6:A`]
       EC_CHAR2_JINV) THEN
    ASM_SIMP_TAC[RING_ADD] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(a1,ring_mul f (ring_pow f a1 2) r,ring_0 f,
        ring_mul f (ring_pow f a1 3) t):A#A#A#A`;
      `ring_add f e2 r:A`; `b6:A`] THEN
    ASM_SIMP_TAC[IN_EC_COVS; RING_0; RING_ADD; RING_MUL; RING_POW];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_neg f a2:A`; `ring_0 f:A`] EC_CHAR2_COV) THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD_RNEG; RING_MUL_RZERO;
                 RING_MUL_LZERO; RING_ADD_RZERO; RING_POW] THEN
    DISCH_THEN(X_CHOOSE_THEN `b6:A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] EC_COV_DISC_NZ)) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; FIELD_NONTRIVIAL] THEN
    MP_TAC(ISPECL [`f:A ring`; `a3:A`; `a3:A`;
                   `ring_add f a4 (ring_pow f (ring_neg f a2) 2):A`; `b6:A`]
       EC_CHAR2_JINV) THEN
    ASM_SIMP_TAC[RING_ADD; RING_POW; RING_NEG] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 ARITH_EQ] THEN
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(ring_1 f,ring_neg f a2,ring_0 f,ring_0 f):A#A#A#A`; `a3:A`;
      `ring_add f a4 (ring_pow f (ring_neg f a2) 2):A`; `b6:A`] THEN
    ASM_SIMP_TAC[IN_EC_COVS; RING_0; RING_1; RING_NEG; RING_ADD; RING_POW;
                 FIELD_NONTRIVIAL]]);;

(* ------------------------------------------------------------------------- *)
(* The polynomial x^n + a x - b: degree n, roots and derivative.             *)
(* ------------------------------------------------------------------------- *)

let POLY_XPOW_LIN_EXISTS = prove
 (`!f n a b:A.
        ~(ring_1 f = ring_0 f) /\ ~(n = 0) /\ (n = 1 ==> a = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ?p. p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p = n /\
                !x. x IN ring_carrier f
                    ==> (poly_eval f p x = ring_0 f <=>
                         ring_add f (ring_pow f x n) (ring_mul f a x) = b) /\
                        poly_eval f (poly_deriv f p) x =
                        ring_add f (ring_mul f (ring_of_num f n)
                                               (ring_pow f x (n - 1))) a`,
  let pth = prove
   (`!(f:A ring) k. ring_polynomial f (poly_pow f (poly_var f (one:1)) k)`,
    SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR]) in
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `poly_sub f (poly_add f (poly_pow f (poly_var f one) n)
                           (poly_mul f (poly_const f a) (poly_var f one)))
               (poly_const f b):(1->num)->A` THEN
  REWRITE_TAC[IN_POLY_RING_UNIV] THEN
  ASM_SIMP_TAC[RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_ADD; pth;
               RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
               RING_POLYNOMIAL_VAR] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC POLY_DEG_EQ_COEFF THEN
    ASM_SIMP_TAC[RING_POWERSERIES_SUB; RING_POWERSERIES_ADD;
                 RING_POWERSERIES_POW; RING_POWERSERIES_MUL;
                 RING_POWERSERIES_CONST; RING_POWERSERIES_VAR;
                 COEFF_POLY_SUB; COEFF_POLY_ADD; COEFF_POLY_VARPOW;
                 COEFF_POLY_LMUL; COEFF_POLY_VAR; COEFF_POLY_CONST] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN ASM_CASES_TAC `(k:num) <= n` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(k:num = n) /\ ~(k = 1) /\ ~(k = 0)` STRIP_ASSUME_TAC
      THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_SUB_REFL; RING_0];
      ASM_CASES_TAC `n:num = 1` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_RZERO;
                   RING_SUB_RZERO; RING_1; RING_0]];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_ADD; POLY_EVAL_POW;
                   POLY_EVAL_MUL; POLY_EVAL_VAR; POLY_EVAL_CONST;
                   RING_POLYNOMIAL_ADD; pth; RING_POLYNOMIAL_MUL;
                   RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_ADD; RING_POW; RING_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_DERIV_SUB; POLY_DERIV_ADD; POLY_DERIV_VAR_POW;
                 POLY_DERIV_CMUL; POLY_DERIV_VAR; POLY_DERIV_CONST;
                 RING_POWERSERIES_SUB; RING_POWERSERIES_ADD;
                 RING_POWERSERIES_POW; RING_POWERSERIES_MUL;
                 RING_POWERSERIES_CONST; RING_POWERSERIES_VAR] THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_ADD; POLY_EVAL_POW; POLY_EVAL_MUL;
                 POLY_EVAL_VAR; POLY_EVAL_CONST; POLY_EVAL_0;
                 RING_POLYNOMIAL_SUB; RING_POLYNOMIAL_ADD; pth;
                 RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_CONST;
                 RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_0; RING_OF_NUM;
                 RING_1] THEN
    SUBGOAL_THEN
     `ring_mul f (ring_of_num f n) (ring_pow f x (n - 1)):A IN
      ring_carrier f`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_SUB_RZERO; RING_ADD]]);;

let ALGCLOSED_XPOW_LIN_ROOT = prove
 (`!f n a b:A.
        algebraically_closed_field f /\
        ~(n = 0) /\ (n = 1 ==> a = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ?x. x IN ring_carrier f /\
                ring_add f (ring_pow f x n) (ring_mul f a x) = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `n:num`; `a:A`; `b:A`] POLY_XPOW_LIN_EXISTS) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:(1->num)->A` o CONJUNCT2 o
    GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_SIMP_TAC[]);;

let FIELD_XPOW_LIN_ROOTS_LE = prove
 (`!f n a b:A.
        field f /\ ~(n = 0) /\ (n = 1 ==> a = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> FINITE {x | x IN ring_carrier f /\
                        ring_add f (ring_pow f x n) (ring_mul f a x) = b} /\
            CARD {x | x IN ring_carrier f /\
                      ring_add f (ring_pow f x n) (ring_mul f a x) = b}
            <= n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `n:num`; `a:A`; `b:A`] POLY_XPOW_LIN_EXISTS) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier f /\
         ring_add f (ring_pow f x n) (ring_mul f a x) = b} =
    {x | x IN ring_carrier f /\ poly_eval f (p:(1->num)->A) x = ring_0 f}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`] POLY_ROOT_BOUND) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_THEN MATCH_MP_TAC THEN
  DISCH_TAC THEN UNDISCH_TAC `poly_deg f (p:(1->num)->A) = n` THEN
  ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ASM_ARITH_TAC);;

let ALGCLOSED_XPOW_LIN_ROOTS = prove
 (`!f n a b:A.
        algebraically_closed_field f /\
        ~(n = 0) /\ (n = 1 ==> a = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        (!x. x IN ring_carrier f /\
             ring_add f (ring_pow f x n) (ring_mul f a x) = b
             ==> ~(ring_add f (ring_mul f (ring_of_num f n)
                                          (ring_pow f x (n - 1))) a =
                   ring_0 f))
        ==> FINITE {x | x IN ring_carrier f /\
                        ring_add f (ring_pow f x n) (ring_mul f a x) = b} /\
            CARD {x | x IN ring_carrier f /\
                      ring_add f (ring_pow f x n) (ring_mul f a x) = b} = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `n:num`; `a:A`; `b:A`]
      FIELD_XPOW_LIN_ROOTS_LE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `n:num`; `a:A`; `b:A`] POLY_XPOW_LIN_EXISTS) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(1->num)->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier f /\
         ring_add f (ring_pow f x n) (ring_mul f a x) = b} =
    {x | x IN ring_carrier f /\ poly_eval f (p:(1->num)->A) x = ring_0 f}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`]
    POLY_SQUAREFREE_ROOT_COUNT_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `poly_deg f (p:(1->num)->A) = n` THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_0] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_add f (ring_pow f c n) (ring_mul f a c) = (b:A)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN MP_TAC(ISPECL [`f:A ring`; `p:(1->num)->A`; `c:A`]
    REPEATED_ROOT_POLY_DERIV_ZERO) THEN
  ASM_SIMP_TAC[]);;

let RING_XPOW_LIN_0 = prove
 (`!f n b:A.
        {x | x IN ring_carrier f /\
             ring_add f (ring_pow f x n) (ring_mul f (ring_0 f) x) = b} =
        {x | x IN ring_carrier f /\ ring_pow f x n = b}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier f` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed field: roots of x^n = a, x^3 + a x = b and   *)
(* x^4 + a x = b; there are exactly n n-th roots of unity when the           *)
(* characteristic does not divide n, and if a <> 0 there are 3 roots of      *)
(* x^3 + a x = b in characteristic 3, and 4 roots of x^4 + a x = b and 2 of  *)
(* x^2 + a x = b in characteristic 2.                                        *)
(* ------------------------------------------------------------------------- *)

let ALGCLOSED_POW_ROOT = prove
 (`!f n a:A.
        algebraically_closed_field f /\ ~(n = 0) /\ a IN ring_carrier f
        ==> ?x. x IN ring_carrier f /\ ring_pow f x n = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `n:num`; `ring_0 f:A`; `a:A`]
    ALGCLOSED_XPOW_LIN_ROOT) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW]);;

let ALGCLOSED_CUBIC_ROOT = prove
 (`!f a b:A.
        algebraically_closed_field f /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ?x. x IN ring_carrier f /\
                ring_add f (ring_pow f x 3) (ring_mul f a x) = b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGCLOSED_XPOW_LIN_ROOT THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let ALGCLOSED_QUARTIC_ROOT = prove
 (`!f a b:A.
        algebraically_closed_field f /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ?x. x IN ring_carrier f /\
                ring_add f (ring_pow f x 4) (ring_mul f a x) = b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGCLOSED_XPOW_LIN_ROOT THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let ALGCLOSED_ROOTS_OF_UNITY = prove
 (`!f:A ring n.
        algebraically_closed_field f /\ ~(ring_char f divides n)
        ==> FINITE {x | x IN ring_carrier f /\ ring_pow f x n = ring_1 f} /\
            CARD {x | x IN ring_carrier f /\ ring_pow f x n = ring_1 f} = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `n:num`; `ring_0 f:A`; `ring_1 f:A`]
    ALGCLOSED_XPOW_LIN_ROOTS) THEN
  ASM_REWRITE_TAC[RING_0; RING_1; RING_XPOW_LIN_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `x:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 f)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_pow f x n:A = ring_1 f` THEN
    ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_MUL; RING_POW; RING_OF_NUM;
               INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM_EQ_0]);;

let CHAR3_CUBIC_ROOTS = prove
 (`!f a b:A.
        algebraically_closed_field f /\ ring_char f = 3 /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(a = ring_0 f)
        ==> FINITE {x | x IN ring_carrier f /\
                        ring_add f (ring_pow f x 3) (ring_mul f a x) = b} /\
            CARD {x | x IN ring_carrier f /\
                      ring_add f (ring_pow f x 3) (ring_mul f a x) = b} = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ALGCLOSED_XPOW_LIN_ROOTS THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 3:A = ring_0 f` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN CONV_TAC DIVIDES_CONV;
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_POW]]);;

let CHAR2_QUARTIC_ROOTS = prove
 (`!f a b:A.
        algebraically_closed_field f /\ ring_char f = 2 /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(a = ring_0 f)
        ==> FINITE {x | x IN ring_carrier f /\
                        ring_add f (ring_pow f x 4) (ring_mul f a x) = b} /\
            CARD {x | x IN ring_carrier f /\
                      ring_add f (ring_pow f x 4) (ring_mul f a x) = b} = 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ALGCLOSED_XPOW_LIN_ROOTS THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 4:A = ring_0 f` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN CONV_TAC DIVIDES_CONV;
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_POW]]);;

let CHAR2_QUADRATIC_ROOTS = prove
 (`!f a b:A.
        algebraically_closed_field f /\ ring_char f = 2 /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ ~(a = ring_0 f)
        ==> FINITE {x | x IN ring_carrier f /\
                        ring_add f (ring_pow f x 2) (ring_mul f a x) = b} /\
            CARD {x | x IN ring_carrier f /\
                      ring_add f (ring_pow f x 2) (ring_mul f a x) = b} = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ALGCLOSED_XPOW_LIN_ROOTS THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num f 2:A = ring_0 f` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN CONV_TAC DIVIDES_CONV;
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The equation ec_cov E (u,r,s,t) = E as five polynomial equations.         *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_EQNS = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ((u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) <=>
             u IN ring_carrier f /\ ~(u = ring_0 f) /\
             r IN ring_carrier f /\ s IN ring_carrier f /\
             t IN ring_carrier f /\
             ring_add f a1 (ring_mul f (ring_of_num f 2) s) =
             ring_mul f u a1 /\
             ring_sub f
              (ring_add f (ring_sub f a2 (ring_mul f s a1))
                          (ring_mul f (ring_of_num f 3) r))
              (ring_pow f s 2) =
             ring_mul f (ring_pow f u 2) a2 /\
             ring_add f (ring_add f a3 (ring_mul f r a1))
                        (ring_mul f (ring_of_num f 2) t) =
             ring_mul f (ring_pow f u 3) a3 /\
             ring_sub f
              (ring_add f
                (ring_sub f
                  (ring_add f (ring_sub f a4 (ring_mul f s a3))
                              (ring_mul f (ring_of_num f 2)
                                          (ring_mul f r a2)))
                  (ring_mul f (ring_add f t (ring_mul f r s)) a1))
                (ring_mul f (ring_of_num f 3) (ring_pow f r 2)))
              (ring_mul f (ring_of_num f 2) (ring_mul f s t)) =
             ring_mul f (ring_pow f u 4) a4 /\
             ring_sub f
              (ring_sub f
                (ring_sub f
                  (ring_add f
                    (ring_add f (ring_add f a6 (ring_mul f r a4))
                                (ring_mul f (ring_pow f r 2) a2))
                    (ring_pow f r 3))
                  (ring_mul f t a3))
                (ring_pow f t 2))
              (ring_mul f r (ring_mul f t a1)) =
             ring_mul f (ring_pow f u 6) a6)`,
  let lemma = prove
   (`!f x y z:A.
          field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
          z IN ring_carrier f /\ ~(y = ring_0 f)
          ==> (ring_div f x y = z <=> x = ring_mul f y z)`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_PULL_DIV] THEN
    ASM_MESON_TAC[RING_MUL_SYM])
  and numerators_tac =
    W(fun (asl,w) ->
      let divs = find_terms
       (fun t -> match t with
          Comb(Comb(Comb(Const("ring_div",_),_),_),_) -> true
        | _ -> false) w in
      MAP_EVERY (fun t ->
        let f = rand(rator(rator t)) and x = rand(rator t) in
        SUBGOAL_THEN
         (list_mk_icomb "IN" [x; list_mk_icomb "ring_carrier" [f]])
        ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) divs) in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_EC_AUT; IN_EC_COVS; ec_cov; PAIR_EQ; GSYM CONJ_ASSOC] THEN
  REPEAT(MATCH_MP_TAC(TAUT `(p ==> (q <=> q')) ==> (p /\ q <=> p /\ q')`) THEN
         DISCH_TAC) THEN
  numerators_tac THEN
  ASM_SIMP_TAC[lemma; RING_POW; FIELD_POW_EQ_0; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Characteristic 2 and 3 facts.                                             *)
(* ------------------------------------------------------------------------- *)

let RING_CHAR2_NUMS = prove
 (`!f:A ring.
        ring_char f = 2
        ==> ring_of_num f 2 = ring_0 f /\ ring_of_num f 3 = ring_1 f`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ_0; RING_OF_NUM_EQ; CONG] THEN
  ASM_REWRITE_TAC[DIVIDES_REFL] THEN CONV_TAC NUM_REDUCE_CONV);;

let RING_CHAR2_NEG = prove
 (`!f x:A. ring_char f = 2 /\ x IN ring_carrier f ==> ring_neg f x = x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `ring_of_num f 2 = ring_0 f /\ x IN ring_carrier f
    ==> ring_neg f x = (x:A)`) THEN
  ASM_SIMP_TAC[RING_CHAR2_NUMS]);;

let RING_CHAR3_FACTS = prove
 (`!f:A ring.
        ring_char f = 3
        ==> ring_of_num f 3 = ring_0 f /\ ~(ring_char f divides 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL] THEN
  CONV_TAC(DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism sets. After EC_AUT_EQNS each is an equivalence between   *)
(* polynomial conditions, valid over the integers once 2 and 3 are reduced   *)
(* (and, in characteristic 2, signs are adjusted using -x = x), so it can be *)
(* finished by INTEGRAL_DOMAIN_TAC.                                          *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_SHORT = prove
 (`!f A B:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        A IN ring_carrier f /\ B IN ring_carrier f
        ==> ec_aut(f,ring_0 f,ring_0 f,ring_0 f,A,B) =
            IMAGE (\u. (u,ring_0 f,ring_0 f,ring_0 f))
                  {u | u IN ring_carrier f /\ ~(u = ring_0 f) /\
                       ring_mul f (ring_pow f u 4) A = A /\
                       ring_mul f (ring_pow f u 6) B = B}`,
  REWRITE_TAC[FIELD_CHAR_NOT23] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain(f:A ring) /\ ~(ring_char f divides 6)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN NOT_RING_CHAR_DIVIDES_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
  ASM_SIMP_TAC[EC_AUT_EQNS; RING_0] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; UNWIND_THM1] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  INTEGRAL_DOMAIN_TAC);;

let EC_AUT_CHAR3_J = prove
 (`!f b2 b6:A.
        field f /\ ring_char f = 3 /\
        b2 IN ring_carrier f /\ b6 IN ring_carrier f /\ ~(b2 = ring_0 f)
        ==> ec_aut(f,ring_0 f,b2,ring_0 f,ring_0 f,b6) =
            {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
             (ring_neg f (ring_1 f),ring_0 f,ring_0 f,ring_0 f)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_CHAR3_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
  ASM_SIMP_TAC[EC_AUT_EQNS; RING_0] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
  UNDISCH_TAC `~(b2 = ring_0 (f:A ring))` THEN INTEGRAL_DOMAIN_TAC);;

let EC_AUT_CHAR3_0 = prove
 (`!f b4 b6:A.
        field f /\ ring_char f = 3 /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\ ~(b4 = ring_0 f)
        ==> ec_aut(f,ring_0 f,ring_0 f,ring_0 f,b4,b6) =
            IMAGE (\(u,r). (u,r,ring_0 f,ring_0 f))
                  {(u,r) | u IN ring_carrier f /\ r IN ring_carrier f /\
                           ring_pow f u 4 = ring_1 f /\
                           ring_add f (ring_pow f r 3) (ring_mul f b4 r) =
                           ring_mul f (ring_sub f (ring_pow f u 2) (ring_1 f))
                                      b6}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_CHAR3_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
  ASM_SIMP_TAC[EC_AUT_EQNS; RING_0] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_PAIR_THM; PAIR_EQ] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; UNWIND_THM1; RIGHT_EXISTS_AND_THM] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  UNDISCH_TAC `~(b4 = ring_0 (f:A ring))` THEN INTEGRAL_DOMAIN_TAC);;

let EC_AUT_CHAR2_J = prove
 (`!f b2 b6:A.
        field f /\ ring_char f = 2 /\
        b2 IN ring_carrier f /\ b6 IN ring_carrier f
        ==> ec_aut(f,ring_1 f,b2,ring_0 f,ring_0 f,b6) =
            {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
             (ring_1 f,ring_0 f,ring_1 f,ring_0 f)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
     (ring_1 f,ring_0 f,ring_1 f,ring_0 f)} =
    {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
     (ring_1 f,ring_0 f,ring_neg f (ring_1 f),ring_0 (f:A ring))}`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_CHAR2_NEG; RING_1]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_CHAR2_NUMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
  ASM_SIMP_TAC[EC_AUT_EQNS; RING_0; RING_1] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_0; RING_1] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN INTEGRAL_DOMAIN_TAC);;

let EC_AUT_CHAR2_0 = prove
 (`!f b3 b4 b6:A.
        field f /\ ring_char f = 2 /\
        b3 IN ring_carrier f /\ b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(b3 = ring_0 f)
        ==> ec_aut(f,ring_0 f,ring_0 f,b3,b4,b6) =
            IMAGE (\(u,s,t). (u,ring_pow f s 2,s,t))
                  {(u,s,t) | u IN ring_carrier f /\ s IN ring_carrier f /\
                             t IN ring_carrier f /\
                             ring_pow f u 3 = ring_1 f /\
                             ring_add f (ring_pow f s 4) (ring_mul f b3 s) =
                             ring_mul f (ring_add f (ring_1 f) u) b4 /\
                             ring_add f (ring_pow f t 2) (ring_mul f b3 t) =
                             ring_add f (ring_mul f (ring_pow f s 2) b4)
                                        (ring_pow f s 6)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_CHAR2_NUMS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN
  ASM_SIMP_TAC[EC_AUT_EQNS; RING_0] THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_ELIM_TRIPLE_THM; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV UNWIND_CONV) THEN
  ASM_CASES_TAC `u IN ring_carrier (f:A ring)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `s IN ring_carrier (f:A ring)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add f (ring_pow f s 4) (ring_mul f b3 s) =
    ring_mul f (ring_add f (ring_1 f) u) b4 <=>
    ring_add f (ring_pow f s 4) (ring_neg f (ring_mul f b3 s)) =
    ring_mul f (ring_add f (ring_neg f (ring_1 f)) u) (b4:A)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_CHAR2_NEG; RING_MUL; RING_1]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_0; RING_POW] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  UNDISCH_TAC `~(b3 = ring_0 (f:A ring))` THEN INTEGRAL_DOMAIN_TAC);;

(* ------------------------------------------------------------------------- *)
(* Every element of a field is a j-invariant. For j <> 0, 1728 the model     *)
(* (1,0,0,-36 d,-d) with d = 1/(j - 1728) works in every characteristic:     *)
(* c4 = 1 + 1728 d and disc = d c4^2.                                        *)
(* ------------------------------------------------------------------------- *)

let EC_JINV_MODEL = prove
 (`!f j d:A.
        field f /\ j IN ring_carrier f /\ d IN ring_carrier f /\
        ~(j = ring_0 f) /\
        ring_mul f (ring_sub f j (ring_of_num f 1728)) d = ring_1 f
        ==> ~(ec_disc(f,ring_1 f,ring_0 f,ring_0 f,
                      ring_neg f (ring_mul f (ring_of_num f 36) d),
                      ring_neg f d) = ring_0 f) /\
            ec_jinv(f,ring_1 f,ring_0 f,ring_0 f,
                    ring_neg f (ring_mul f (ring_of_num f 36) d),
                    ring_neg f d) = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ec_jinv] THEN
  SUBGOAL_THEN
   `ec_disc(f,ring_1 f,ring_0 f,ring_0 f,
            ring_neg f (ring_mul f (ring_of_num f 36) d),ring_neg f d) =
    ring_mul f d (ring_pow f (ring_add f (ring_1 f)
                  (ring_mul f (ring_of_num f 1728) d)) 2) /\
    ec_c4(f,ring_1 f,ring_0 f,ring_0 f,
          ring_neg f (ring_mul f (ring_of_num f 36) d),ring_neg f d) =
    ring_add f (ring_1 f) (ring_mul f (ring_of_num f 1728) (d:A))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[ec_disc; ec_c4; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    CONJ_TAC THEN RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add f (ring_1 f) (ring_mul f (ring_of_num f 1728) d)
    IN ring_carrier f /\
    ring_mul f (ring_add f (ring_1 f) (ring_mul f (ring_of_num f 1728) d))
               (ring_sub f j (ring_of_num f 1728)) = (j:A)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [RING_CARRIER_TAC; UNDISCH_TAC
       `ring_mul f (ring_sub f j (ring_of_num f 1728)) d = ring_1 (f:A ring)`
      THEN RING_TAC];
    ALL_TAC] THEN
  SPEC_TAC(`ring_add f (ring_1 f) (ring_mul f (ring_of_num f 1728) d):A`,
           `c:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_mul f d (ring_pow f c 2) = ring_0 (f:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_POW; FIELD_POW_EQ_0; ARITH_EQ; DE_MORGAN_THM] THEN
    CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC
       `ring_mul f (ring_sub f j (ring_of_num f 1728)) (ring_0 f) =
        ring_1 (f:A ring)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB; RING_OF_NUM] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      UNDISCH_TAC
       `ring_mul f (ring_0 f) (ring_sub f j (ring_of_num f 1728)) =
        (j:A)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB; RING_OF_NUM] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_mul f d (ring_pow f c 2))
               (ring_inv f (ring_mul f d (ring_pow f c 2))) =
    ring_1 (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f (ring_mul f d (ring_pow f c 2)) IN ring_carrier (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL; RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_inv f (ring_mul f d (ring_pow f c 2)):A`,`w:A`) THEN
  REPEAT STRIP_TAC THEN RING_TAC);;

let EC_JINV_EXISTS = prove
 (`!f j:A.
        field f /\ j IN ring_carrier f
        ==> ?a1 a2 a3 a4 a6.
              a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
              a3 IN ring_carrier f /\
              a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
              ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
              ec_jinv(f,a1,a2,a3,a4,a6) = j`,
  let lemma = prove
   (`!f:A ring.
        ec_c4(f,ring_0 f,ring_0 f,ring_0 f,ring_1 f,ring_0 f) =
        ring_neg f (ring_of_num f 48) /\
        ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_1 f,ring_0 f) =
        ring_neg f (ring_of_num f 64) /\
        ec_c4(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) = ring_0 f /\
        ec_disc(f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f) =
        ring_neg f (ring_of_num f 27) /\
        ring_mul f (ring_of_num f 1728) (ring_neg f (ring_of_num f 64)) =
        ring_pow f (ring_neg f (ring_of_num f 48)) 3`,
    REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THEN RING_TAC) in
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `j:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    ASM_CASES_TAC `ring_char(f:A ring) = 3` THENL
     [MAP_EVERY EXISTS_TAC
       [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
        `ring_0 f:A`] THEN
      REWRITE_TAC[ec_jinv; RING_0; RING_1; lemma] THEN
      SUBGOAL_THEN `ring_of_num f 48 = ring_0 (f:A ring)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
        CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0; RING_NEG_0;
                   RING_POW_ZERO; ARITH_EQ; ring_div; RING_MUL_LZERO;
                   RING_INV; RING_NEG] THEN
      CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC
       [`ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`;
        `ring_0 f:A`] THEN
      REWRITE_TAC[ec_jinv; RING_0; RING_1; lemma] THEN
      ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_OF_NUM_EQ_0;
                   RING_POW_ZERO; ARITH_EQ; ring_div; RING_MUL_LZERO;
                   RING_INV; RING_NEG] THEN
      SUBGOAL_THEN `~(ring_char(f:A ring) divides 3)` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_CHAR_DIVIDES_PRIME; PRIME_CONV `prime 3`];
        NOT_RING_CHAR_DIVIDES_TAC]];
    ALL_TAC] THEN
  ASM_CASES_TAC `j:A = ring_of_num f 1728` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
      `ring_0 f:A`] THEN
    REWRITE_TAC[ec_jinv; RING_0; RING_1; lemma] THEN
    SUBGOAL_THEN `~(ring_of_num f 64 = ring_0 (f:A ring))` ASSUME_TAC THENL
     [UNDISCH_TAC `~(ring_of_num f 1728 = ring_0 (f:A ring))` THEN
      REWRITE_TAC[RING_OF_NUM_EQ_0; CONTRAPOS_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `64` THEN
      ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FIELD_EQ_DIV_ALT o snd) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM; RING_NEG; RING_POW; lemma];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `j:A`; `ring_inv f (ring_sub f j (ring_of_num f 1728)):A`]
   EC_JINV_MODEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_SUB; RING_OF_NUM] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_SUB_EQ_0];
    STRIP_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_1 f:A`; `ring_0 f:A`; `ring_0 f:A`;
    `ring_neg f (ring_mul f (ring_of_num f 36)
       (ring_inv f (ring_sub f j (ring_of_num f 1728)))):A`;
    `ring_neg f (ring_inv f (ring_sub f j (ring_of_num f 1728))):A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN RING_CARRIER_TAC);;

(* ------------------------------------------------------------------------- *)
(* Tools for building isomorphisms between explicit models.                  *)
(* ------------------------------------------------------------------------- *)

let FIELD_INV_INJ = prove
 (`!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        ring_inv f x = ring_inv f y
        ==> x = y`,
  FIELD_TAC);;

let ALGCLOSED_POW_ROOT_MUL = prove
 (`!f n a b:A.
        algebraically_closed_field f /\ ~(n = 0) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = ring_0 f) /\ ~(b = ring_0 f)
        ==> ?x. x IN ring_carrier f /\ ~(x = ring_0 f) /\
                ring_mul f b (ring_pow f x n) = a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `n:num`; `ring_div f a b:A`]
    ALGCLOSED_POW_ROOT) THEN
  ASM_SIMP_TAC[RING_DIV] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIELD_DIV_LMUL] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `ring_pow f (ring_0 f) n = ring_div f a (b:A)` THEN
  ASM_REWRITE_TAC[RING_POW_ZERO] THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_SIMP_TAC[FIELD_DIV_EQ_0]);;

(* Prove the five component equations of ec_cov E (u,r,s,t) = E' from        *)
(* ring identities, given the facts about u, r, s, t as equations. In        *)
(* characteristic p, EC_COV_CHAR_EQ_TAC `p` [x1; x2; x3; x4; x6] proves      *)
(* the i-th equation L = R as L = R + p * xi, so that the ring identities    *)
(* have integer certificates (RING_RULE works over Q, where p is a unit).    *)

let EC_COV_EQ_TAC,EC_COV_CHAR_EQ_TAC =
  let lemma = prove
   (`!f p x y z:A.
        ring_char f = p /\ y IN ring_carrier f /\ z IN ring_carrier f /\
        x = ring_add f y (ring_mul f (ring_of_num f p) z)
        ==> x = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num f p = ring_0 (f:A ring)` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL];
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO]]) in
  let basic_tac =
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_EQ_DIV THEN
    REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_SIMP_TAC[FIELD_POW_EQ_0; FIELD_NONTRIVIAL; RING_POW_ONE] THEN
        NO_TAC) THEN
    TRY(RING_CARRIER_TAC THEN NO_TAC) in
  let char_tac ptm x =
    basic_tac THEN MATCH_MP_TAC(ISPEC `f:A ring` lemma) THEN
    MAP_EVERY EXISTS_TAC [ptm; x] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(RING_CARRIER_TAC THEN NO_TAC) THEN RING_TAC in
  (REWRITE_TAC[ec_cov; PAIR_EQ] THEN REPEAT CONJ_TAC THEN
   basic_tac THEN RING_TAC),
  (fun ptm xs ->
     REWRITE_TAC[ec_cov; PAIR_EQ] THEN REPEAT CONJ_TAC THENL
     map (char_tac ptm) xs);;

let EC_ISOMORPHIC_SCALE = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 u:A.
        field f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\
        ring_mul f b1 u = a1 /\ ring_mul f b2 (ring_pow f u 2) = a2 /\
        ring_mul f b3 (ring_pow f u 3) = a3 /\
        ring_mul f b4 (ring_pow f u 4) = a4 /\
        ring_mul f b6 (ring_pow f u 6) = a6
        ==> ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EC_ISOMORPHIC_ALT] THEN
  EXISTS_TAC `(u:A,ring_0 f:A,ring_0 f:A,ring_0 f:A)` THEN
  ASM_REWRITE_TAC[IN_EC_COVS; RING_0] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && is_var(rhs(concl th))))) THEN
  EC_COV_EQ_TAC);;

(* Reduce equality of j to isomorphism of chosen models.                     *)

let EC_ISOMORPHIC_REDUCE = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 c1 c2 c3 c4 c6 d1 d2 d3 d4 d6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        ec_jinv(f,a1,a2,a3,a4,a6) = ec_jinv(f,b1,b2,b3,b4,b6) /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,c1,c2,c3,c4,c6) /\
        ec_isomorphic (f,b1,b2,b3,b4,b6) (f,d1,d2,d3,d4,d6) /\
        (~(ec_disc(f,c1,c2,c3,c4,c6) = ring_0 f) /\
         ~(ec_disc(f,d1,d2,d3,d4,d6) = ring_0 f) /\
         ec_jinv(f,c1,c2,c3,c4,c6) = ec_jinv(f,d1,d2,d3,d4,d6)
         ==> ec_isomorphic (f,c1,c2,c3,c4,c6) (f,d1,d2,d3,d4,d6))
        ==> ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
                EC_ISOMORPHIC_JINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`]
                EC_ISOMORPHIC_JINV) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `f:A ring`; `c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`]
                EC_ISOMORPHIC_COEFFS) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                 `f:A ring`; `d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`]
                EC_ISOMORPHIC_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC EC_ISOMORPHIC_TRANS THEN
  MAP_EVERY EXISTS_TAC [`d1:A`; `d2:A`; `d3:A`; `d4:A`; `d6:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EC_ISOMORPHIC_TRANS THEN
    MAP_EVERY EXISTS_TAC [`c1:A`; `c2:A`; `c3:A`; `c4:A`; `c6:A`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphisms between normal forms with the same j-invariant.              *)
(* ------------------------------------------------------------------------- *)

let EC_ISOMORPHIC_SHORT = prove
 (`!f A B A' B':A.
        algebraically_closed_field f /\
        ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        A IN ring_carrier f /\ B IN ring_carrier f /\
        A' IN ring_carrier f /\ B' IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B) = ring_0 f) /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A',B') = ring_0 f) /\
        ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,A,B) =
        ec_jinv(f,ring_0 f,ring_0 f,ring_0 f,A',B')
        ==> ec_isomorphic (f,ring_0 f,ring_0 f,ring_0 f,A,B)
                          (f,ring_0 f,ring_0 f,ring_0 f,A',B')`,
  let lemma = REWRITE_RULE[IMP_IMP] (INTEGRAL_DOMAIN_RULE
   `!A B A' B' u:A.
      integral_domain f /\ ~(A = ring_0 f) /\ ~(B' = ring_0 f) /\
      ring_mul f (ring_mul f B' A) (ring_pow f u 2) = ring_mul f B A' /\
      ring_mul f (ring_pow f A 3) (ring_pow f B' 2) =
      ring_mul f (ring_pow f A' 3) (ring_pow f B 2)
      ==> ring_mul f A' (ring_pow f u 4) = A /\
          ring_mul f B' (ring_pow f u 6) = B`)
  and dlemma = prove
   (`!f:A ring.
        ec_disc(f,ring_0 f,ring_0 f,ring_0 f,ring_0 f,ring_0 f) = ring_0 f`,
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `(A = ring_0 f <=> A' = ring_0 f) /\ (B = ring_0 f <=> B' = ring_0 f) /\
    ring_mul f (ring_pow f A 3) (ring_pow f B' 2) =
    ring_mul f (ring_pow f A' 3) (ring_pow f (B:A) 2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `A:A`; `B:A`; `A':A`; `B':A`]
      EC_SHORT_JINV) THEN
    MP_TAC(ISPECL [`f:A ring`; `A':A`; `B':A`; `A:A`; `B:A`]
      EC_SHORT_JINV) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(A:A = ring_0 f /\ B = ring_0 f)` ASSUME_TAC THENL
   [STRIP_TAC THEN UNDISCH_TAC
     `~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B) = ring_0 (f:A ring))` THEN
    ASM_REWRITE_TAC[dlemma];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_SCALE THEN
  ASM_CASES_TAC `A:A = ring_0 f` THENL
   [SUBGOAL_THEN
     `A':A = ring_0 f /\ ~(B:A = ring_0 f) /\ ~(B':A = ring_0 f)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `6`; `B:A`; `B':A`] ALGCLOSED_POW_ROOT_MUL) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:A` THEN ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  ASM_CASES_TAC `B:A = ring_0 f` THENL
   [SUBGOAL_THEN
     `B':A = ring_0 f /\ ~(A':A = ring_0 f)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `4`; `A:A`; `A':A`] ALGCLOSED_POW_ROOT_MUL) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:A` THEN ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(A':A = ring_0 f) /\ ~(B':A = ring_0 f)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `2`; `ring_mul f B A':A`; `ring_mul f B' A:A`]
    ALGCLOSED_POW_ROOT_MUL) THEN
  ASM_SIMP_TAC[ARITH_EQ; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:A` THEN ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_POW] THEN
  MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let EC_ISOMORPHIC_CHAR3_J = prove
 (`!f b2 b6 b2' b6':A.
        algebraically_closed_field f /\ ring_char f = 3 /\
        b2 IN ring_carrier f /\ b6 IN ring_carrier f /\
        b2' IN ring_carrier f /\ b6' IN ring_carrier f /\
        ~(b2 = ring_0 f) /\ ~(b6 = ring_0 f) /\
        ~(b2' = ring_0 f) /\ ~(b6' = ring_0 f) /\
        ec_jinv(f,ring_0 f,b2,ring_0 f,ring_0 f,b6) =
        ec_jinv(f,ring_0 f,b2',ring_0 f,ring_0 f,b6')
        ==> ec_isomorphic (f,ring_0 f,b2,ring_0 f,ring_0 f,b6)
                          (f,ring_0 f,b2',ring_0 f,ring_0 f,b6')`,
  let lemma = REWRITE_RULE[IMP_IMP] (INTEGRAL_DOMAIN_RULE
   `!b2 b6 b2' b6' u:A.
      integral_domain f /\ ~(b2' = ring_0 f) /\
      ring_mul f b2' (ring_pow f u 2) = b2 /\
      ring_mul f (ring_pow f b2 3) b6' = ring_mul f (ring_pow f b2' 3) b6
      ==> ring_mul f b6' (ring_pow f u 6) = b6`)
  and dlemma = prove
   (`!f p q p' q':A.
        field f /\ p IN ring_carrier f /\ q IN ring_carrier f /\
        p' IN ring_carrier f /\ q' IN ring_carrier f /\
        ~(q = ring_0 f) /\ ~(q' = ring_0 f) /\
        ring_neg f (ring_div f p q) = ring_neg f (ring_div f p' q')
        ==> ring_mul f p q' = ring_mul f p' q`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_mul f (ring_pow f b2 3) b6' = ring_mul f (ring_pow f b2' 3) (b6:A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC dlemma THEN ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`f:A ring`; `b2:A`; `ring_0 f:A`; `b6:A`]
      EC_CHAR3_JINV) THEN
    MP_TAC(ISPECL [`f:A ring`; `b2':A`; `ring_0 f:A`; `b6':A`]
      EC_CHAR3_JINV) THEN
    ASM_REWRITE_TAC[RING_0] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `2`; `b2:A`; `b2':A`] ALGCLOSED_POW_ROOT_MUL) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC EC_ISOMORPHIC_SCALE THEN EXISTS_TAC `u:A` THEN
  ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_POW] THEN
  MATCH_MP_TAC(ISPECL [`b2:A`; `b6:A`; `b2':A`; `b6':A`; `u:A`] lemma) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let EC_ISOMORPHIC_CHAR3_STD = prove
 (`!f b4 b6:A.
        algebraically_closed_field f /\ ring_char f = 3 /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\ ~(b4 = ring_0 f)
        ==> ec_isomorphic (f,ring_0 f,ring_0 f,ring_0 f,b4,b6)
                          (f,ring_0 f,ring_0 f,ring_0 f,ring_1 f,ring_0 f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `4`; `b4:A`; `ring_1 f:A`]
    ALGCLOSED_POW_ROOT_MUL) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `b4:A`; `ring_neg f b6:A`]
    ALGCLOSED_CUBIC_ROOT) THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EC_ISOMORPHIC_ALT] THEN
  EXISTS_TAC `(u:A,r:A,ring_0 f:A,ring_0 f:A)` THEN
  ASM_REWRITE_TAC[IN_EC_COVS; RING_0] THEN
  EC_COV_CHAR_EQ_TAC `3`
   [`ring_0 f:A`; `ring_neg f r:A`; `ring_0 f:A`;
    `ring_neg f (ring_pow f r 2):A`; `ring_0 f:A`]);;

let EC_ISOMORPHIC_CHAR3_0 = prove
 (`!f b4 b6 b4' b6':A.
        algebraically_closed_field f /\ ring_char f = 3 /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        b4' IN ring_carrier f /\ b6' IN ring_carrier f /\
        ~(b4 = ring_0 f) /\ ~(b4' = ring_0 f)
        ==> ec_isomorphic (f,ring_0 f,ring_0 f,ring_0 f,b4,b6)
                          (f,ring_0 f,ring_0 f,ring_0 f,b4',b6')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC EC_ISOMORPHIC_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`] THEN
  ASM_SIMP_TAC[RING_0; EC_ISOMORPHIC_CHAR3_STD] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN
  ASM_SIMP_TAC[RING_0; RING_1; EC_ISOMORPHIC_CHAR3_STD]);;

let EC_ISOMORPHIC_CHAR2_J = prove
 (`!f b2 b6 b2' b6':A.
        algebraically_closed_field f /\ ring_char f = 2 /\
        b2 IN ring_carrier f /\ b6 IN ring_carrier f /\
        b2' IN ring_carrier f /\ b6' IN ring_carrier f /\
        ec_jinv(f,ring_1 f,b2,ring_0 f,ring_0 f,b6) =
        ec_jinv(f,ring_1 f,b2',ring_0 f,ring_0 f,b6')
        ==> ec_isomorphic (f,ring_1 f,b2,ring_0 f,ring_0 f,b6)
                          (f,ring_1 f,b2',ring_0 f,ring_0 f,b6')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `b6':A = b6` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `f:A ring` FIELD_INV_INJ) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`f:A ring`; `b2:A`; `ring_0 f:A`; `ring_0 f:A`; `b6:A`]
      EC_CHAR2_JINV) THEN
    MP_TAC(ISPECL [`f:A ring`; `b2':A`; `ring_0 f:A`; `ring_0 f:A`; `b6':A`]
      EC_CHAR2_JINV) THEN
    ASM_REWRITE_TAC[RING_0] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
    UNDISCH_TAC
     `ec_jinv(f,ring_1 f,b2,ring_0 f,ring_0 f,b6) =
      ec_jinv(f,ring_1 f,b2',ring_0 f,ring_0 f,b6:A)` THEN
    DISCH_THEN(K ALL_TAC)] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `ring_add f b2 b2':A`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ASM_SIMP_TAC[RING_1; RING_ADD] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EC_ISOMORPHIC_ALT] THEN
  EXISTS_TAC `(ring_1 f:A,ring_0 f:A,s:A,ring_0 f:A)` THEN
  ASM_SIMP_TAC[IN_EC_COVS; RING_0; RING_1; FIELD_NONTRIVIAL] THEN
  EC_COV_CHAR_EQ_TAC `2`
   [`ring_neg f s:A`; `b2':A`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`]);;

let EC_ISOMORPHIC_CHAR2_STD = prove
 (`!f b3 b4 b6:A.
        algebraically_closed_field f /\ ring_char f = 2 /\
        b3 IN ring_carrier f /\ b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(b3 = ring_0 f)
        ==> ec_isomorphic (f,ring_0 f,ring_0 f,b3,b4,b6)
                          (f,ring_0 f,ring_0 f,ring_1 f,ring_0 f,ring_0 f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `3`; `b3:A`; `ring_1 f:A`]
    ALGCLOSED_POW_ROOT_MUL) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:A ring`; `b3:A`; `ring_neg f b4:A`]
    ALGCLOSED_QUARTIC_ROOT) THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `b3:A`;
    `ring_neg f (ring_add f b6 (ring_add f (ring_mul f (ring_pow f s 2) b4)
                                           (ring_pow f s 6))):A`]
   ALGCLOSED_QUADRATIC_ROOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[EC_ISOMORPHIC_ALT] THEN
  EXISTS_TAC `(u:A,ring_pow f s 2:A,s:A,t:A)` THEN
  ASM_SIMP_TAC[IN_EC_COVS; RING_POW] THEN
  EC_COV_CHAR_EQ_TAC `2`
   [`ring_neg f s:A`; `ring_neg f (ring_pow f s 2):A`; `ring_neg f t:A`;
    `ring_sub f (ring_add f (ring_mul f s b3) (ring_mul f s t))
                (ring_pow f s 4):A`;
    `ring_neg f (ring_add f b6 (ring_add f (ring_mul f (ring_pow f s 2) b4)
                                           (ring_pow f s 6))):A`]);;

let EC_ISOMORPHIC_CHAR2_0 = prove
 (`!f b3 b4 b6 b3' b4' b6':A.
        algebraically_closed_field f /\ ring_char f = 2 /\
        b3 IN ring_carrier f /\ b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        b3' IN ring_carrier f /\ b4' IN ring_carrier f /\
        b6' IN ring_carrier f /\
        ~(b3 = ring_0 f) /\ ~(b3' = ring_0 f)
        ==> ec_isomorphic (f,ring_0 f,ring_0 f,b3,b4,b6)
                          (f,ring_0 f,ring_0 f,b3',b4',b6')`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC EC_ISOMORPHIC_TRANS THEN
  MAP_EVERY EXISTS_TAC
   [`ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`; `ring_0 f:A`] THEN
  ASM_SIMP_TAC[RING_0; EC_ISOMORPHIC_CHAR2_STD] THEN
  MATCH_MP_TAC EC_ISOMORPHIC_SYM THEN
  ASM_SIMP_TAC[RING_0; RING_1; EC_ISOMORPHIC_CHAR2_STD]);;

(* ------------------------------------------------------------------------- *)
(* Over an algebraically closed field, curves with the same j are isomorphic *)
(* in every characteristic.                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_JINV_ISOMORPHIC = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f)
        ==> (ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6) <=>
             ec_jinv(f,a1,a2,a3,a4,a6) = ec_jinv(f,b1,b2,b3,b4,b6))`,
  let reduce_tac cs lemma =
    MATCH_MP_TAC EC_ISOMORPHIC_REDUCE THEN MAP_EVERY EXISTS_TAC cs THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(GEN_REWRITE_TAC I [EC_ISOMORPHIC_ALT] THEN ASM_SMT_TAC[] THEN
        NO_TAC) THEN
    STRIP_TAC THEN MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[] in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
                  EC_ISOMORPHIC_JINV) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
   [MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_CHAR2_FORM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR2_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ec_jinv(f:A ring,b1,b2,b3,b4,b6) = ring_0 f` THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THENL
     [MAP_EVERY X_GEN_TAC [`g:A#A#A#A`; `c3:A`; `c4:A`; `c6:A`] THEN
      STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`h:A#A#A#A`; `d3:A`; `d4:A`; `d6:A`] THEN
      STRIP_TAC THEN
      reduce_tac
       [`ring_0 f:A`; `ring_0 f:A`; `c3:A`; `c4:A`; `c6:A`;
        `ring_0 f:A`; `ring_0 f:A`; `d3:A`; `d4:A`; `d6:A`]
       EC_ISOMORPHIC_CHAR2_0;
      MAP_EVERY X_GEN_TAC [`g:A#A#A#A`; `c2:A`; `c6:A`] THEN
      STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`h:A#A#A#A`; `d2:A`; `d6:A`] THEN
      STRIP_TAC THEN
      reduce_tac
       [`ring_1 f:A`; `c2:A`; `ring_0 f:A`; `ring_0 f:A`; `c6:A`;
        `ring_1 f:A`; `d2:A`; `ring_0 f:A`; `ring_0 f:A`; `d6:A`]
       EC_ISOMORPHIC_CHAR2_J];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 3` THENL
   [MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_CHAR3_FORM) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR3_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ec_jinv(f:A ring,b1,b2,b3,b4,b6) = ring_0 f` THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THENL
     [MAP_EVERY X_GEN_TAC [`g:A#A#A#A`; `c4:A`; `c6:A`] THEN
      STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`h:A#A#A#A`; `d4:A`; `d6:A`] THEN
      STRIP_TAC THEN
      reduce_tac
       [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `c4:A`; `c6:A`;
        `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `d4:A`; `d6:A`]
       EC_ISOMORPHIC_CHAR3_0;
      MAP_EVERY X_GEN_TAC [`g:A#A#A#A`; `c2:A`; `c6:A`] THEN
      STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`h:A#A#A#A`; `d2:A`; `d6:A`] THEN
      STRIP_TAC THEN
      reduce_tac
       [`ring_0 f:A`; `c2:A`; `ring_0 f:A`; `ring_0 f:A`; `c6:A`;
        `ring_0 f:A`; `d2:A`; `ring_0 f:A`; `ring_0 f:A`; `d6:A`]
       EC_ISOMORPHIC_CHAR3_J];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_SHORT_FORM) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_SHORT_FORM) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:A#A#A#A`; `c4:A`; `c6:A`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`h:A#A#A#A`; `d4:A`; `d6:A`] THEN STRIP_TAC THEN
  reduce_tac
   [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `c4:A`; `c6:A`;
    `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `d4:A`; `d6:A`]
   EC_ISOMORPHIC_SHORT);;

(* ------------------------------------------------------------------------- *)
(* Facts about fields used below.                                            *)
(* ------------------------------------------------------------------------- *)

let FIELD_ONE_NE_NEG_ONE = prove
 (`!f:A ring.
        field f /\ ~(ring_char f = 2) ==> ~(ring_1 f = ring_neg f (ring_1 f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char(f:A ring) divides 2` MP_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    UNDISCH_TAC `ring_1 f:A = ring_neg f (ring_1 f)` THEN RING_TAC;
    ASM_SIMP_TAC[RING_CHAR_DIVIDES_PRIME; PRIME_2]]);;

let FIELD_CHAR_NDIV = prove
 (`!f:A ring.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3)
        ==> ~(ring_char f divides 4) /\ ~(ring_char f divides 6)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `2`; `0`] FIELD_OF_NUM_NZ23);
    MP_TAC(ISPECL [`f:A ring`; `1`; `1`] FIELD_OF_NUM_NZ23)] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[]);;

let FIELD_MUL_EQ_SELF_EQ = prove
 (`!f c x:A.
        field f /\ c IN ring_carrier f /\ x IN ring_carrier f /\
        ~(x = ring_0 f)
        ==> (ring_mul f c x = x <=> c = ring_1 f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[IMP_IMP] THEN
  SPEC_TAC(`x:A`,`x:A`) THEN SPEC_TAC(`c:A`,`c:A`) THEN
  SPEC_TAC(`f:A ring`,`f:A ring`) THEN INTEGRAL_DOMAIN_TAC);;

let FIELD_POW46_EQ_1 = prove
 (`!f A B u:A.
        field f /\ A IN ring_carrier f /\ B IN ring_carrier f /\
        u IN ring_carrier f /\ ~(A = ring_0 f) /\ ~(B = ring_0 f)
        ==> (ring_mul f (ring_pow f u 4) A = A /\
             ring_mul f (ring_pow f u 6) B = B <=>
             u = ring_1 f \/ u = ring_neg f (ring_1 f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[IMP_IMP] THEN
  SPEC_TAC(`u:A`,`u:A`) THEN SPEC_TAC(`B:A`,`B:A`) THEN
  SPEC_TAC(`A:A`,`A:A`) THEN SPEC_TAC(`f:A ring`,`f:A ring`) THEN
  INTEGRAL_DOMAIN_TAC);;

let FIELD_POW_EQ_1_NONZERO = prove
 (`!f u:A n.
        field f /\ ~(n = 0) /\ ring_pow f u n = ring_1 f ==> ~(u = ring_0 f)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `ring_pow f (u:A) n = ring_1 f` THEN
  ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL]);;

let EC_SHORT_DISC_NONZERO = prove
 (`!f A B:A.
        A IN ring_carrier f /\ B IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B) = ring_0 f)
        ==> ~(A = ring_0 f /\ B = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B:A) = ring_0 f)` THEN
  ASM_SIMP_TAC[EC_SHORT_INVARIANTS; RING_0] THEN
  REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
  SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_OF_NUM; RING_NEG_0;
           RING_0]);;

(* ------------------------------------------------------------------------- *)
(* If j is not 0 or 1728, the only automorphisms are [1] and [-1], over any  *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_GENERIC_CARD = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728)
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) = 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b1 b2 b3 b4 b6:A.
      ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6) /\
      FINITE(ec_aut(f,b1,b2,b3,b4,b6)) /\ CARD(ec_aut(f,b1,b2,b3,b4,b6)) = 2
      ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
          CARD(ec_aut(f,a1,a2,a3,a4,a6)) = 2`
  (LABEL_TAC "transfer") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_AUT_ISOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2` THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR2_FORM) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`; `b2:A`; `b6:A`] THEN
    STRIP_TAC THEN REMOVE_THEN "transfer" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_1 f:A`; `b2:A`; `ring_0 f:A`; `ring_0 f:A`;
                          `b6:A`] THEN
    REWRITE_TAC[ec_isomorphic] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `b2:A`; `b6:A`] EC_AUT_CHAR2_J) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; IN_INSERT;
             NOT_IN_EMPTY; PAIR_EQ] THEN
    COND_CASES_TAC THENL
     [ASM_MESON_TAC[FIELD_NONTRIVIAL]; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 3` THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR3_FORM) THEN
    ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`; `b2:A`; `b6:A`] THEN
    STRIP_TAC THEN REMOVE_THEN "transfer" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `b2:A`; `ring_0 f:A`; `ring_0 f:A`;
                          `b6:A`] THEN
    REWRITE_TAC[ec_isomorphic] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `b2:A`; `b6:A`] EC_AUT_CHAR3_J) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; IN_INSERT;
             NOT_IN_EMPTY; PAIR_EQ] THEN
    COND_CASES_TAC THENL
     [ASM_MESON_TAC[FIELD_ONE_NE_NEG_ONE]; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_SHORT_FORM) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`; `A:A`; `B:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ec_isomorphic (f,a1,a2,a3,a4,a6)
                  (f,ring_0 f,ring_0 f,ring_0 f,A,B:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `A:A`; `B:A`]
    EC_ISOMORPHIC_JINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `A:A`; `B:A`; `A:A`; `B:A`] EC_SHORT_JINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(A:A = ring_0 f) /\ ~(B:A = ring_0 f)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "transfer" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `A:A`;
                        `B:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `A:A`; `B:A`] EC_AUT_SHORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{v | v IN ring_carrier f /\ ~(v = ring_0 f) /\
         ring_mul f (ring_pow f v 4) A = A /\
         ring_mul f (ring_pow f v 6) B = B} =
    {ring_1 f, ring_neg f (ring_1 f):A}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `v:A` THEN
    ASM_CASES_TAC `(v:A) IN ring_carrier f` THEN
    ASM_SIMP_TAC[FIELD_POW46_EQ_1] THENL
     [EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_NEG_EQ_0; RING_1];
      ASM_SMT_TAC[RING_1; RING_NEG]];
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN
  SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; IN_INSERT;
           NOT_IN_EMPTY; PAIR_EQ] THEN
  COND_CASES_TAC THENL
   [ASM_SMT_TAC[FIELD_ONE_NE_NEG_ONE]; CONV_TAC NUM_REDUCE_CONV]);;

let EC_AUT_GENERIC = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728)
        ==> ec_aut(f,a1,a2,a3,a4,a6) =
            {(ring_1 f,ring_0 f,ring_0 f,ring_0 f),
             (ring_neg f (ring_1 f),ring_0 f,ring_neg f a1,ring_neg f a3)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_GENERIC_CARD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_ID_NEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
           NOT_IN_EMPTY] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The number of automorphisms over an algebraically closed field: 2 if j is *)
(* not 0 or 1728; otherwise 24 in characteristic 2, 12 in characteristic 3,  *)
(* 6 if j = 0 and 4 if j = 1728.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_HAS_SIZE_TRANSFER = prove
 (`!f a1 a2 a3 a4 a6 b1 b2 b3 b4 b6:A n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_isomorphic (f,a1,a2,a3,a4,a6) (f,b1,b2,b3,b4,b6) /\
        ec_aut(f,b1,b2,b3,b4,b6) HAS_SIZE n
        ==> ec_aut(f,a1,a2,a3,a4,a6) HAS_SIZE n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
    EC_AUT_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let HAS_SIZE_TRIPLE_DEPENDENT = prove
 (`!U:A->bool S:A->B->bool R:A->B->C->bool m n k.
        U HAS_SIZE m /\ (!u. u IN U ==> S u HAS_SIZE n) /\
        (!u s. u IN U /\ s IN S u ==> R u s HAS_SIZE k)
        ==> {(u,s,t) | u IN U /\ s IN S u /\ t IN R u s}
            HAS_SIZE (m * n * k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{(u,s,t) | u IN U /\ s IN S u /\ t IN R u s} =
    {(u:A,p:B#C) | u IN U /\ p IN {(s,t) | s IN S u /\ t IN R u s}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MAP_EVERY EXISTS_TAC [`u:A`; `(s:B,t:C)`] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`s:B`; `t:C`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_pair(lhs(concl th)) &&
        is_var(rhs(concl th)))) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN
      MAP_EVERY EXISTS_TAC [`u:A`; `s:B`; `t:C`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT THEN
  ASM_SIMP_TAC[]);;

let EC_AUT_CHAR2_0_HAS_SIZE = prove
 (`!f b3 b4 b6:A.
        algebraically_closed_field f /\ ring_char f = 2 /\
        b3 IN ring_carrier f /\ b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(b3 = ring_0 f)
        ==> ec_aut(f,ring_0 f,ring_0 f,b3,b4,b6) HAS_SIZE 24`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[EC_AUT_CHAR2_0] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{u | u IN ring_carrier f /\ ring_pow f u 3 = ring_1 f:A}`;
    `\u. {s | s IN ring_carrier f /\
              ring_add f (ring_pow f s 4) (ring_mul f b3 s) =
              ring_mul f (ring_add f (ring_1 f) u) b4:A}`;
    `\u:A s. {t | t IN ring_carrier f /\
                  ring_add f (ring_pow f t 2) (ring_mul f b3 t) =
                  ring_add f (ring_mul f (ring_pow f s 2) b4)
                             (ring_pow f s 6):A}`;
    `3`; `4`; `2`] HAS_SIZE_TRIPLE_DEPENDENT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THENL
     [MATCH_MP_TAC ALGCLOSED_ROOTS_OF_UNITY THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
      MATCH_MP_TAC CHAR2_QUARTIC_ROOTS THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_1];
      MATCH_MP_TAC CHAR2_QUADRATIC_ROOTS THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_POW]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; CONJ_ACI]]);;

let EC_AUT_CHAR3_0_HAS_SIZE = prove
 (`!f b4 b6:A.
        algebraically_closed_field f /\ ring_char f = 3 /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\ ~(b4 = ring_0 f)
        ==> ec_aut(f,ring_0 f,ring_0 f,ring_0 f,b4,b6) HAS_SIZE 12`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[EC_AUT_CHAR3_0] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{u | u IN ring_carrier f /\ ring_pow f u 4 = ring_1 f:A}`; `4`;
    `\u. {r | r IN ring_carrier f /\
              ring_add f (ring_pow f r 3) (ring_mul f b4 r) =
              ring_mul f (ring_sub f (ring_pow f u 2) (ring_1 f)) b6:A}`;
    `3`] HAS_SIZE_PRODUCT_DEPENDENT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_SIZE] THENL
     [MATCH_MP_TAC ALGCLOSED_ROOTS_OF_UNITY THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[];
      MATCH_MP_TAC CHAR3_CUBIC_ROOTS THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_1]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
    MESON_TAC[]]);;

let EC_AUT_SHORT_HAS_SIZE = prove
 (`!f A B:A.
        algebraically_closed_field f /\
        ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        A IN ring_carrier f /\ B IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B) = ring_0 f)
        ==> ec_aut(f,ring_0 f,ring_0 f,ring_0 f,A,B) HAS_SIZE
            (if A = ring_0 f then 6 else if B = ring_0 f then 4 else 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `f:A ring` FIELD_CHAR_NDIV) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `A:A`; `B:A`] EC_SHORT_DISC_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EC_AUT_SHORT] THEN
  MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
   [REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `A:A = ring_0 f` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~(B:A = ring_0 f)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{u | u IN ring_carrier f /\ ~(u = ring_0 f) /\
           ring_mul f (ring_pow f u 4) (ring_0 f) = ring_0 f /\
           ring_mul f (ring_pow f u 6) B = B} =
      {u | u IN ring_carrier f /\ ring_pow f u 6 = ring_1 f:A}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `v:A` THEN
      ASM_CASES_TAC `(v:A) IN ring_carrier f` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; FIELD_MUL_EQ_SELF_EQ] THEN
      EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC FIELD_POW_EQ_1_NONZERO THEN EXISTS_TAC `6` THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ASM_SIMP_TAC[HAS_SIZE; ALGCLOSED_ROOTS_OF_UNITY]];
    ALL_TAC] THEN
  ASM_CASES_TAC `B:A = ring_0 f` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `{u | u IN ring_carrier f /\ ~(u = ring_0 f) /\
           ring_mul f (ring_pow f u 4) A = A /\
           ring_mul f (ring_pow f u 6) (ring_0 f) = ring_0 f} =
      {u | u IN ring_carrier f /\ ring_pow f u 4 = ring_1 f:A}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `v:A` THEN
      ASM_CASES_TAC `(v:A) IN ring_carrier f` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; FIELD_MUL_EQ_SELF_EQ] THEN
      EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
      MATCH_MP_TAC FIELD_POW_EQ_1_NONZERO THEN EXISTS_TAC `4` THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ASM_SIMP_TAC[HAS_SIZE; ALGCLOSED_ROOTS_OF_UNITY]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{u | u IN ring_carrier f /\ ~(u = ring_0 f) /\
         ring_mul f (ring_pow f u 4) A = A /\
         ring_mul f (ring_pow f u 6) B = B} =
    {ring_1 f, ring_neg f (ring_1 f):A}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `v:A` THEN
    ASM_CASES_TAC `(v:A) IN ring_carrier f` THEN
    ASM_SIMP_TAC[FIELD_POW46_EQ_1] THENL
     [EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_NEG_EQ_0; RING_1];
      ASM_MESON_TAC[RING_1; RING_NEG]];
    REWRITE_TAC[HAS_SIZE] THEN
    SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; IN_INSERT;
             NOT_IN_EMPTY] THEN
    COND_CASES_TAC THENL
     [ASM_MESON_TAC[FIELD_ONE_NE_NEG_ONE]; CONV_TAC NUM_REDUCE_CONV]]);;

let EC_AUT_CARD = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> FINITE(ec_aut(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_aut(f,a1,a2,a3,a4,a6)) =
            if ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f) /\
               ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728) then 2
            else if ring_char f = 2 then 24
            else if ring_char f = 3 then 12
            else if ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f then 6
            else 4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[GSYM HAS_SIZE] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[HAS_SIZE; EC_AUT_GENERIC_CARD]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
  SUBGOAL_THEN
   `ring_char(f:A ring) = 2 \/ ring_char f = 3
    ==> ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f`
  ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPEC `f:A ring` EC_CHAR23_1728) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR2_FORM) THEN
    ASM_SIMP_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`u:A`; `r:A`; `s:A`; `t:A`; `b3:A`; `b4:A`; `b6:A`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EC_AUT_HAS_SIZE_TRANSFER THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `ring_0 f:A`; `b3:A`; `b4:A`;
                          `b6:A`] THEN
    ASM_SIMP_TAC[EC_AUT_CHAR2_0_HAS_SIZE] THEN REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 3` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_CHAR3_FORM) THEN
    ASM_SIMP_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`; `b4:A`; `b6:A`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EC_AUT_HAS_SIZE_TRANSFER THEN
    MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `b4:A`;
                          `b6:A`] THEN
    ASM_SIMP_TAC[EC_AUT_CHAR3_0_HAS_SIZE] THEN REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_SHORT_FORM) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `r:A`; `s:A`; `t:A`; `A:A`; `B:A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ec_isomorphic (f,a1,a2,a3,a4,a6)
                  (f,ring_0 f,ring_0 f,ring_0 f,A,B:A)` ASSUME_TAC THENL
   [REWRITE_TAC[ec_isomorphic] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `r:A`; `s:A`; `t:A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `A:A`; `B:A`]
    EC_ISOMORPHIC_JINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `A:A`; `B:A`; `A:A`; `B:A`] EC_SHORT_JINV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EC_AUT_HAS_SIZE_TRANSFER THEN
  MAP_EVERY EXISTS_TAC [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `A:A`;
                        `B:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`f:A ring`; `A:A`; `B:A`] EC_AUT_SHORT_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `6`; `3`] FIELD_OF_NUM_NZ23) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `A:A = ring_0 f` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `B:A = ring_0 f` SUBST1_TAC THENL
   [ASM_SMT_TAC[]; REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The automorphism group is cyclic except when j = 0 in characteristic 2 or *)
(* 3; over an algebraically closed field it is then Z/6, Z/4 or Z/2.         *)
(* ------------------------------------------------------------------------- *)

let EC_COV_MUL_SCALAR = prove
 (`!f u v:A.
        u IN ring_carrier f /\ v IN ring_carrier f
        ==> ec_cov_mul f (u,ring_0 f,ring_0 f,ring_0 f)
                         (v,ring_0 f,ring_0 f,ring_0 f) =
            (ring_mul f u v,ring_0 f,ring_0 f,ring_0 f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov_mul; PAIR_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_LZERO; RING_POW;
               RING_0]);;

let EC_COV_POW_SCALAR = prove
 (`!f u:A n.
        field f /\ u IN ring_carrier f
        ==> group_pow (ec_cov_group f) (u,ring_0 f,ring_0 f,ring_0 f) n =
            (ring_pow f u n,ring_0 f,ring_0 f,ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; EC_COV_GROUP; ring_pow] THEN
  ASM_SIMP_TAC[EC_COV_MUL_SCALAR; RING_POW]);;

let EC_AUT_SHORT_CYCLIC = prove
 (`!f A B:A.
        field f /\ ~(ring_char f = 2) /\ ~(ring_char f = 3) /\
        A IN ring_carrier f /\ B IN ring_carrier f /\
        ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,A,B) = ring_0 f)
        ==> cyclic_group(ec_aut_group(f,ring_0 f,ring_0 f,ring_0 f,A,B))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `A:A`; `B:A`] EC_SHORT_DISC_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_ABELIAN_GROUP_CYCLIC_TORSION THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `A:A`; `B:A`] EC_AUT_GROUP) THEN
  ASM_SIMP_TAC[RING_0] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[abelian_group; GROUP_POW_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[ec_aut_group; GROUP_POW_SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[EC_AUT_SHORT; FORALL_IN_IMAGE_2; IN_ELIM_THM;
               EC_COV_MUL_SCALAR; EC_COV_POW_SCALAR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL_SYM];
    MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{u | u IN ring_carrier f /\ ring_pow f u 12 = ring_1 f:A}` THEN
    ASM_SIMP_TAC[ROOTS_OF_UNITY_BOUND; FIELD_IMP_INTEGRAL_DOMAIN;
                 ARITH_RULE `1 <= 12`] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `v:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `A:A = ring_0 f` THENL
     [SUBGOAL_THEN `ring_pow f v 6 = ring_1 f:A` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_MUL_EQ_SELF_EQ; RING_POW]; ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `12 = 6 * 2`] THEN
      ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
      SUBGOAL_THEN `ring_pow f v 4 = ring_1 f:A` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_MUL_EQ_SELF_EQ; RING_POW]; ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `12 = 4 * 3`] THEN
      ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    TRANS_TAC LE_TRANS
     `CARD (IMAGE (\u. (u,ring_0 f,ring_0 f,ring_0 f))
                  {u | u IN ring_carrier f /\
                       ring_pow f u l = ring_1 f:A})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                    FORALL_IN_IMAGE] THEN
        X_GEN_TAC `v:A` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[EC_COV_POW_SCALAR; PAIR_EQ] THEN REPEAT DISCH_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `v:A` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        MATCH_MP_TAC FINITE_IMAGE THEN
        ASM_SMT_TAC[ROOTS_OF_UNITY_BOUND; FIELD_IMP_INTEGRAL_DOMAIN;
                      PRIME_IMP_NZ; LE_1]];
      TRANS_TAC LE_TRANS
       `CARD {u | u IN ring_carrier f /\ ring_pow f u l = ring_1 f:A}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_LE THEN
        ASM_SMT_TAC[ROOTS_OF_UNITY_BOUND; FIELD_IMP_INTEGRAL_DOMAIN;
                      PRIME_IMP_NZ; LE_1];
        ASM_SMT_TAC[ROOTS_OF_UNITY_BOUND; FIELD_IMP_INTEGRAL_DOMAIN;
                      PRIME_IMP_NZ; LE_1]]]]);;

let EC_AUT_CYCLIC = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~((ring_char f = 2 \/ ring_char f = 3) /\
          ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> cyclic_group(ec_aut_group(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `ring_char(f:A ring) = 2 \/ ring_char(f:A ring) = 3` THENL
   [SUBGOAL_THEN
     `~(ec_jinv(f:A ring,a1,a2,a3,a4,a6) = ring_0 f) /\
      ~(ec_jinv(f:A ring,a1,a2,a3,a4,a6) = ring_of_num f 1728)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[EC_CHAR23_1728]; ALL_TAC] THEN
    MATCH_MP_TAC PRIME_ORDER_IMP_CYCLIC_GROUP THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_AUT_GENERIC_CARD) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_AUT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[PRIME_2];
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
      EC_SHORT_FORM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:A#A#A#A`; `A:A`; `B:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ec_isomorphic (f:A ring,a1,a2,a3,a4,a6)
                    (f,ring_0 f,ring_0 f,ring_0 f,A,B)`
    ASSUME_TAC THENL
     [REWRITE_TAC[EC_ISOMORPHIC_ALT] THEN EXISTS_TAC `g:A#A#A#A` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `A:A`; `B:A`]
      EC_AUT_ISOMORPHIC) THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `A:A`; `B:A`]
      EC_ISOMORPHIC_JINV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISCH_THEN(SUBST1_TAC o
      MATCH_MP ISOMORPHIC_GROUP_CYCLICITY o CONJUNCT1) THEN
    MATCH_MP_TAC EC_AUT_SHORT_CYCLIC THEN ASM_SMT_TAC[]]);;

let EC_AUT_INTEGER_MOD_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~((ring_char f = 2 \/ ring_char f = 3) /\
          ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_aut_group(f,a1,a2,a3,a4,a6) isomorphic_group
            integer_mod_group
             (if ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f then 6
              else if ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728 then 4
              else 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `ec_aut_group(f:A ring,a1,a2,a3,a4,a6)`
    ISOMORPHIC_FINITE_CYCLIC_INTEGER_MOD_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_CARD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_CYCLIC) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_AUT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] EQ_IMP) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `f:A ring` EC_CHAR23_1728) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* When j = 0 in characteristic 2 or 3 the automorphism group over an        *)
(* algebraically closed field is not abelian.                                *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_CHAR2_NONABELIAN = prove
 (`!f:A ring.
        algebraically_closed_field f /\ ring_char f = 2
        ==> ~abelian_group(ec_aut_group(f,ring_0 f,ring_0 f,ring_1 f,
                                        ring_0 f,ring_0 f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `ring_1 f:A`]
    ALGCLOSED_QUADRATIC_ROOT) THEN
  ASM_SIMP_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(w = ring_0 f) /\ ~(w = ring_1 f:A)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow f w 3 =
    ring_add f (ring_1 f)
              (ring_mul f (ring_of_num f 2) (ring_sub f w (ring_1 f))):A`
  MP_TAC THENL
   [UNDISCH_TAC `ring_add f (ring_pow f w 2) (ring_mul f (ring_1 f) w) =
                 ring_1 f:A` THEN
    UNDISCH_TAC `(w:A) IN ring_carrier f` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` RING_CHAR2_NUMS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB; RING_1; RING_ADD_RZERO] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
                 `ring_0 f:A`; `ring_0 f:A`] EC_AUT_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `ring_0 f:A`; `ring_0 f:A`]
    EC_AUT_CHAR2_0) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `abelian_group(ec_aut_group(f:A ring,ring_0 f,ring_0 f,ring_1 f,
                                          ring_0 f,ring_0 f))` THEN
  ASM_REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`(w,ring_0 f,ring_0 f,ring_0 f):A#A#A#A`;
                             `(ring_1 f,ring_1 f,ring_1 f,w):A#A#A#A`]) THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; ec_cov_mul; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[IN_ELIM_TRIPLE_THM; PAIR_EQ] THEN
  SUBGOAL_THEN `ring_add f (ring_1 f) (ring_1 f) = ring_0 f:A` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_RULE
     `!f:A ring. ring_of_num f 2 = ring_add f (ring_1 f) (ring_1 f)`];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p ==> q)`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`w:A`; `ring_0 f:A`; `ring_0 f:A`];
      MAP_EVERY EXISTS_TAC [`ring_1 f:A`; `ring_1 f:A`; `w:A`]] THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_POW_ZERO; RING_0; RING_1; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LID;
                 RING_ADD; ARITH_EQ];
    ASM_SIMP_TAC[RING_MUL_RID; RING_ADD_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_1]]);;

let EC_AUT_CHAR3_NONABELIAN = prove
 (`!f:A ring.
        algebraically_closed_field f /\ ring_char f = 3
        ==> ~abelian_group(ec_aut_group(f,ring_0 f,ring_0 f,ring_0 f,
                                        ring_1 f,ring_0 f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `2`; `ring_neg f (ring_1 f):A`]
    ALGCLOSED_POW_ROOT) THEN
  ASM_SIMP_TAC[RING_1; RING_NEG; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(i = ring_0 f:A) /\ ring_pow f i 4 = ring_1 f /\
    ring_add f (ring_pow f i 3) i = ring_0 f /\
    ~(ring_mul f (ring_neg f (ring_1 f)) i = i)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:A ring` RING_CHAR3_FACTS) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
    UNDISCH_TAC `~(ring_of_num f 2 = ring_0 f:A)` THEN
    UNDISCH_TAC `ring_pow f i 2 = ring_neg f (ring_1 f):A` THEN
    UNDISCH_TAC `(i:A) IN ring_carrier f` THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN REPEAT DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(ring_1 f = ring_0 f:A)` THEN
      REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num f 2 = ring_0 f:A)` THEN
      REWRITE_TAC[] THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN RING_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `ring_1 f:A`; `ring_0 f:A`] EC_AUT_GROUP) THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_1 f:A`; `ring_0 f:A`] EC_AUT_CHAR3_0) THEN
  ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL] THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `abelian_group(ec_aut_group(f:A ring,ring_0 f,ring_0 f,ring_0 f,
                                          ring_1 f,ring_0 f))` THEN
  ASM_REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`(i,ring_0 f,ring_0 f,ring_0 f):A#A#A#A`;
                             `(ring_1 f,i,ring_0 f,ring_0 f):A#A#A#A`]) THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; ec_cov_mul; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[IN_ELIM_PAIR_THM; PAIR_EQ] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p ==> q)`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`i:A`; `ring_0 f:A`];
      MAP_EVERY EXISTS_TAC [`ring_1 f:A`; `i:A`]] THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_POW_ZERO; RING_0; RING_1; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LID;
                 RING_ADD; RING_SUB; RING_NEG; RING_SUB_REFL; ARITH_EQ];
    ASM_SIMP_TAC[RING_MUL_RID; RING_ADD_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
                 RING_MUL_LID; RING_1; RING_0; RING_POW_ONE; RING_MUL;
                 RING_NEG]]);;

let EC_AUT_NONABELIAN = prove
 (`!f a1 a2 a3 a4 a6:A.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (ring_char f = 2 \/ ring_char f = 3) /\
        ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f
        ==> ~abelian_group(ec_aut_group(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!b1 b2 b3 b4 b6:A.
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
        b3 IN ring_carrier f /\ b4 IN ring_carrier f /\
        b6 IN ring_carrier f /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        ec_jinv(f,b1,b2,b3,b4,b6) = ring_0 f /\
        ~abelian_group(ec_aut_group(f,b1,b2,b3,b4,b6))
        ==> ~abelian_group(ec_aut_group(f,a1,a2,a3,a4,a6))`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_JINV_ISOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`]
      EC_AUT_ISOMORPHIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_ABELIANNESS o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`;
      `ring_0 f:A`] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`;
                   `ring_0 f:A`] EC_CHAR2_JINV) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_POW_ONE; FIELD_NONTRIVIAL;
                 EC_AUT_CHAR2_NONABELIAN];
    MAP_EVERY EXISTS_TAC
     [`ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`; `ring_1 f:A`;
      `ring_0 f:A`] THEN
    MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_1 f:A`; `ring_0 f:A`]
      EC_CHAR3_JINV) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_POW_ONE; RING_NEG_EQ_0;
                 FIELD_NONTRIVIAL; EC_AUT_CHAR3_NONABELIAN]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecjinv_iface;;
type_invention_error := ellport_ecjinv_tie;;
