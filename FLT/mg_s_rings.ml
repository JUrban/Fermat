(* ========================================================================= *)
(* Two discrete valuation rings inside the complex numbers.                  *)
(*                                                                           *)
(*   MG_S_RING2   a ring with residue field F_2 that holds i and the image   *)
(*                of Z[sqrt -2]: Z[zeta_8] made local at 1 - zeta_8.         *)
(*   MG_S_RING3   a ring with residue field F_3 that holds a primitive cube  *)
(*                root of unity omega and the image of Z[sqrt -2], with      *)
(*                the residue map lt_red on Z[sqrt -2]: Z[sqrt -2, omega]    *)
(*                made local at 1 + sqrt -2 omega.                           *)
(*                                                                           *)
(* Both come from one construction: for a subring oo of the complex numbers  *)
(* and a ring homomorphism res of oo onto a field, mgs_loc oo kf res is the  *)
(* ring of the z with s z in oo for some s in oo outside the kernel of res,  *)
(* and mgs_locmap oo kf res extends res to it. If the kernel holds an        *)
(* element t such that every nonzero element of oo is a power of t times an  *)
(* element outside the kernel, the ring is a discrete valuation ring with    *)
(* uniformizer t (UNIFORMIZER_UNIT_POW_IMP_DVR of ANT/dedekind_struct.ml).   *)
(* The two orders are given by integer coordinates in a basis; the bases     *)
(* are independent since sqrt 2 and sqrt 6 are irrational                    *)
(* (IRRATIONAL_SQRT_NONSQUARE of 100/sqrt.ml), and the norm form bounds the  *)
(* number of divisions by t.                                                 *)
(* ========================================================================= *)

let mg_s_rings_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_defs.ml";;
type_invention_error := mg_s_rings_saved_tie;;

let mg_s_rings_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A subring oo of the complex numbers with a homomorphism res onto a field  *)
(* kf: the ring of the z with s z in oo for some s in oo outside the kernel  *)
(* of res, and the extension of res to this ring.                            *)
(* ------------------------------------------------------------------------- *)

let mgs_loc = new_definition
 `mgs_loc (oo:complex->bool) (kf:K ring) (res:complex->K) =
        {z | ?s. s IN oo /\ ~(res s = ring_0 kf) /\ s * z IN oo}`;;

let mgs_locmap = new_definition
 `mgs_locmap (oo:complex->bool) (kf:K ring) (res:complex->K) (z:complex) =
        @r. r IN ring_carrier kf /\
            ?s. s IN oo /\ ~(res s = ring_0 kf) /\ s * z IN oo /\
                ring_mul kf r (res s) = res(s * z)`;;

(* The hypotheses in the terms of the complex numbers.                       *)
let MGSO_ORDER_FACTS = prove
 (`!(oo:complex->bool) (kf:K ring) res.
        oo subring_of complex_ring /\ field kf /\
        ring_epimorphism(subring_generated complex_ring oo,kf) res
        ==> Cx(&0) IN oo /\ Cx(&1) IN oo /\
            (!x. x IN oo ==> --x IN oo) /\
            (!x y. x IN oo /\ y IN oo ==> x + y IN oo) /\
            (!x y. x IN oo /\ y IN oo ==> x * y IN oo) /\
            (!x. x IN oo ==> res x IN ring_carrier kf) /\
            res(Cx(&0)) = ring_0 kf /\ res(Cx(&1)) = ring_1 kf /\
            (!x y. x IN oo /\ y IN oo
                   ==> res(x + y) = ring_add kf (res x) (res y)) /\
            (!x y. x IN oo /\ y IN oo
                   ==> res(x * y) = ring_mul kf (res x) (res y)) /\
            (!a. a IN ring_carrier kf ==> ?x. x IN oo /\ res x = a) /\
            integral_domain kf /\ ~(ring_1 kf = ring_0 kf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  ASM_REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED;
                  COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:K` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]);;

(* The ring of fractions is a subring that holds oo.                         *)
let MGSO_LOC_SUBRING = prove
 (`!(oo:complex->bool) (kf:K ring) res.
        oo subring_of complex_ring /\ field kf /\
        ring_epimorphism(subring_generated complex_ring oo,kf) res
        ==> mgs_loc oo kf res subring_of complex_ring /\
            oo SUBSET mgs_loc oo kf res`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MGSO_ORDER_FACTS) THEN
  REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES; mgs_loc; IN_ELIM_THM; SUBSET;
              IN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `Cx(&1)` THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
    EXISTS_TAC `Cx(&1)` THEN ASM_REWRITE_TAC[COMPLEX_MUL_RID];
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `s:complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `s:complex` THEN ASM_SIMP_TAC[COMPLEX_MUL_RNEG];
    MAP_EVERY X_GEN_TAC [`z:complex`; `z':complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:complex` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `s':complex` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `s * s':complex` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    SUBGOAL_THEN `(s * s') * (z + z') = s' * (s * z) + s * (s' * z'):complex`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`z:complex`; `z':complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `s:complex` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `s':complex` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `s * s':complex` THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    SUBGOAL_THEN `(s * s') * (z * z') = (s * z) * (s' * z'):complex`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]];
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN EXISTS_TAC `Cx(&1)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* The extended map: for every denominator s of z its value r is in kf and   *)
(* r res(s) = res(s z).                                                      *)
let MGSO_LOC_MAP = prove
 (`!(oo:complex->bool) (kf:K ring) res.
        oo subring_of complex_ring /\ field kf /\
        ring_epimorphism(subring_generated complex_ring oo,kf) res
        ==> !z s. s IN oo /\ ~(res s = ring_0 kf) /\ s * z IN oo
                  ==> mgs_locmap oo kf res z IN ring_carrier kf /\
                      ring_mul kf (mgs_locmap oo kf res z) (res s) =
                      res(s * z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`oo:complex->bool`; `kf:K ring`; `res:complex->K`]
    MGSO_ORDER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `s:complex`] THEN STRIP_TAC THEN
  REWRITE_TAC[mgs_locmap] THEN
  ABBREV_TAC
   `r0 = @r. r IN ring_carrier kf /\
             ?s. s IN oo /\ ~(res s = ring_0 kf) /\ s * z IN oo /\
                 ring_mul kf r (res s) = (res:complex->K)(s * z)` THEN
  SUBGOAL_THEN
   `r0 IN ring_carrier kf /\
    ?s1. s1 IN oo /\ ~(res s1 = ring_0 kf) /\ s1 * z IN oo /\
         ring_mul kf r0 (res s1) = (res:complex->K)(s1 * z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `ring_mul kf ((res:complex->K)(s * z)) (ring_inv kf (res s))`
    THEN CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    EXISTS_TAC `s:complex` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`kf:K ring`; `(res:complex->K) s1`] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul kf (ring_mul kf r0 (res s1)) ((res:complex->K) s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r x a) b = ring_mul r (ring_mul r x b) (a:K)`) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul kf (res(s1 * z)) (res s) = (res:complex->K)((s1 * z) * s) /\
      ring_mul kf (res(s * z)) (res s1) = (res:complex->K)((s * z) * s1)`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[]; AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]]);;

(* On oo the extended map is res.                                            *)
let MGSO_LOC_MAP_ORDER = prove
 (`!(oo:complex->bool) (kf:K ring) res.
        oo subring_of complex_ring /\ field kf /\
        ring_epimorphism(subring_generated complex_ring oo,kf) res
        ==> !x. x IN oo ==> mgs_locmap oo kf res x = res x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSO_ORDER_FACTS) THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:complex`; `Cx(&1)`] o
    MATCH_MP MGSO_LOC_MAP) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_MUL_RID THEN FIRST_ASSUM ACCEPT_TAC);;

(* The extended map is additive.                                             *)
let MGSO_LOC_MAP_ADD = prove
 (`!(oo:complex->bool) (kf:K ring) res.
        oo subring_of complex_ring /\ field kf /\
        ring_epimorphism(subring_generated complex_ring oo,kf) res
        ==> !z z'. z IN mgs_loc oo kf res /\ z' IN mgs_loc oo kf res
                   ==> mgs_locmap oo kf res (z + z') =
                       ring_add kf (mgs_locmap oo kf res z)
                                   (mgs_locmap oo kf res z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`oo:complex->bool`; `kf:K ring`; `res:complex->K`]
    MGSO_ORDER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`oo:complex->bool`; `kf:K ring`; `res:complex->K`]
    MGSO_LOC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `pl = mgs_locmap oo (kf:K ring) res` THEN
  DISCH_THEN(LABEL_TAC "pl") THEN
  REWRITE_TAC[mgs_loc; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `z':complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:complex` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `s':complex` STRIP_ASSUME_TAC)) THEN
  USE_THEN "pl" (MP_TAC o SPECL [`z:complex`; `s:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "pl" (MP_TAC o SPECL [`z':complex`; `s':complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(pl:complex->K)(z + z') IN ring_carrier kf /\
    ring_mul kf (pl(z + z')) (ring_mul kf (res s) (res s')) =
    ring_add kf (ring_mul kf (res s') (res(s * z)))
                (ring_mul kf (res s) (res(s' * z')))`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "pl" (MP_TAC o SPECL [`z + z':complex`; `s * s':complex`])
    THEN
    SUBGOAL_THEN `(s * s') * (z + z') = s' * (s * z) + s * (s' * z'):complex`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`kf:K ring`; `ring_mul kf ((res:complex->K) s) (res s')`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  SUBST1_TAC(SYM(ASSUME
   `ring_mul kf ((pl:complex->K) z) (res s) = res(s * z)`)) THEN
  SUBST1_TAC(SYM(ASSUME
   `ring_mul kf ((pl:complex->K) z') (res s') = res(s' * z')`)) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_add r (ring_mul r a' (ring_mul r p a))
               (ring_mul r a (ring_mul r p' a')) =
    ring_mul r (ring_add r p p') (ring_mul r a (a':K))`) THEN
  ASM_SIMP_TAC[]);;

(* The extended map is multiplicative.                                       *)
let MGSO_LOC_MAP_MUL = prove
 (`!(oo:complex->bool) (kf:K ring) res.
        oo subring_of complex_ring /\ field kf /\
        ring_epimorphism(subring_generated complex_ring oo,kf) res
        ==> !z z'. z IN mgs_loc oo kf res /\ z' IN mgs_loc oo kf res
                   ==> mgs_locmap oo kf res (z * z') =
                       ring_mul kf (mgs_locmap oo kf res z)
                                   (mgs_locmap oo kf res z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`oo:complex->bool`; `kf:K ring`; `res:complex->K`]
    MGSO_ORDER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`oo:complex->bool`; `kf:K ring`; `res:complex->K`]
    MGSO_LOC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `pl = mgs_locmap oo (kf:K ring) res` THEN
  DISCH_THEN(LABEL_TAC "pl") THEN
  REWRITE_TAC[mgs_loc; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `z':complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:complex` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `s':complex` STRIP_ASSUME_TAC)) THEN
  USE_THEN "pl" (MP_TAC o SPECL [`z:complex`; `s:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "pl" (MP_TAC o SPECL [`z':complex`; `s':complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(pl:complex->K)(z * z') IN ring_carrier kf /\
    ring_mul kf (pl(z * z')) (ring_mul kf (res s) (res s')) =
    ring_mul kf (res(s * z)) (res(s' * z'))`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "pl" (MP_TAC o SPECL [`z * z':complex`; `s * s':complex`])
    THEN
    SUBGOAL_THEN `(s * s') * (z * z') = (s * z) * (s' * z'):complex`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`kf:K ring`; `ring_mul kf ((res:complex->K) s) (res s')`] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  SUBST1_TAC(SYM(ASSUME
   `ring_mul kf ((pl:complex->K) z) (res s) = res(s * z)`)) THEN
  SUBST1_TAC(SYM(ASSUME
   `ring_mul kf ((pl:complex->K) z') (res s') = res(s' * z')`)) THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r (ring_mul r p a) (ring_mul r p' a') =
    ring_mul r (ring_mul r p p') (ring_mul r a (a':K))`) THEN
  ASM_SIMP_TAC[]);;

(* The units of the ring of fractions are the elements outside the kernel of *)
(* the extended map.                                                         *)
let MGSO_LOC_UNIT = prove
 (`!(oo:complex->bool) (kf:K ring) res.
        oo subring_of complex_ring /\ field kf /\
        ring_epimorphism(subring_generated complex_ring oo,kf) res
        ==> !z. z IN mgs_loc oo kf res
                ==> (ring_unit (subring_generated complex_ring
                                 (mgs_loc oo kf res)) z <=>
                     ~(mgs_locmap oo kf res z = ring_0 kf))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSO_ORDER_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSO_LOC_SUBRING) THEN
  FIRST_ASSUM(LABEL_TAC "pl" o MATCH_MP MGSO_LOC_MAP) THEN
  FIRST_ASSUM(LABEL_TAC "mul" o MATCH_MP MGSO_LOC_MAP_MUL) THEN
  FIRST_ASSUM(LABEL_TAC "ord" o MATCH_MP MGSO_LOC_MAP_ORDER) THEN
  SUBGOAL_THEN
   `!w. w IN mgs_loc oo kf res
        ==> mgs_locmap oo kf res w IN ring_carrier (kf:K ring)`
   (LABEL_TAC "car") THENL
   [REWRITE_TAC[mgs_loc; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "pl" (MP_TAC o SPECL [`w:complex`; `s:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
    USE_THEN "mul" (MP_TAC o SPECL [`z:complex`; `w:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "ord" (MP_TAC o SPEC `Cx(&1)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "car" (MP_TAC o SPEC `w:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `z IN mgs_loc oo (kf:K ring) res` THEN
  REWRITE_TAC[mgs_loc; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:complex` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "pl" (MP_TAC o SPECL [`z:complex`; `s:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~((res:complex->K)(s * z) = ring_0 kf)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((res:complex->K)(s * Cx(&0)) = ring_0 kf)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  EXISTS_TAC `inv z:complex` THEN ASM_SIMP_TAC[COMPLEX_MUL_RINV] THEN
  EXISTS_TAC `s * z:complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s * z) * inv z = (s:complex)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* If the kernel holds t and every nonzero element of oo is a power of t     *)
(* times an element outside the kernel, the ring of fractions is a discrete  *)
(* valuation ring.                                                           *)
let MGSO_LOC_DVR = prove
 (`!(oo:complex->bool) (kf:K ring) res t.
        (oo subring_of complex_ring /\ field kf /\
         ring_epimorphism(subring_generated complex_ring oo,kf) res) /\
        t IN oo /\ res t = ring_0 kf /\ ~(t = Cx(&0)) /\
        (!x. x IN oo /\ ~(x = Cx(&0))
             ==> ?n y. y IN oo /\ ~(res y = ring_0 kf) /\ x = t pow n * y)
        ==> DVR(subring_generated complex_ring (mgs_loc oo kf res))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "div"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSO_ORDER_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSO_LOC_SUBRING) THEN
  FIRST_ASSUM(LABEL_TAC "pl" o MATCH_MP MGSO_LOC_MAP) THEN
  FIRST_ASSUM(LABEL_TAC "ord" o MATCH_MP MGSO_LOC_MAP_ORDER) THEN
  FIRST_ASSUM(LABEL_TAC "unit" o MATCH_MP MGSO_LOC_UNIT) THEN
  SUBGOAL_THEN `t IN mgs_loc oo (kf:K ring) res` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring (mgs_loc oo (kf:K ring) res)`;
    `t:complex`] UNIFORMIZER_UNIT_POW_IMP_DVR) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
               COMPLEX_RING_POW; COMPLEX_RING_CLAUSES; COMPLEX_POW_EQ_0] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
  UNDISCH_TAC `x IN mgs_loc oo (kf:K ring) res` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [mgs_loc] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(s = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((res:complex->K)(Cx(&0)) = ring_0 kf)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "div" (MP_TAC o SPEC `s * x:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[COMPLEX_ENTIRE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `y:complex`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `y * inv s:complex`] THEN
  SUBGOAL_THEN `s * (y * inv s) = (y:complex)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(s = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `y * inv s IN mgs_loc oo (kf:K ring) res` ASSUME_TAC THENL
   [REWRITE_TAC[mgs_loc; IN_ELIM_THM] THEN EXISTS_TAC `s:complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[] THEN
    USE_THEN "pl" (MP_TAC o SPECL [`y * inv s:complex`; `s:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((res:complex->K) y = ring_0 kf)` THEN REWRITE_TAC[] THEN
    UNDISCH_THEN
     `ring_mul kf (mgs_locmap oo kf res (y * inv s)) (res s) =
      (res:complex->K) y` (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SIMP_TAC[];
    UNDISCH_TAC `s * x = t pow n * (y:complex)` THEN
    UNDISCH_TAC `~(s = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]);;

(* The ring of fractions with its residue map.                               *)
let MGSO_LOC_RES_RING = prove
 (`!(oo:complex->bool) (kf:K ring) res t.
        (oo subring_of complex_ring /\ field kf /\
         ring_epimorphism(subring_generated complex_ring oo,kf) res) /\
        t IN oo /\ res t = ring_0 kf /\ ~(t = Cx(&0)) /\
        (!x. x IN oo /\ ~(x = Cx(&0))
             ==> ?n y. y IN oo /\ ~(res y = ring_0 kf) /\ x = t pow n * y)
        ==> mgs_res_ring (mgs_loc oo kf res) kf (mgs_locmap oo kf res) /\
            oo SUBSET mgs_loc oo kf res /\
            (!x. x IN oo ==> mgs_locmap oo kf res x = res x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MGSO_LOC_DVR) THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1 o check (is_conj o concl)) THEN
  FIRST_ASSUM(fun th ->
    let f = MATCH_MP MGSO_ORDER_FACTS th in
    STRIP_ASSUME_TAC f THEN LABEL_TAC "surj" (el 10 (CONJUNCTS f))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSO_LOC_SUBRING) THEN
  FIRST_ASSUM(LABEL_TAC "pl" o MATCH_MP MGSO_LOC_MAP) THEN
  FIRST_ASSUM(LABEL_TAC "add" o MATCH_MP MGSO_LOC_MAP_ADD) THEN
  FIRST_ASSUM(LABEL_TAC "mul" o MATCH_MP MGSO_LOC_MAP_MUL) THEN
  FIRST_ASSUM(LABEL_TAC "ord" o MATCH_MP MGSO_LOC_MAP_ORDER) THEN
  FIRST_ASSUM(LABEL_TAC "unit" o MATCH_MP MGSO_LOC_UNIT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  SUBGOAL_THEN
   `!w. w IN mgs_loc oo kf res
        ==> mgs_locmap oo kf res w IN ring_carrier (kf:K ring)`
   (LABEL_TAC "car") THENL
   [REWRITE_TAC[mgs_loc; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "pl" (MP_TAC o SPECL [`w:complex`; `s:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[mgs_res_ring; residue_map; ring_epimorphism; ring_kernel]
  THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "car" ACCEPT_TAC;
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "car" ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
    USE_THEN "surj" (MP_TAC o SPEC `a:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:complex` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN mgs_loc oo (kf:K ring) res` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Irrational square roots, for the independence of the bases.               *)
(* ------------------------------------------------------------------------- *)

let MGSO_NONSQUARE = prove
 (`!D. (?k. k EXP 2 < D /\ D < (k + 1) EXP 2) ==> ~(?m. D = m EXP 2)`,
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  DISJ_CASES_TAC(ARITH_RULE `m <= k \/ k + 1 <= m`) THENL
   [UNDISCH_TAC `k EXP 2 < m EXP 2` THEN
    ASM_REWRITE_TAC[NOT_LT; EXP_MONO_LE];
    UNDISCH_TAC `m EXP 2 < (k + 1) EXP 2` THEN
    ASM_REWRITE_TAC[NOT_LT; EXP_MONO_LE]]);;

(* If s^2 = D is not a square, 1 and s are independent over the integers.    *)
let MGSO_IRRATIONAL = prove
 (`!D (s:real).
        ~(?m. D = m EXP 2) /\ s pow 2 = &D
        ==> !m n. real_of_int m + real_of_int n * s = &0
                  ==> m = &0 /\ n = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `n:int = &0` THENL
   [ASM_REWRITE_TAC[int_of_num_th; REAL_MUL_LZERO; REAL_ADD_RID] THEN
    REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rational(sqrt(&D))`
   (fun th -> ASM_MESON_TAC[th; IRRATIONAL_SQRT_NONSQUARE]) THEN
  SUBGOAL_THEN `~(real_of_int n = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq]; ALL_TAC] THEN
  REWRITE_TAC[rational] THEN
  MAP_EVERY EXISTS_TAC [`abs(real_of_int m)`; `abs(real_of_int n)`] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT; REAL_ABS_ZERO] THEN
  UNDISCH_THEN `(s:real) pow 2 = &D` (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[POW_2_SQRT_ABS; GSYM REAL_ABS_DIV] THEN
  MATCH_MP_TAC(REAL_ARITH `(s:real) = --x ==> abs s = abs x`) THEN
  UNDISCH_TAC `real_of_int m + real_of_int n * s = &0` THEN
  UNDISCH_TAC `~(real_of_int n = &0)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The order Z[zeta_8] in the basis 1, zeta_8, i, i zeta_8.                  *)
(* ------------------------------------------------------------------------- *)

let mgs_z8 = new_definition
 `mgs_z8 = Cx(sqrt(&2) / &2) * (Cx(&1) + ii)`;;

let mgs_el2 = new_definition
 `mgs_el2 (a:int) (b:int) (c:int) (d:int) =
        Cx(real_of_int a) + Cx(real_of_int b) * mgs_z8 +
        Cx(real_of_int c) * ii + Cx(real_of_int d) * ii * mgs_z8`;;

let MGSO_Z8_SQUARE = prove
 (`mgs_z8 pow 2 = ii`,
  REWRITE_TAC[mgs_z8; COMPLEX_POW_MUL; GSYM CX_POW] THEN
  SUBGOAL_THEN `(sqrt(&2) / &2) pow 2 = &1 / &2` SUBST1_TAC THENL
   [SIMP_TAC[REAL_POW_DIV; SQRT_POW_2; REAL_POS] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[CX_DIV] THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD]);;

let MGSO_EL2_PARTS = prove
 (`!a b c d.
        mgs_el2 a b c d =
        Cx(real_of_int a +
           (real_of_int b - real_of_int d) * sqrt(&2) / &2) +
        ii * Cx(real_of_int c +
                (real_of_int b + real_of_int d) * sqrt(&2) / &2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_el2; mgs_z8; CX_ADD; CX_SUB; CX_MUL] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* The basis is independent over the integers.                               *)
let MGSO_EL2_EQ_0 = prove
 (`!a b c d. mgs_el2 a b c d = Cx(&0) <=>
             a = &0 /\ b = &0 /\ c = &0 /\ d = &0`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN
    ASM_REWRITE_TAC[mgs_el2; int_of_num_th; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_LID]] THEN
  REWRITE_TAC[MGSO_EL2_PARTS; COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_II;
              IM_MUL_II; RE_CX; IM_CX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "re") (LABEL_TAC "im")) THEN
  MP_TAC(MATCH_MP MGSO_IRRATIONAL (CONJ
   (MATCH_MP MGSO_NONSQUARE (prove
     (`?k. k EXP 2 < 2 /\ 2 < (k + 1) EXP 2`,
      EXISTS_TAC `1` THEN CONV_TAC NUM_REDUCE_CONV)))
   (prove(`sqrt(&2) pow 2 = &2`, SIMP_TAC[SQRT_POW_2; REAL_POS])))) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`&2 * a:int`; `b - d:int`] th) THEN
    MP_TAC(SPECL [`&2 * c:int`; `b + d:int`] th)) THEN
  REWRITE_TAC[int_mul_th; int_sub_th; int_add_th; int_of_num_th] THEN
  ANTS_TAC THENL [USE_THEN "im" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ANTS_TAC THENL [USE_THEN "re" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let MGSO_EL2_INJ = prove
 (`!a b c d a' b' c' d'.
        mgs_el2 a b c d = mgs_el2 a' b' c' d' <=>
        a = a' /\ b = b' /\ c = c' /\ d = d'`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a - a':int`; `b - b':int`; `c - c':int`; `d - d':int`]
    MGSO_EL2_EQ_0) THEN
  REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[mgs_el2; int_sub_th; CX_SUB] THEN
  CONV_TAC COMPLEX_RING);;

let MGSO_EL2_CLAUSES = prove
 (`mgs_el2 (&0) (&0) (&0) (&0) = Cx(&0) /\
   mgs_el2 (&1) (&0) (&0) (&0) = Cx(&1) /\
   mgs_el2 (&0) (&0) (&1) (&0) = ii /\
   mgs_el2 (&1) (--(&1)) (&0) (&0) = Cx(&1) - mgs_z8 /\
   (!a b c d. --(mgs_el2 a b c d) = mgs_el2 (--a) (--b) (--c) (--d)) /\
   (!a b c d a' b' c' d'.
        mgs_el2 a b c d + mgs_el2 a' b' c' d' =
        mgs_el2 (a + a') (b + b') (c + c') (d + d'))`,
  REWRITE_TAC[mgs_el2; int_of_num_th; int_neg_th; int_add_th; CX_NEG;
              CX_ADD] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let MGSO_EL2_MUL = prove
 (`!a b c d a' b' c' d'.
        mgs_el2 a b c d * mgs_el2 a' b' c' d' =
        mgs_el2 (a * a' - b * d' - d * b' - c * c')
                (a * b' + b * a' - c * d' - d * c')
                (a * c' + c * a' + b * b' - d * d')
                (a * d' + d * a' + b * c' + c * b')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_el2; int_add_th; int_sub_th; int_mul_th; CX_ADD; CX_SUB;
              CX_MUL] THEN
  MP_TAC MGSO_Z8_SQUARE THEN MP_TAC COMPLEX_POW_II_2 THEN
  CONV_TAC COMPLEX_RING);;

(* Multiplication by the uniformizer 1 - zeta_8.                             *)
let MGSO_EL2_PI = prove
 (`!e f g h. (Cx(&1) - mgs_z8) * mgs_el2 e f g h =
             mgs_el2 (e + h) (f - e) (g - f) (h - g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_el2; int_add_th; int_sub_th; CX_ADD; CX_SUB] THEN
  MP_TAC MGSO_Z8_SQUARE THEN MP_TAC COMPLEX_POW_II_2 THEN
  CONV_TAC COMPLEX_RING);;

(* The product with the conjugate over Q(i), and the norm form.              *)
let MGSO_EL2_CONJ = prove
 (`!a b c d.
        mgs_el2 a b c d * mgs_el2 a (--b) c (--d) =
        mgs_el2 (a pow 2 - c pow 2 + &2 * b * d) (&0)
                (&2 * a * c - b pow 2 + d pow 2) (&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_el2; int_add_th; int_sub_th; int_mul_th; int_neg_th;
              int_pow_th; int_of_num_th; CX_ADD; CX_SUB; CX_MUL; CX_NEG;
              CX_POW] THEN
  MP_TAC MGSO_Z8_SQUARE THEN MP_TAC COMPLEX_POW_II_2 THEN
  CONV_TAC COMPLEX_RING);;

let mgs_n2 = new_definition
 `mgs_n2 (a:int) (b:int) (c:int) (d:int) =
        (a pow 2 - c pow 2 + &2 * b * d) pow 2 +
        (&2 * a * c - b pow 2 + d pow 2) pow 2`;;

let MGSO_N2_CLAUSES = prove
 (`(!a b c d. &0 <= mgs_n2 a b c d) /\
   (!e f g h. mgs_n2 (e + h) (f - e) (g - f) (h - g) =
              &2 * mgs_n2 e f g h)`,
  REWRITE_TAC[mgs_n2] THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MATCH_MP_TAC INT_LE_ADD THEN REWRITE_TAC[INT_LE_POW_2];
    CONV_TAC INT_RING]);;

let MGSO_N2_ZERO = prove
 (`!a b c d. mgs_n2 a b c d = &0
             ==> a = &0 /\ b = &0 /\ c = &0 /\ d = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_n2] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`] MGSO_EL2_CONJ) THEN
  SUBGOAL_THEN
   `a pow 2 - c pow 2 + &2 * b * d = &0 /\
    &2 * a * c - b pow 2 + d pow 2 = &0:int`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [SUBGOAL_THEN
     `(a pow 2 - c pow 2 + &2 * b * d) pow 2 = &0 /\
      (&2 * a * c - b pow 2 + d pow 2) pow 2 = &0:int`
    MP_TAC THENL
     [MATCH_MP_TAC(INT_ARITH
       `&0 <= x /\ &0 <= y /\ x + y = &0 ==> x = &0 /\ y = (&0:int)`) THEN
      ASM_REWRITE_TAC[INT_LE_POW_2];
      REWRITE_TAC[INT_POW_EQ_0; ARITH_EQ]];
    REWRITE_TAC[MGSO_EL2_CLAUSES; int_of_num_th; COMPLEX_ENTIRE;
                MGSO_EL2_EQ_0] THEN
    INT_ARITH_TAC]);;

(* Every nonzero element is a power of 1 - zeta_8 times an element with odd  *)
(* sum of coordinates: induction on the norm, which halves at each division. *)
let MGSO_EL2_DIV = prove
 (`!n a b c d.
        mgs_n2 a b c d = &n /\ ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0)
        ==> ?k a' b' c' d'.
                ~((a' + b' + c' + d') rem &2 = &0) /\
                mgs_el2 a b c d =
                (Cx(&1) - mgs_z8) pow k * mgs_el2 a' b' c' d'`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC `mgs_n2 a b c d = &n` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MGSO_N2_ZERO) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(a + b + c + d) rem &2 = &0` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`0`; `a:int`; `b:int`; `c:int`; `d:int`] THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INT_REM_EQ_0]) THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  SUBGOAL_THEN
   `(k - b - c - d) + k = a /\ (k - c - d) - (k - b - c - d) = b /\
    (k - d) - (k - c - d) = c /\ k - (k - d) = d:int`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `a + b + c + d:int = &2 * k` THEN INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`k - b - c - d:int`; `k - c - d:int`; `k - d:int`; `k:int`]
    MGSO_EL2_PI) THEN
  MP_TAC(SPECL [`k - b - c - d:int`; `k - c - d:int`; `k - d:int`; `k:int`]
    (CONJUNCT2 MGSO_N2_CLAUSES)) THEN
  MP_TAC(SPECL [`k - b - c - d:int`; `k - c - d:int`; `k - d:int`; `k:int`]
    (CONJUNCT1 MGSO_N2_CLAUSES)) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY ABBREV_TAC
   [`e:int = k - b - c - d`; `f:int = k - c - d`; `g:int = k - d`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_TAC `n':num`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "xx") THEN
  USE_THEN "ih" (MP_TAC o SPEC `n':num`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `n = 2 * n'` THEN UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:int`; `f:int`; `g:int`; `k:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(a:int = &0 /\ b:int = &0 /\ c:int = &0 /\ d:int = &0)` THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "d"] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `a':int`
   (X_CHOOSE_THEN `b':int` (X_CHOOSE_THEN `c':int` (X_CHOOSE_THEN `d':int`
     STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`SUC j`; `a':int`; `b':int`; `c':int`; `d':int`] THEN
  ASM_REWRITE_TAC[complex_pow] THEN
  REMOVE_THEN "xx" (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* The order and its map onto F_2: the sum of the coordinates modulo 2.      *)
let mgs_o2 = new_definition
 `mgs_o2 = {x | ?a b c d. x = mgs_el2 a b c d}`;;

let mgs_res2 = new_definition
 `mgs_res2 (x:complex) =
        @r. ?a b c d. x = mgs_el2 a b c d /\ r = (a + b + c + d) rem &2`;;

let MGSO_RES2 = prove
 (`!a b c d. mgs_res2(mgs_el2 a b c d) = (a + b + c + d) rem &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_res2; MGSO_EL2_INJ] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `r:int` THEN REWRITE_TAC[] THEN
  MESON_TAC[]);;

let MGSO_O2_SUBRING = prove
 (`mgs_o2 subring_of complex_ring`,
  REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES; SUBSET_UNIV; mgs_o2;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[MGSO_EL2_CLAUSES; MGSO_EL2_MUL] THEN
  SMT_TAC[MGSO_EL2_CLAUSES]);;

let MGSO_RES2_EPI = prove
 (`ring_epimorphism(subring_generated complex_ring mgs_o2,
                    integer_mod_ring 2) mgs_res2`,
  REWRITE_TAC[ring_epimorphism; RING_HOMOMORPHISM] THEN
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; MGSO_O2_SUBRING;
           CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[INTEGER_MOD_RING] THEN
  SUBGOAL_THEN
   `!x. x IN mgs_o2 ==> mgs_res2 x IN ring_carrier(integer_mod_ring 2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[mgs_o2; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[MGSO_RES2; INTEGER_MOD_RING_CARRIER_REM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS MGSO_EL2_CLAUSES)); MGSO_RES2] THEN
    CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[mgs_o2; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[MGSO_EL2_CLAUSES; MGSO_RES2; INT_ADD_REM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[mgs_o2; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[MGSO_EL2_MUL; MGSO_RES2; INT_MUL_REM; INT_REM_EQ;
                    int_congruent] THEN
    EXISTS_TAC
     `--(b * d' + d * b' + c * c' + c * d' + d * c' + d * d'):int` THEN
    INT_ARITH_TAC;
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[INTEGER_MOD_RING; ARITH; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN
    EXISTS_TAC `mgs_el2 m (&0) (&0) (&0)` THEN
    REWRITE_TAC[MGSO_RES2; INT_ADD_RID; mgs_o2; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    ASM_REWRITE_TAC[]]);;

(* A homomorphism of Z[sqrt -2] into the complex numbers.                    *)
let MGSO_IOTA_FORM = prove
 (`!(iota:int#int->complex).
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
        ==> iota(&0,&1) pow 2 = --Cx(&2) /\
            !a b. iota(a,b) =
                  Cx(real_of_int a) + Cx(real_of_int b) * iota(&0,&1)`,
  GEN_TAC THEN DISCH_THEN(fun th ->
    let l = CONJUNCTS(MATCH_MP LT_IOTA_PAIR_CLAUSES th) in
    LABEL_TAC "add" (el 0 l) THEN LABEL_TAC "mul" (el 1 l) THEN
    LABEL_TAC "int" (el 2 l)) THEN
  CONJ_TAC THENL
   [USE_THEN "mul"
     (MP_TAC o SPECL [`&0:int`; `&1:int`; `&0:int`; `&1:int`]) THEN
    CONV_TAC INT_REDUCE_CONV THEN
    USE_THEN "int" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG; COMPLEX_POW_2] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
    USE_THEN "add"
     (MP_TAC o SPECL [`a:int`; `&0:int`; `&0:int`; `b:int`]) THEN
    USE_THEN "mul"
     (MP_TAC o SPECL [`b:int`; `&0:int`; `&0:int`; `&1:int`]) THEN
    REWRITE_TAC[INT_ADD_LID; INT_ADD_RID; INT_MUL_LZERO; INT_MUL_RZERO;
                INT_MUL_RID] THEN
    USE_THEN "int" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* The two square roots of -2 in the order.                                  *)
let MGSO_SQRT_M2_O2 = prove
 (`!rho. rho pow 2 = --Cx(&2)
         ==> rho = mgs_el2 (&0) (&1) (&0) (&1) \/
             rho = mgs_el2 (&0) (--(&1)) (&0) (--(&1))`,
  GEN_TAC THEN
  REWRITE_TAC[mgs_el2; int_of_num_th; int_neg_th; CX_NEG] THEN
  MP_TAC MGSO_Z8_SQUARE THEN MP_TAC COMPLEX_POW_II_2 THEN
  CONV_TAC COMPLEX_RING);;

(* The ring at 2.                                                            *)
let MG_S_RING2 = prove
 (`!iota. ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
       ==> ?os pl. mgs_res_ring os (integer_mod_ring 2) pl /\ ii IN os /\
                   (!x. iota x IN os)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`mgs_o2`; `integer_mod_ring 2`; `mgs_res2`;
                 `Cx(&1) - mgs_z8`] MGSO_LOC_RES_RING) THEN
  REWRITE_TAC[MGSO_O2_SUBRING; MGSO_RES2_EPI; FIELD_INTEGER_MOD_RING;
              PRIME_2] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS MGSO_EL2_CLAUSES))] THEN
    REWRITE_TAC[MGSO_RES2; MGSO_EL2_EQ_0; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[mgs_o2; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[el 3 (CONJUNCTS MGSO_EL2_CLAUSES)] THEN
    X_GEN_TAC `x:complex` THEN
    REWRITE_TAC[mgs_o2; IN_ELIM_THM; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MGSO_EL2_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`]
      (CONJUNCT1 MGSO_N2_CLAUSES)) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    MP_TAC(SPECL [`n:num`; `a:int`; `b:int`; `c:int`; `d:int`]
      MGSO_EL2_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `a':int`
     (X_CHOOSE_THEN `b':int` (X_CHOOSE_THEN `c':int` (X_CHOOSE_THEN `d':int`
       STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `mgs_el2 a' b' c' d'`] THEN
    ASM_REWRITE_TAC[MGSO_RES2] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`mgs_loc mgs_o2 (integer_mod_ring 2) mgs_res2`;
    `mgs_locmap mgs_o2 (integer_mod_ring 2) mgs_res2`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[mgs_o2; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`&0:int`; `&0:int`; `&1:int`; `&0:int`] THEN
    REWRITE_TAC[MGSO_EL2_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSO_IOTA_FORM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SPECL [`a:int`; `b:int`]) THEN
  FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP MGSO_SQRT_M2_O2) THEN
  REWRITE_TAC[mgs_o2; IN_ELIM_THM] THENL
   [MAP_EVERY EXISTS_TAC [`a:int`; `b:int`; `&0:int`; `b:int`];
    MAP_EVERY EXISTS_TAC [`a:int`; `--b:int`; `&0:int`; `--b:int`]] THEN
  REWRITE_TAC[mgs_el2; int_of_num_th; int_neg_th; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The order Z[rho, omega], rho a square root of -2, in the basis            *)
(* 1, rho, omega, rho omega.                                                 *)
(* ------------------------------------------------------------------------- *)

let mgs_w3 = new_definition
 `mgs_w3 = Cx(--(&1) / &2) + ii * Cx(sqrt(&3) / &2)`;;

let mgs_el3 = new_definition
 `mgs_el3 (rho:complex) (a:int) (b:int) (c:int) (d:int) =
        Cx(real_of_int a) + Cx(real_of_int b) * rho +
        Cx(real_of_int c) * mgs_w3 + Cx(real_of_int d) * rho * mgs_w3`;;

let MGSO_W3_SQUARE = prove
 (`mgs_w3 pow 2 = --Cx(&1) - mgs_w3`,
  SUBGOAL_THEN `Cx(sqrt(&3)) pow 2 = Cx(&3)` MP_TAC THENL
   [REWRITE_TAC[GSYM CX_POW] THEN SIMP_TAC[SQRT_POW_2; REAL_POS];
    REWRITE_TAC[mgs_w3; CX_DIV; CX_NEG] THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD]);;

(* A square root of -2 is i t with t^2 = 2.                                  *)
let MGSO_RHO = prove
 (`!rho. rho pow 2 = --Cx(&2) ==> ?t. t pow 2 = &2 /\ rho = ii * Cx t`,
  GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `Im rho` THEN
  FIRST_ASSUM(MP_TAC o AP_TERM `Re`) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Im`) THEN
  REWRITE_TAC[RE_POW_2; IM_POW_2; RE_NEG; IM_NEG; RE_CX; IM_CX; REAL_NEG_0;
              REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  ASM_CASES_TAC `Im rho = &0` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_TAC THEN SUBGOAL_THEN `F` CONTR_TAC THEN
    MP_TAC(SPEC `Re rho` REAL_LE_POW_2) THEN POP_ASSUM MP_TAC THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC;
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[COMPLEX_EQ; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX] THEN
      ASM_REWRITE_TAC[REAL_NEG_0]]]);;

let MGSO_EL3_PARTS = prove
 (`!t a b c d.
        mgs_el3 (ii * Cx t) a b c d =
        Cx(real_of_int a - real_of_int c / &2 -
           real_of_int d * (t * sqrt(&3)) / &2) +
        ii * Cx(real_of_int b * t + real_of_int c * sqrt(&3) / &2 -
                real_of_int d * t / &2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_el3; mgs_w3; CX_ADD; CX_SUB; CX_MUL; CX_DIV; CX_NEG] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* The basis is independent over the integers.                               *)
let MGSO_EL3_EQ_0 = prove
 (`!rho a b c d.
        rho pow 2 = --Cx(&2)
        ==> (mgs_el3 rho a b c d = Cx(&0) <=>
             a = &0 /\ b = &0 /\ c = &0 /\ d = &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o MATCH_MP MGSO_RHO) THEN
  EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN
    ASM_REWRITE_TAC[mgs_el3; int_of_num_th; COMPLEX_MUL_LZERO;
                    COMPLEX_ADD_LID]] THEN
  REWRITE_TAC[MGSO_EL3_PARTS; COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_II;
              IM_MUL_II; RE_CX; IM_CX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "re") (LABEL_TAC "im")) THEN
  SUBGOAL_THEN `(t * sqrt(&3)) pow 2 = &6` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_MUL; SQRT_POW_2; REAL_POS] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MGSO_IRRATIONAL o CONJ
   (MATCH_MP MGSO_NONSQUARE (prove
     (`?k. k EXP 2 < 6 /\ 6 < (k + 1) EXP 2`,
      EXISTS_TAC `2` THEN CONV_TAC NUM_REDUCE_CONV)))) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`&2 * a - c:int`; `--d:int`] th) THEN
    MP_TAC(SPECL [`&4 * b - &2 * d:int`; `c:int`] th)) THEN
  REWRITE_TAC[int_mul_th; int_sub_th; int_neg_th; int_of_num_th] THEN
  ANTS_TAC THENL
   [USE_THEN "im" MP_TAC THEN UNDISCH_TAC `(t:real) pow 2 = &2` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  DISCH_TAC THEN
  ANTS_TAC THENL [USE_THEN "re" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

let MGSO_EL3_INJ = prove
 (`!rho a b c d a' b' c' d'.
        rho pow 2 = --Cx(&2)
        ==> (mgs_el3 rho a b c d = mgs_el3 rho a' b' c' d' <=>
             a = a' /\ b = b' /\ c = c' /\ d = d')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`a - a':int`; `b - b':int`; `c - c':int`; `d - d':int`] o
    MATCH_MP MGSO_EL3_EQ_0) THEN
  REWRITE_TAC[INT_SUB_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[mgs_el3; int_sub_th; CX_SUB] THEN
  CONV_TAC COMPLEX_RING);;

let MGSO_EL3_CLAUSES = prove
 (`(!rho. mgs_el3 rho (&0) (&0) (&0) (&0) = Cx(&0)) /\
   (!rho. mgs_el3 rho (&1) (&0) (&0) (&0) = Cx(&1)) /\
   (!rho. mgs_el3 rho (&0) (&0) (&1) (&0) = mgs_w3) /\
   (!rho. mgs_el3 rho (&1) (&0) (&0) (&1) = Cx(&1) + rho * mgs_w3) /\
   (!rho a b c d.
        --(mgs_el3 rho a b c d) = mgs_el3 rho (--a) (--b) (--c) (--d)) /\
   (!rho a b c d a' b' c' d'.
        mgs_el3 rho a b c d + mgs_el3 rho a' b' c' d' =
        mgs_el3 rho (a + a') (b + b') (c + c') (d + d'))`,
  REWRITE_TAC[mgs_el3; int_of_num_th; int_neg_th; int_add_th; CX_NEG;
              CX_ADD] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING);;

let MGSO_EL3_BASE = prove
 (`!rho a b. Cx(real_of_int a) + Cx(real_of_int b) * rho =
             mgs_el3 rho a b (&0) (&0)`,
  REWRITE_TAC[mgs_el3; int_of_num_th] THEN REPEAT GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let MGSO_EL3_MUL = prove
 (`!rho a b c d a' b' c' d'.
        rho pow 2 = --Cx(&2)
        ==> mgs_el3 rho a b c d * mgs_el3 rho a' b' c' d' =
            mgs_el3 rho
             (a * a' - &2 * b * b' - c * c' + &2 * d * d')
             (a * b' + b * a' - c * d' - d * c')
             (a * c' + c * a' - &2 * b * d' - &2 * d * b' - c * c' +
              &2 * d * d')
             (a * d' + d * a' + b * c' + c * b' - c * d' - d * c')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_el3; int_add_th; int_sub_th; int_mul_th; int_of_num_th;
              CX_ADD; CX_SUB; CX_MUL] THEN
  MP_TAC MGSO_W3_SQUARE THEN CONV_TAC COMPLEX_RING);;

(* Multiplication by the uniformizer 1 + rho omega.                          *)
let MGSO_EL3_TAU = prove
 (`!rho e f g h.
        rho pow 2 = --Cx(&2)
        ==> (Cx(&1) + rho * mgs_w3) * mgs_el3 rho e f g h =
            mgs_el3 rho (e + &2 * h) (f - g) (g + &2 * h - &2 * f)
                        (e - g + h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_el3; int_add_th; int_sub_th; int_mul_th; int_of_num_th;
              CX_ADD; CX_SUB; CX_MUL] THEN
  MP_TAC MGSO_W3_SQUARE THEN CONV_TAC COMPLEX_RING);;

(* The product with the conjugate over Q(rho), and the norm form.            *)
let MGSO_EL3_CONJ = prove
 (`!rho a b c d.
        rho pow 2 = --Cx(&2)
        ==> mgs_el3 rho a b c d * mgs_el3 rho (a - c) (b - d) (--c) (--d) =
            mgs_el3 rho
             (a pow 2 - &2 * b pow 2 - a * c + &2 * b * d + c pow 2 -
              &2 * d pow 2)
             (&2 * a * b - a * d - b * c + &2 * c * d) (&0) (&0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mgs_el3; int_add_th; int_sub_th; int_mul_th; int_neg_th;
              int_pow_th; int_of_num_th; CX_ADD; CX_SUB; CX_MUL; CX_NEG;
              CX_POW] THEN
  MP_TAC MGSO_W3_SQUARE THEN CONV_TAC COMPLEX_RING);;

let mgs_n3 = new_definition
 `mgs_n3 (a:int) (b:int) (c:int) (d:int) =
        (a pow 2 - &2 * b pow 2 - a * c + &2 * b * d + c pow 2 -
         &2 * d pow 2) pow 2 +
        &2 * (&2 * a * b - a * d - b * c + &2 * c * d) pow 2`;;

let MGSO_N3_CLAUSES = prove
 (`(!a b c d. &0 <= mgs_n3 a b c d) /\
   (!e f g h. mgs_n3 (e + &2 * h) (f - g) (g + &2 * h - &2 * f)
                     (e - g + h) =
              &3 * mgs_n3 e f g h)`,
  REWRITE_TAC[mgs_n3] THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [MATCH_MP_TAC INT_LE_ADD THEN REWRITE_TAC[INT_LE_POW_2] THEN
    MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_LE_POW_2; INT_POS];
    CONV_TAC INT_RING]);;

let MGSO_N3_ZERO = prove
 (`!rho a b c d.
        rho pow 2 = --Cx(&2) /\ mgs_n3 a b c d = &0
        ==> a = &0 /\ b = &0 /\ c = &0 /\ d = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_n3] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`a:int`; `b:int`; `c:int`; `d:int`] o
    MATCH_MP MGSO_EL3_CONJ) THEN
  SUBGOAL_THEN
   `a pow 2 - &2 * b pow 2 - a * c + &2 * b * d + c pow 2 - &2 * d pow 2 =
    &0 /\
    &2 * a * b - a * d - b * c + &2 * c * d = &0:int`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [SUBGOAL_THEN
     `(a pow 2 - &2 * b pow 2 - a * c + &2 * b * d + c pow 2 -
       &2 * d pow 2) pow 2 = &0 /\
      (&2 * a * b - a * d - b * c + &2 * c * d) pow 2 = &0:int`
    MP_TAC THENL
     [MATCH_MP_TAC(INT_ARITH
       `&0 <= x /\ &0 <= y /\ x + &2 * y = &0
        ==> x = &0 /\ y = (&0:int)`) THEN
      ASM_REWRITE_TAC[INT_LE_POW_2];
      REWRITE_TAC[INT_POW_EQ_0; ARITH_EQ]];
    ASM_SIMP_TAC[MGSO_EL3_CLAUSES; COMPLEX_ENTIRE; MGSO_EL3_EQ_0] THEN
    INT_ARITH_TAC]);;

(* Every nonzero element is a power of 1 + rho omega times an element        *)
(* outside the kernel: induction on the norm, divided by 3 at each step.     *)
let MGSO_EL3_DIV = prove
 (`!rho. rho pow 2 = --Cx(&2)
         ==> !n a b c d.
                mgs_n3 a b c d = &n /\
                ~(a = &0 /\ b = &0 /\ c = &0 /\ d = &0)
                ==> ?k a' b' c' d'.
                        ~((a' - b' + c' - d') rem &3 = &0) /\
                        mgs_el3 rho a b c d =
                        (Cx(&1) + rho * mgs_w3) pow k *
                        mgs_el3 rho a' b' c' d'`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [UNDISCH_TAC `mgs_n3 a b c d = &n` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`rho:complex`; `a:int`; `b:int`; `c:int`; `d:int`]
      MGSO_N3_ZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(a - b + c - d) rem &3 = &0` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`0`; `a:int`; `b:int`; `c:int`; `d:int`] THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INT_REM_EQ_0]) THEN
  REWRITE_TAC[int_divides] THEN DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  ABBREV_TAC `e:int = d - b - c + k` THEN
  ABBREV_TAC `f:int = b - c + &2 * k` THEN
  ABBREV_TAC `g:int = &2 * k - c` THEN
  ABBREV_TAC `h:int = b + k` THEN
  SUBGOAL_THEN
   `e + &2 * h = a /\ f - g = b /\ g + &2 * h - &2 * f = c /\
    e - g + h = d:int`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["e"; "f"; "g"; "h"] THEN
    UNDISCH_TAC `a - b + c - d:int = &3 * k` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`e:int`; `f:int`; `g:int`; `h:int`] o
    MATCH_MP MGSO_EL3_TAU) THEN
  MP_TAC(SPECL [`e:int`; `f:int`; `g:int`; `h:int`]
    (CONJUNCT2 MGSO_N3_CLAUSES)) THEN
  MP_TAC(SPECL [`e:int`; `f:int`; `g:int`; `h:int`]
    (CONJUNCT1 MGSO_N3_CLAUSES)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_TAC `n':num`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN DISCH_TAC THEN
  DISCH_THEN(LABEL_TAC "xx") THEN
  USE_THEN "ih" (MP_TAC o SPEC `n':num`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `n = 3 * n'` THEN UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:int`; `f:int`; `g:int`; `h:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `~(a:int = &0 /\ b:int = &0 /\ c:int = &0 /\ d:int = &0)` THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"; "c"; "d"] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `a':int`
   (X_CHOOSE_THEN `b':int` (X_CHOOSE_THEN `c':int` (X_CHOOSE_THEN `d':int`
     STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC
   [`SUC j`; `a':int`; `b':int`; `c':int`; `d':int`] THEN
  ASM_REWRITE_TAC[complex_pow] THEN
  REMOVE_THEN "xx" (SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* The order and its map onto F_3: a - b + c - d modulo 3.                   *)
let mgs_o3 = new_definition
 `mgs_o3 (rho:complex) = {x | ?a b c d. x = mgs_el3 rho a b c d}`;;

let mgs_res3 = new_definition
 `mgs_res3 (rho:complex) (x:complex) =
        @r. ?a b c d. x = mgs_el3 rho a b c d /\
                      r = (a - b + c - d) rem &3`;;

let MGSO_RES3 = prove
 (`!rho a b c d.
        rho pow 2 = --Cx(&2)
        ==> mgs_res3 rho (mgs_el3 rho a b c d) = (a - b + c - d) rem &3`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[mgs_res3; MGSO_EL3_INJ] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `r:int` THEN REWRITE_TAC[] THEN
  MESON_TAC[]);;

let MGSO_O3_SUBRING = prove
 (`!rho. rho pow 2 = --Cx(&2) ==> mgs_o3 rho subring_of complex_ring`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES; SUBSET_UNIV; mgs_o3;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MGSO_EL3_CLAUSES; MGSO_EL3_MUL] THEN
  MESON_TAC[MGSO_EL3_CLAUSES]);;

let MGSO_RES3_EPI = prove
 (`!rho. rho pow 2 = --Cx(&2)
         ==> ring_epimorphism(subring_generated complex_ring (mgs_o3 rho),
                              integer_mod_ring 3) (mgs_res3 rho)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_epimorphism; RING_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; MGSO_O3_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[INTEGER_MOD_RING] THEN
  SUBGOAL_THEN
   `!x. x IN mgs_o3 rho
        ==> mgs_res3 rho x IN ring_carrier(integer_mod_ring 3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[mgs_o3; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MGSO_RES3; INTEGER_MOD_RING_CARRIER_REM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[GSYM(SPEC `rho:complex`
      (el 1 (CONJUNCTS MGSO_EL3_CLAUSES)))] THEN
    ASM_SIMP_TAC[MGSO_RES3] THEN CONV_TAC INT_REDUCE_CONV;
    REWRITE_TAC[mgs_o3; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MGSO_EL3_CLAUSES; MGSO_RES3; INT_ADD_REM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[mgs_o3; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MGSO_EL3_MUL; MGSO_RES3; INT_MUL_REM; INT_REM_EQ;
                 int_congruent] THEN
    EXISTS_TAC
     `c * d' + d * c' + d * d' - b * b' - b * d' - d * b' - c * c':int` THEN
    INT_ARITH_TAC;
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[INTEGER_MOD_RING; ARITH; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `m:int` THEN STRIP_TAC THEN
    EXISTS_TAC `mgs_el3 rho m (&0) (&0) (&0)` THEN
    ASM_SIMP_TAC[MGSO_RES3; INT_ADD_RID; INT_SUB_RZERO; mgs_o3;
                 IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    ASM_REWRITE_TAC[]]);;

(* The ring at 3.                                                            *)
let MG_S_RING3 = prove
 (`!iota. ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota
       ==> ?os pl. mgs_res_ring os (integer_mod_ring 3) pl /\ (?z. z IN os /\
         ~(z = Cx(&1)) /\ z pow 3 = Cx(&1)) /\
                   (!x. iota x IN os /\
                        pl(iota x) =
                        ring_of_int (integer_mod_ring 3) (lt_red x))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSO_IOTA_FORM) THEN
  ABBREV_TAC `rho = (iota:int#int->complex)(&0,&1)` THEN
  MP_TAC(ISPECL [`mgs_o3 rho`; `integer_mod_ring 3`; `mgs_res3 rho`;
                 `Cx(&1) + rho * mgs_w3`] MGSO_LOC_RES_RING) THEN
  ASM_SIMP_TAC[MGSO_O3_SUBRING; MGSO_RES3_EPI; FIELD_INTEGER_MOD_RING;
               PRIME_3] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS MGSO_EL3_CLAUSES))] THEN
    ASM_SIMP_TAC[MGSO_RES3; MGSO_EL3_EQ_0; INTEGER_MOD_RING] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[mgs_o3; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[el 3 (CONJUNCTS MGSO_EL3_CLAUSES)] THEN
    X_GEN_TAC `x:complex` THEN
    REWRITE_TAC[mgs_o3; IN_ELIM_THM; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[MGSO_EL3_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`]
      (CONJUNCT1 MGSO_N3_CLAUSES)) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    FIRST_ASSUM(MP_TAC o
      SPECL [`n:num`; `a:int`; `b:int`; `c:int`; `d:int`] o
      MATCH_MP MGSO_EL3_DIV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `a':int`
     (X_CHOOSE_THEN `b':int` (X_CHOOSE_THEN `c':int` (X_CHOOSE_THEN `d':int`
       STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `mgs_el3 rho a' b' c' d'`] THEN
    ASM_SIMP_TAC[MGSO_RES3] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`mgs_loc (mgs_o3 rho) (integer_mod_ring 3) (mgs_res3 rho)`;
    `mgs_locmap (mgs_o3 rho) (integer_mod_ring 3) (mgs_res3 rho)`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `mgs_w3` THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[mgs_o3; IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`&0:int`; `&0:int`; `&1:int`; `&0:int`] THEN
      REWRITE_TAC[MGSO_EL3_CLAUSES];
      MP_TAC MGSO_W3_SQUARE THEN CONV_TAC COMPLEX_RING;
      MP_TAC MGSO_W3_SQUARE THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  ASM_REWRITE_TAC[MGSO_EL3_BASE] THEN
  SUBGOAL_THEN `mgs_el3 rho a b (&0) (&0) IN mgs_o3 rho` ASSUME_TAC THENL
   [REWRITE_TAC[mgs_o3; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MGSO_RES3; INTEGER_MOD_RING_OF_INT; lt_red; FST; SND;
               INT_REM_REM; INT_ADD_RID; INT_SUB_RZERO]);;

the_interface := mg_s_rings_saved_interface;;
type_invention_error := mg_s_rings_saved_tie;;
