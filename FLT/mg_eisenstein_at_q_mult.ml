(* ========================================================================= *)
(* THE EISENSTEIN PART OF THE TORSION OF J_0(p) AT THE DESCENT PRIME q: THE  *)
(* INERTIA GROUP ACTS THROUGH THE EXPONENT OF THE ROOTS OF UNITY ON THE      *)
(* DISPLACEMENTS THAT LIE IN THE EISENSTEIN PART OR IN ITS PARTNER.          *)
(*                                                                           *)
(* Setting: k an algebraic closure of the rationals, h the homomorphism of   *)
(* the rational field into k, J = jzero k h p, (v,m) a place of k over a     *)
(* prime q other than p, In and Dc its inertia and decomposition groups,     *)
(* K0 = jzero_inertia_displacements k h p (v,m), W and W+ the Eisenstein     *)
(* part and its partner at the level q^mm (FLT/mg_eisenstein_part.ml).       *)
(*  - MG_EISENSTEIN_MULT_TYPE: if every b in In raises the q^mm-th roots of  *)
(*    unity to the power nn b, then a x = x^(nn a) for a in In and x in K0   *)
(*    that lies in W or in W+. For q = 2: the points of the finite flat      *)
(*    model of J[2^mm] that correspond to K0 are congruent to the counit,    *)
(*    and the statement on Hopf algebras over Z_(2) applies along the chain  *)
(*    of W. For q odd: PAIRING_INERTIA_CHAIN_MULT_TYPE (FLT/                 *)
(*    mg_eisenstein_at_q_lib.ml) with the Weil pairing on J[q^mm], the       *)
(*    kernel statement at a place over an odd prime, and the chain of W.     *)
(* The full torsion model and the kernel statement are MG_ACL_FULL_MODEL of  *)
(* FLT/mg_acl_joins.ml and MG_PA_KERNEL_INERTIA of FLT/                      *)
(* mg_pa_kernel.ml; the chains are JZERO_EISENSTEIN_PART_CHAIN and           *)
(* JZERO_EISENSTEIN_DUAL_PART_CHAIN of FLT/mg_eisenstein_chain_main.ml       *)
(* and FLT/mg_eisenstein_chain_dual.ml; the general lemmas are in            *)
(* FLT/mg_eisenstein_at_q_lib.ml, the facts on J in FLT/                     *)
(* mg_eisenstein_at_q_base.ml (read after a pin of the numeral priorities).  *)
(* The text is read with num on top, then real, then int; the interface and  *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_eisenstein_at_q_mult_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pa_kernel.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_part.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_acl_joins.ml";;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_hopf_kernel_two_c.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_main.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_dual.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_at_q_base.ml";;
type_invention_error := true;;

let mg_eisenstein_at_q_mult_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The kernel statement at a place over an odd prime q other than p, for the *)
(* classes killed by q^n themselves (one factor): a class that reduces to 1  *)
(* and whose inertia displacements lie in a subgroup nb kept by the          *)
(* decomposition group lies in nb.                                           *)
(* ------------------------------------------------------------------------- *)

let MG_KERNEL_INERTIA_ONE = prove
 (`!(k:A ring) (h:real->A) p q v m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ prime q /\ ~(q = p) /\ ~(q = 2) /\
        valuation_lies_over k (v,m) q
        ==> ?red.
              jzero_reduction_modl k h p q (v,m) red /\
              !n nb x.
                nb subgroup_of
                subgroup_generated (jzero k h p)
                 {z | z IN group_carrier(jzero k h p) /\
                      group_pow (jzero k h p) z (q EXP n) =
                      group_id(jzero k h p)} /\
                (!sg y. sg IN group_carrier
                               (decomposition_group
                                 (subfield_generated k {},k) I m) /\
                        y IN nb
                        ==> mg_jzero_act k sg y IN nb) /\
                x IN group_carrier(jzero k h p) /\
                group_pow (jzero k h p) x (q EXP n) = group_id(jzero k h p) /\
                red x =
                group_id
                 (jzero_c (quotient_ring (subring_generated k v) m) p) /\
                (!sg. sg IN group_carrier
                             (inertia_group (subfield_generated k {},k) I
                                            (subring_generated k v) m)
                      ==> group_div (jzero k h p) (mg_jzero_act k sg x) x
                          IN nb)
                ==> x IN nb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_RATIONAL_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "dq" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    LABEL_TAC "iq" (CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `v:A->bool`;
                 `m:A->bool`] MG_PA_KERNEL_INERTIA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `nb:mg_jzero_class->bool`; `x:mg_jzero_class`] THEN
  INTRO_TAC "nbs nbd xj xt rx disp" THEN
  ABBREV_TAC
   `Gn = subgroup_generated (jzero (k:A ring) h p)
           {z | z IN group_carrier(jzero k h p) /\
                group_pow (jzero k h p) z (q EXP n) =
                group_id(jzero k h p)}` THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q EXP n`;
                 `Gn:mg_jzero_class group`]
    JZERO_TORSION_WEIL_PAIRING_FACTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[PRIME_IMP_NZ; EXP_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 2 cs; el 3 cs; el 4 cs; el 5 cs] THEN
    LABEL_TAC "homG" (el 6 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `v:A->bool`; `m:A->bool`]
    JZERO_INERTIA_DISPLACEMENTS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "i1" (el 2 cs) THEN LABEL_TAC "i2" (el 3 cs)) THEN
  REMOVE_THEN "ker" (MP_TAC o SPECL
   [`n:num`; `1`;
    `{f | f IN group_carrier
                (product_group {i:num | i < 1}
                               (\i:num. Gn:mg_jzero_class group)) /\
          f 0 IN (nb:mg_jzero_class->bool)}`;
    `RESTRICTION {i:num | i < 1} (\i:num. x:mg_jzero_class)`]) THEN
  ASM_REWRITE_TAC[GSYM mg_jzero_act] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION; ARITH_RULE `0 < 1`] THEN
    SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    REWRITE_TAC[PRODUCT_GROUP; RESTRICTION; IN_ELIM_THM;
                ARITH_RULE `0 < 1`] THEN
    USE_THEN "nbs" MP_TAC THEN REWRITE_TAC[subgroup_of] THEN MESON_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`sg:A->A`; `y:num->mg_jzero_class`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `mg_jzero_act (k:A ring) sg (y 0) IN (nb:mg_jzero_class->bool)`
    ASSUME_TAC THENL
     [USE_THEN "nbd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RESTRICTION_LT_1_IN_PRODUCT_GROUP THEN
      REWRITE_TAC[] THEN
      USE_THEN "nbs" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH_RULE `0 < 1`] THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RESTRICTION_LT_1_IN_PRODUCT_GROUP THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `mg_jzero_act (k:A ring) sg x IN group_carrier(jzero k h p) /\
    group_pow (jzero k h p) (mg_jzero_act k sg x) (q EXP n) =
    group_id(jzero k h p)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "homG" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL
     [USE_THEN "i1" MP_TAC THEN USE_THEN "i2" MP_TAC THEN
      REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:mg_jzero_class` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN CONJ_TAC THEN
    MATCH_MP_TAC RESTRICTION_LT_1_IN_PRODUCT_GROUP THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH_RULE `0 < 1`];
    REWRITE_TAC[group_div; PRODUCT_GROUP; RESTRICTION; IN_ELIM_THM;
                ARITH_RULE `0 < 1`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "disp" (MP_TAC o SPEC `sg:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[group_div]]);;

(* ------------------------------------------------------------------------- *)
(* A q-th root of unity is a q^m-th root of unity, m not 0.                  *)
(* ------------------------------------------------------------------------- *)

let RING_POW_PRIME_POWER_ONE = prove
 (`!r (z:A) q m.
        z IN ring_carrier r /\ ring_pow r z q = ring_1 r /\ ~(m = 0)
        ==> ring_pow r z (q EXP m) = ring_1 r`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[NOT_SUC; EXP] THEN SIMP_TAC[RING_POW_MUL; RING_POW_ONE]);;

(* ------------------------------------------------------------------------- *)
(* q odd: the inertia group acts through the exponent on the displacements   *)
(* that lie in a set u of classes killed by q^mm with a chain of subgroups   *)
(* whose steps have the order q and carry the trivial action or the action   *)
(* through the cyclotomic character modulo q.                                *)
(* ------------------------------------------------------------------------- *)

let MG_CHAIN_MULT_TYPE_ODD = prove
 (`!(k:A ring) (h:real->A) p q vq mq mm nn n0 wc u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ prime q /\ ~(q = p) /\ ~(q = 2) /\ ~(mm = 0) /\
        valuation_lies_over k (vq,mq) q /\
        (!b z. b IN group_carrier
                     (inertia_group (subfield_generated k {},k) I
                                    (subring_generated k vq) mq) /\
               z IN ring_carrier k /\ ring_pow k z (q EXP mm) = ring_1 k
               ==> b z = ring_pow k z (nn b)) /\
        jzero_cyclotomic_chain k h p q n0 wc u /\
        (!x. x IN u
             ==> group_pow (jzero k h p) x (q EXP mm) =
                 group_id (jzero k h p))
        ==> !a x. a IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                                       (subring_generated k vq) mq) /\
                  x IN jzero_inertia_displacements k h p (vq,mq) /\ x IN u
                  ==> mg_jzero_act k a x = group_pow (jzero k h p) x (nn a)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "acf ch gal hh pp pq qp q2 mm0 val nnh chain utor" THEN
  USE_THEN "val"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (jzero (k:A ring) h p)` (LABEL_TAC "abJ") THENL
   [ASM_SMT_TAC[MODULE_HECKE_MODULE_BAR; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `Gn = subgroup_generated (jzero (k:A ring) h p)
          {x | x IN group_carrier (jzero k h p) /\
               group_pow (jzero k h p) x (q EXP mm) =
               group_id (jzero k h p)}` THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q EXP mm`;
                 `Gn:mg_jzero_class group`]
    JZERO_TORSION_WEIL_PAIRING_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    let ce = GEN `x:mg_jzero_class` (REWRITE_RULE[IN_ELIM_THM]
      (AP_TERM `(IN) (x:mg_jzero_class)` (el 2 cs))) in
    LABEL_TAC "ab" (el 0 cs) THEN LABEL_TAC "fin" (el 1 cs) THEN
    LABEL_TAC "cin" (BETA_RULE(MATCH_MP (MESON[]
     `(!x:B. P x <=> Q x) ==> (!x. Q x ==> P x)`) ce)) THEN
    LABEL_TAC "cout" (BETA_RULE(MATCH_MP (MESON[]
     `(!x:B. P x <=> Q x) ==> (!x. P x ==> Q x)`) ce)) THEN
    LABEL_TAC "homG" (el 6 cs) THEN
    X_CHOOSE_THEN `e:mg_jzero_class->mg_jzero_class->A` (fun th2 ->
      MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
       (zip ["pe"; "valG"; "bl"; "br"; "ndl"; "ndr"; "eq"] (CONJUNCTS th2)))
     (el 7 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `vq:A->bool`;
                 `mq:A->bool`] JZERO_INERTIA_DISPLACEMENTS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "homJ" (el 0 cs) THEN LABEL_TAC "actJ" (el 1 cs) THEN
    LABEL_TAC "i1" (el 2 cs) THEN LABEL_TAC "i2" (el 3 cs) THEN
    LABEL_TAC "kg" (el 4 cs) THEN LABEL_TAC "kd" (el 5 cs)) THEN
  SUBGOAL_THEN
   `(!t:A->A. t IN group_carrier
                    (inertia_group (subfield_generated (k:A ring) {},k) I
                                   (subring_generated k vq) mq)
              ==> t IN group_carrier
                        (galois_group (subfield_generated k {},k) I)) /\
    (!g:A->A. g IN group_carrier
                    (decomposition_group
                      (subfield_generated (k:A ring) {},k) I mq)
              ==> g IN group_carrier
                        (galois_group (subfield_generated k {},k) I))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ig") (LABEL_TAC "dg")) THENL
   [USE_THEN "i1" MP_TAC THEN USE_THEN "i2" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vq:A->bool`;
                 `mq:A->bool`] MG_KERNEL_INERTIA_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN
   (CONJUNCTS_THEN2 (LABEL_TAC "redl") (LABEL_TAC "ker"))) THEN
  SUBGOAL_THEN
   `!y. y IN jzero_inertia_displacements (k:A ring) h p (vq,mq)
        ==> red y =
            group_id(jzero_c (quotient_ring (subring_generated k vq) mq) p)`
  (LABEL_TAC "kr0") THENL
   [REWRITE_TAC[jzero_inertia_displacements] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_DISPLACEMENTS_TRIVIAL THEN
    USE_THEN "redl"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [jzero_reduction_modl]) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "actJ" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_action]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[mg_jzero_act] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_RATIONAL_SETTING) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:A->A.
        t IN group_carrier
              (inertia_group (subfield_generated (k:A ring) {},k) I
                             (subring_generated k vq) mq)
        ==> &(num_of_int(cyclotomic_character k q t)) =
            cyclotomic_character k q t /\
            !z. z IN ring_carrier k /\ ring_pow k z q = ring_1 k
                ==> t z =
                    ring_pow k z (num_of_int(cyclotomic_character k q t))`
  (LABEL_TAC "cyc") THENL
   [X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`; `z0:A`; `t:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MATCH_MP_TAC GALOIS_GROUP_RING_AUTOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (k:A ring) {}`] THEN
      USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
      REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
    REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "chain" (MP_TAC o GEN_REWRITE_RULE I [jzero_cyclotomic_chain]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0") (CONJUNCTS_THEN2
   (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3")))) THEN
  SUBGOAL_THEN
   `!d j. j + d = n0
          ==> (wc:num->mg_jzero_class->bool) j SUBSET wc n0`
  (LABEL_TAC "wm") THENL
   [INDUCT_TAC THEN X_GEN_TAC `j:num` THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET_REFL];
      DISCH_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `(wc:num->mg_jzero_class->bool) (SUC j)` THEN
      CONJ_TAC THENL
       [USE_THEN "c3" (MP_TAC o SPEC `j:num`) THEN
        ANTS_TAC THENL [POP_ASSUM MP_TAC THEN ARITH_TAC; SIMP_TAC[]];
        FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= n0
        ==> (wc:num->mg_jzero_class->bool) j SUBSET group_carrier Gn`
  (LABEL_TAC "wsub") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `x:mg_jzero_class` THEN DISCH_TAC THEN
    USE_THEN "cin" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(x:mg_jzero_class) IN u` ASSUME_TAC THENL
     [USE_THEN "wm" (MP_TAC o SPECL [`n0 - j:num`; `j:num`]) THEN
      ANTS_TAC THENL [UNDISCH_TAC `j <= n0` THEN ARITH_TAC; ALL_TAC] THEN
      USE_THEN "c1" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "c2" (MP_TAC o SPEC `n0:num`) THEN
      REWRITE_TAC[LE_REFL] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
      USE_THEN "c1" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "utor" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x. t IN group_carrier
                (inertia_group (subfield_generated (k:A ring) {},k) I
                               (subring_generated k vq) mq) /\
          x IN group_carrier Gn
          ==> group_div Gn (mg_jzero_act k t x) x IN
              jzero_inertia_displacements k h p (vq,mq)`
  (LABEL_TAC "gen") THENL
   [MAP_EVERY X_GEN_TAC [`t:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
    USE_THEN "cout" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    EXPAND_TAC "Gn" THEN
    REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED; jzero_inertia_displacements] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "actJ" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_action]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`t:A->A`; `x:mg_jzero_class`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Gn:mg_jzero_class group`; `k:A ring`;
    `e:mg_jzero_class->mg_jzero_class->A`; `q EXP mm`;
    `mg_jzero_act (k:A ring)`;
    `group_carrier
      (inertia_group (subfield_generated (k:A ring) {},k) I
                     (subring_generated k vq) mq)`;
    `group_carrier
      (decomposition_group (subfield_generated (k:A ring) {},k) I mq)`;
    `nn:(A->A)->num`;
    `\t:A->A. num_of_int(cyclotomic_character (k:A ring) q t)`; `q:num`;
    `{x:mg_jzero_class |
      red x =
      group_id(jzero_c (quotient_ring (subring_generated (k:A ring) vq) mq)
                       p)}`;
    `jzero_inertia_displacements (k:A ring) h p (vq,mq) INTER
     group_carrier (Gn:mg_jzero_class group)`;
    `wc:num->mg_jzero_class->bool`; `n0:num`]
   PAIRING_INERTIA_CHAIN_MULT_TYPE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:A->A`; `x:mg_jzero_class`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:A->A`; `x:mg_jzero_class`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_INTER] THEN USE_THEN "cin" MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "c2" (MP_TAC o SPEC `n0:num`) THEN
        REWRITE_TAC[LE_REFL] THEN
        DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
        USE_THEN "c1" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "utor" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "Gn" THEN
      REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED]]] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ab" ACCEPT_TAC;
    ASM_REWRITE_TAC[EXP_EQ_0];
    USE_THEN "valG" ACCEPT_TAC;
    USE_THEN "bl" ACCEPT_TAC;
    USE_THEN "br" ACCEPT_TAC;
    USE_THEN "ndl" ACCEPT_TAC;
    USE_THEN "i1" ACCEPT_TAC;
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN USE_THEN "homG" MATCH_MP_TAC THEN
    USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    EXISTS_TAC
     `group_inv (decomposition_group (subfield_generated (k:A ring) {},k) I
                                     mq) (g:A->A)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:mg_jzero_class` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(g:A->A) IN group_carrier
                   (galois_group (subfield_generated (k:A ring) {},k) I) /\
      (x:mg_jzero_class) IN group_carrier (jzero k h p)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "cout" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
      ALL_TAC] THEN
    REWRITE_TAC[decomposition_group; CONJUNCT2 SUBGROUP_GENERATED] THEN
    SUBGOAL_THEN
     `group_inv (galois_group (subfield_generated (k:A ring) {},k) I)
                (g:A->A) IN
      group_carrier (galois_group (subfield_generated k {},k) I) /\
      group_mul (galois_group (subfield_generated k {},k) I) g
       (group_inv (galois_group (subfield_generated k {},k) I) g) =
      group_id (galois_group (subfield_generated k {},k) I)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_INV; MATCH_MP_TAC GROUP_MUL_RINV] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "actJ" (MP_TAC o GEN_REWRITE_RULE I [group_action]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (MP_TAC o SPEC `x:mg_jzero_class`)
     (MP_TAC o SPECL
       [`g:A->A`;
        `group_inv (galois_group (subfield_generated (k:A ring) {},k) I)
                   (g:A->A)`; `x:mg_jzero_class`]))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC
     [`g:A->A`; `x:mg_jzero_class`; `y:mg_jzero_class`] THEN
    STRIP_TAC THEN
    USE_THEN "eq" (MP_TAC o SPECL
     [`g:A->A`; `x:mg_jzero_class`; `y:mg_jzero_class`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "dg" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    MP_TAC(ISPECL [`I:A->A`; `g:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] GALOIS_GROUP_RING_AUTOMORPHISM) THEN
    ANTS_TAC THENL
     [USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    MAP_EVERY X_GEN_TAC
     [`t:A->A`; `x:mg_jzero_class`; `y:mg_jzero_class`] THEN
    STRIP_TAC THEN
    USE_THEN "eq" (MP_TAC o SPECL
     [`t:A->A`; `x:mg_jzero_class`; `y:mg_jzero_class`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "ig" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "nnh" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "valG" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:A->A`; `z:A`] THEN STRIP_TAC THEN
    USE_THEN "cyc" (MP_TAC o SPEC `t:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "nnh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_POW_PRIME_POWER_ONE THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "kr0" MATCH_MP_TAC THEN
    USE_THEN "gen" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`nb:mg_jzero_class->bool`; `x:mg_jzero_class`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "cout" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REMOVE_THEN "ker" (MP_TAC o SPECL
     [`mm:num`; `nb:mg_jzero_class->bool`; `x:mg_jzero_class`]) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sg:A->A`) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Gn" THEN REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED];
    EXPAND_TAC "Gn" THEN
    REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ; INTER_SUBSET] THEN
    MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN USE_THEN "kg" ACCEPT_TAC;
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    USE_THEN "kr0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_INTER] THEN
    MAP_EVERY X_GEN_TAC [`g:A->A`; `y:mg_jzero_class`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "kd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "homG" (MP_TAC o SPEC `g:A->A`) THEN
      ANTS_TAC THENL
       [USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `y:mg_jzero_class` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[]];
    EXPAND_TAC "Gn" THEN REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "c0" ACCEPT_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "c2" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "stb")) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "Gn" THEN REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "wsub" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`g:A->A`; `y:mg_jzero_class`] THEN STRIP_TAC THEN
      USE_THEN "stb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j <= n0 /\ SUC j <= n0` STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "c3" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ty"))) THEN
    USE_THEN "c2" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "c2" (MP_TAC o SPEC `SUC j`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ty" (DISJ_CASES_THEN (LABEL_TAC "cl")) THENL
     [DISJ1_TAC THEN
      MAP_EVERY X_GEN_TAC [`t:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
      EXPAND_TAC "Gn" THEN REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN
      MATCH_MP_TAC GROUP_QUOTIENT_COSET_FIXED_DIV THEN
      EXISTS_TAC `(wc:num->mg_jzero_class->bool) (SUC j)` THEN
      ASM_REWRITE_TAC[ETA_AX] THEN USE_THEN "cl" MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_QUOTIENT_COSET_IN_CARRIER THEN
        ASM_REWRITE_TAC[]];
      DISJ2_TAC THEN
      MAP_EVERY X_GEN_TAC [`t:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
      EXPAND_TAC "Gn" THEN
      REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED;
                  GROUP_POW_SUBGROUP_GENERATED] THEN
      MATCH_MP_TAC GROUP_QUOTIENT_COSET_ZPOW_DIV THEN
      EXISTS_TAC `(wc:num->mg_jzero_class->bool) (SUC j)` THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      USE_THEN "cyc" (MP_TAC o SPEC `t:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      USE_THEN "cl" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_QUOTIENT_COSET_IN_CARRIER THEN
        ASM_REWRITE_TAC[]]];
    MAP_EVERY X_GEN_TAC [`j:num`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `j <= n0 /\ SUC j <= n0` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `j < n0` THEN ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "Gn" THEN REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC GROUP_QUOTIENT_CARD_POW THEN
    EXISTS_TAC `(wc:num->mg_jzero_class->bool) (SUC j)` THEN
    USE_THEN "c3" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    USE_THEN "c2" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "c2" (MP_TAC o SPEC `SUC j`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (Gn:mg_jzero_class group)` THEN
    USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "wsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* q = 2: the same statement, from the finite flat model of the classes      *)
(* killed by 2^mm: the points that correspond to displacements are congruent *)
(* to the counit, and the chain of u is carried to the points.               *)
(* ------------------------------------------------------------------------- *)

let MG_CHAIN_MULT_TYPE_TWO = prove
 (`!(k:A ring) (h:real->A) p vq mq mm nn n0 wc u.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ ~(2 = p) /\
        valuation_lies_over k (vq,mq) 2 /\
        (!b z. b IN group_carrier
                     (inertia_group (subfield_generated k {},k) I
                                    (subring_generated k vq) mq) /\
               z IN ring_carrier k /\ ring_pow k z (2 EXP mm) = ring_1 k
               ==> b z = ring_pow k z (nn b)) /\
        jzero_cyclotomic_chain k h p 2 n0 wc u /\
        (!x. x IN u
             ==> group_pow (jzero k h p) x (2 EXP mm) =
                 group_id (jzero k h p))
        ==> !a x. a IN group_carrier
                        (inertia_group (subfield_generated k {},k) I
                                       (subring_generated k vq) mq) /\
                  x IN jzero_inertia_displacements k h p (vq,mq) /\ x IN u
                  ==> mg_jzero_act k a x = group_pow (jzero k h p) x (nn a)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "acf ch gal hh pp p2 val nnh chain utor" THEN
  USE_THEN "val"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension(subfield_generated (k:A ring) {},k) I`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group (jzero (k:A ring) h p)` (LABEL_TAC "abJ") THENL
   [ASM_SMT_TAC[MODULE_HECKE_MODULE_BAR; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `2`; `vq:A->bool`;
                 `mq:A->bool`] MG_ACL_FULL_MODEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_2; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "redl")
   (MP_TAC o SPEC `mm:num`))) THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["hopf"; "coc"; "fina"; "flat"; "iso"; "equiv"; "counit"]
          (CONJUNCTS th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `2`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[PRIME_2] THEN DISCH_THEN(LABEL_TAC "zg") THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated (k:A ring) (rat_localized_at k 2),
      (s:(num->A) ring)) hs`
  (LABEL_TAC "hsh") THENL [ASM_SMT_TAC[hopf_algebra]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated (k:A ring) (rat_localized_at k 2)`;
    `s:(num->A) ring`; `k:A ring`; `hs:A->num->A`; `\x:A. x`;
    `d:(num->A)->((num->A)#(num->A)->A)->bool`; `e:(num->A)->A`;
    `i:(num->A)->num->A`] HOPF_POINT_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let pc = GSYM(CONJUNCT1 th) in
    USE_THEN "zg" (fun zg ->
      USE_THEN "equiv" (fun eq -> LABEL_TAC "equivP"
        (REWRITE_RULE[pc; zg; GSYM mg_jzero_act] eq)) THEN
      USE_THEN "hsh" (fun hsh -> LABEL_TAC "actP"
        (REWRITE_RULE[pc; zg; hsh]
          (ISPECL [`subring_generated (k:A ring) (rat_localized_at k 2)`;
                   `s:(num->A) ring`; `k:A ring`; `hs:A->num->A`;
                   `\x:A. x`] HOPF_POINT_ACTION)))) THEN
    USE_THEN "counit" (fun cu -> LABEL_TAC "counitP"
      (REWRITE_RULE[pc] cu))) THEN
  ABBREV_TAC
   `Gn = subgroup_generated (jzero (k:A ring) h p)
          {z | z IN group_carrier (jzero k h p) /\
               group_pow (jzero k h p) z (2 EXP mm) =
               group_id (jzero k h p)}` THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `2 EXP mm`;
                 `Gn:mg_jzero_class group`]
    JZERO_TORSION_WEIL_PAIRING_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    let ce = GEN `x:mg_jzero_class` (REWRITE_RULE[IN_ELIM_THM]
      (AP_TERM `(IN) (x:mg_jzero_class)` (el 2 cs))) in
    LABEL_TAC "fin" (el 1 cs) THEN
    LABEL_TAC "cin" (BETA_RULE(MATCH_MP (MESON[]
     `(!x:B. P x <=> Q x) ==> (!x. Q x ==> P x)`) ce)) THEN
    LABEL_TAC "cout" (BETA_RULE(MATCH_MP (MESON[]
     `(!x:B. P x <=> Q x) ==> (!x. P x ==> Q x)`) ce))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `vq:A->bool`;
                 `mq:A->bool`] JZERO_INERTIA_DISPLACEMENTS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "homJ" (el 0 cs) THEN LABEL_TAC "actJ" (el 1 cs) THEN
    LABEL_TAC "i1" (el 2 cs) THEN LABEL_TAC "i2" (el 3 cs) THEN
    LABEL_TAC "kg" (el 4 cs) THEN LABEL_TAC "kd" (el 5 cs)) THEN
  SUBGOAL_THEN
   `(!t:A->A. t IN group_carrier
                    (inertia_group (subfield_generated (k:A ring) {},k) I
                                   (subring_generated k vq) mq)
              ==> t IN group_carrier
                        (galois_group (subfield_generated k {},k) I)) /\
    (!g:A->A. g IN group_carrier
                    (decomposition_group
                      (subfield_generated (k:A ring) {},k) I mq)
              ==> g IN group_carrier
                        (galois_group (subfield_generated k {},k) I))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ig") (LABEL_TAC "dg")) THENL
   [USE_THEN "i1" MP_TAC THEN USE_THEN "i2" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN jzero_inertia_displacements (k:A ring) h p (vq,mq)
        ==> red y =
            group_id(jzero_c (quotient_ring (subring_generated k vq) mq) p)`
  (LABEL_TAC "kr0") THENL
   [REWRITE_TAC[jzero_inertia_displacements] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_DISPLACEMENTS_TRIVIAL THEN
    USE_THEN "redl"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [jzero_reduction_modl]) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "actJ" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_action]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[mg_jzero_act] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_RATIONAL_SETTING) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))])];
    ALL_TAC] THEN
  USE_THEN "chain" (MP_TAC o GEN_REWRITE_RULE I [jzero_cyclotomic_chain]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0") (CONJUNCTS_THEN2
   (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "c3")))) THEN
  SUBGOAL_THEN
   `!d j. j + d = n0
          ==> (wc:num->mg_jzero_class->bool) j SUBSET wc n0`
  (LABEL_TAC "wm") THENL
   [INDUCT_TAC THEN X_GEN_TAC `j:num` THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[SUBSET_REFL];
      DISCH_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `(wc:num->mg_jzero_class->bool) (SUC j)` THEN
      CONJ_TAC THENL
       [USE_THEN "c3" (MP_TAC o SPEC `j:num`) THEN
        ANTS_TAC THENL [POP_ASSUM MP_TAC THEN ARITH_TAC; SIMP_TAC[]];
        FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= n0
        ==> (wc:num->mg_jzero_class->bool) j SUBSET group_carrier Gn`
  (LABEL_TAC "wsub") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `x:mg_jzero_class` THEN DISCH_TAC THEN
    USE_THEN "cin" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(x:mg_jzero_class) IN u` ASSUME_TAC THENL
     [USE_THEN "wm" (MP_TAC o SPECL [`n0 - j:num`; `j:num`]) THEN
      ANTS_TAC THENL [UNDISCH_TAC `j <= n0` THEN ARITH_TAC; ALL_TAC] THEN
      USE_THEN "c1" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "c2" (MP_TAC o SPEC `n0:num`) THEN
      REWRITE_TAC[LE_REFL] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
      USE_THEN "c1" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "utor" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = hopf_point_group
         (subring_generated (k:A ring) (rat_localized_at k 2),
          (s:(num->A) ring),k) (hs,(\x. x)) (d,e,i)` THEN
  USE_THEN "iso" (MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fhom")
   (CONJUNCTS_THEN2 (LABEL_TAC "fsur") (LABEL_TAC "finj"))) THEN
  SUBGOAL_THEN
   `(f:((num->A)->A)->mg_jzero_class) (group_id P) =
    group_id (jzero (k:A ring) h p)`
  (LABEL_TAC "fid") THENL
   [USE_THEN "fhom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "Gn" THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(num->A) ring`; `hs:A->num->A`;
    `d:(num->A)->((num->A)#(num->A)->A)->bool`; `e:(num->A)->A`;
    `i:(num->A)->num->A`; `vq:A->bool`; `mq:A->bool`; `mm:num`;
    `nn:(A->A)->num`; `n0:num`;
    `\j:num. {pt | pt IN group_carrier (P:((num->A)->A) group) /\
                   (f:((num->A)->A)->mg_jzero_class) pt IN wc j}`]
   HOPF_POINTS_REDUCTION_KERNEL_INERTIA_POW_TWO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `pt:(num->A)->A` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
      USE_THEN "c0" (fun th -> REWRITE_TAC[th; IN_SING]) THEN EQ_TAC THENL
       [STRIP_TAC THEN USE_THEN "finj" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[GROUP_ID];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[GROUP_ID]];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "c2" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "stb")) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `Gn:mg_jzero_class group` THEN
        ASM_REWRITE_TAC[ETA_AX] THEN EXPAND_TAC "Gn" THEN
        REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "wsub" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`t:A->A`; `pt:(num->A)->A`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `(t:A->A) IN group_carrier
                       (galois_group (subfield_generated (k:A ring) {},k) I)`
        ASSUME_TAC THENL
         [USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        CONJ_TAC THENL
         [USE_THEN "actP" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "equivP" (MP_TAC o SPECL [`t:A->A`; `pt:(num->A)->A`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          USE_THEN "stb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `j <= n0 /\ SUC j <= n0` STRIP_ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
      USE_THEN "c3" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inc")
       (ASSUME_TAC o CONJUNCT1)) THEN
      USE_THEN "c2" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      USE_THEN "c2" (MP_TAC o SPEC `SUC j`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `pt:(num->A)->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "inc" (MP_TAC o REWRITE_RULE[SUBSET]) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`p1:(num->A)->A`; `p2:(num->A)->A`] THEN
        REWRITE_TAC[TAUT
         `((a /\ b) /\ (c /\ d) /\ ~(a /\ e) /\ ~(c /\ g) ==> r) <=>
          (a /\ b /\ c /\ d /\ ~e /\ ~g ==> r)`] THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "fhom"
         (MP_TAC o SPECL [`p1:(num->A)->A`; `p2:(num->A)->A`] o
          MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        EXPAND_TAC "Gn" THEN REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN
        MATCH_MP_TAC GROUP_QUOTIENT_CARD_TWO_DIV THEN
        EXISTS_TAC `(wc:num->mg_jzero_class->bool) (SUC j)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `group_carrier (Gn:mg_jzero_class group)` THEN
        USE_THEN "fin" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "wsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `pt:(num->A)->A` THEN
      STRIP_TAC THEN USE_THEN "finj" MATCH_MP_TAC THEN
      SUBGOAL_THEN
       `group_pow P (pt:(num->A)->A) (2 EXP mm) IN group_carrier P`
      ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[GROUP_ID] THEN
      USE_THEN "fhom" (MP_TAC o SPECL [`pt:(num->A)->A`; `2 EXP mm`] o
        MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      EXPAND_TAC "Gn" THEN REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
      USE_THEN "utor" MATCH_MP_TAC THEN
      USE_THEN "c1" (fun th -> ASM_REWRITE_TAC[SYM th])];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "mt") THEN
  MAP_EVERY X_GEN_TAC [`a:A->A`; `x:mg_jzero_class`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:mg_jzero_class) IN group_carrier Gn` ASSUME_TAC THENL
   [USE_THEN "cin" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "c2" (MP_TAC o SPEC `n0:num`) THEN REWRITE_TAC[LE_REFL] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o CONJUNCT1) THEN
      USE_THEN "c1" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "utor" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?pt. pt IN group_carrier (P:((num->A)->A) group) /\
         (f:((num->A)->A)->mg_jzero_class) pt = x`
  (X_CHOOSE_THEN `pt:(num->A)->A` STRIP_ASSUME_TAC) THENL
   [POP_ASSUM MP_TAC THEN
    USE_THEN "fsur" (fun th -> REWRITE_TAC[SYM th; IN_IMAGE]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN `(f:((num->A)->A)->mg_jzero_class) pt = x`
   (SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `(a:A->A) IN group_carrier
                 (galois_group (subfield_generated (k:A ring) {},k) I)`
  ASSUME_TAC THENL
   [USE_THEN "ig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "equivP" (MP_TAC o SPECL [`a:A->A`; `pt:(num->A)->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "mt" (MP_TAC o SPECL [`a:A->A`; `pt:(num->A)->A`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN USE_THEN "counitP" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "kr0" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "fhom"
   (MP_TAC o SPECL [`pt:(num->A)->A`; `(nn:(A->A)->num) a`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "Gn" THEN REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The inertia group at a place over q acts through the exponent of the      *)
(* q^m-th roots of unity on the displacements that lie in the Eisenstein     *)
(* part of J[q^m] or in its partner (m = 0: the class is trivial).           *)
(* ------------------------------------------------------------------------- *)

let MG_EISENSTEIN_MULT_TYPE = prove
 (`!(k:A ring) (h:real->A) p q vq mq m nn a x.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vq,mq) q /\
    (!b z. b IN group_carrier
                 (inertia_group (subfield_generated k {},k) I
                                (subring_generated k vq) mq) /\
           z IN ring_carrier k /\ ring_pow k z (q EXP m) = ring_1 k
           ==> b z = ring_pow k z (nn b)) /\
    a IN group_carrier
          (inertia_group (subfield_generated k {},k) I
                         (subring_generated k vq) mq) /\
    x IN jzero_inertia_displacements k h p (vq,mq) /\
    (x IN jzero_eisenstein_part k h p {p,q} (q EXP m) \/
     x IN jzero_eisenstein_dual_part k h p {p,q} (q EXP m))
    ==> mg_jzero_act k a x = group_pow (jzero k h p) x (nn a)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "acf ch gal hh pp pq qp qd val nnh ain xk xw" THEN
  ASM_CASES_TAC `m = 0` THENL
   [SUBGOAL_THEN `x = group_id (jzero (k:A ring) h p)` SUBST1_TAC THENL
     [REMOVE_THEN "xw" MP_TAC THEN
      ASM_REWRITE_TAC[IN_JZERO_EISENSTEIN_PART;
                      IN_JZERO_EISENSTEIN_DUAL_PART; EXP] THEN
      DISCH_THEN(DISJ_CASES_THEN (fun th ->
        MP_TAC(CONJUNCT1(CONJUNCT2 th)) THEN MP_TAC(CONJUNCT1 th))) THEN
      SIMP_TAC[GROUP_POW_1];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_POW_ID] THEN
    USE_THEN "val"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `vq:A->bool`;
                   `mq:A->bool`] JZERO_INERTIA_DISPLACEMENTS_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> let cs = CONJUNCTS th in
      MP_TAC(el 3 cs) THEN MP_TAC(el 2 cs) THEN
      MP_TAC(SPEC `a:A->A` (el 0 cs))) THEN
    REWRITE_TAC[SUBSET; group_homomorphism] THEN
    USE_THEN "ain" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n0 wc u.
        jzero_cyclotomic_chain (k:A ring) h p q n0 wc u /\
        (x:mg_jzero_class) IN u /\
        (!y. y IN u
             ==> group_pow (jzero k h p) y (q EXP m) =
                 group_id (jzero k h p))`
  MP_TAC THENL
   [USE_THEN "xw" DISJ_CASES_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
        JZERO_EISENSTEIN_PART_CHAIN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
      EXISTS_TAC `jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m)` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_JZERO_EISENSTEIN_PART];
      MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
        JZERO_EISENSTEIN_DUAL_PART_CHAIN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
      EXISTS_TAC
       `jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m)` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_JZERO_EISENSTEIN_DUAL_PART]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num`
   (X_CHOOSE_THEN `wc:num->mg_jzero_class->bool`
     (X_CHOOSE_THEN `u:mg_jzero_class->bool` STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `q = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `vq:A->bool`;
                   `mq:A->bool`; `m:num`; `nn:(A->A)->num`; `n0:num`;
                   `wc:num->mg_jzero_class->bool`; `u:mg_jzero_class->bool`]
      MG_CHAIN_MULT_TYPE_TWO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vq:A->bool`;
                   `mq:A->bool`; `m:num`; `nn:(A->A)->num`; `n0:num`;
                   `wc:num->mg_jzero_class->bool`; `u:mg_jzero_class->bool`]
      MG_CHAIN_MULT_TYPE_ODD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

the_interface := mg_eisenstein_at_q_mult_saved_interface;;
type_invention_error := mg_eisenstein_at_q_mult_saved_tie;;
