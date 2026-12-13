(* ========================================================================= *)
(* The quadratic relation of a Frobenius element on the Tate module of       *)
(* J_1(M), from the reduction of the Hecke operator.                         *)
(*                                                                           *)
(* k an algebraic closure of the rationals, v a valuation ring of k with     *)
(* maximal ideal m over a prime l not dividing M p, sg a Frobenius element   *)
(* of (v,m). If the reduction of T_l on J_1(M) is F_* <l> + F^* (here an     *)
(* antecedent), then <l> sg^2 - T_l sg + l = 0 on the p-adic Tate module of  *)
(* J_1(M): on a class z killed by a power of p the left side is killed by    *)
(* that power and its reduction is 0, since the reduction of sg is F_*, F^*  *)
(* F_* = l and sg commutes with the diamond operator; so it is 0 by the      *)
(* injectivity of the reduction on the torsion prime to l.                   *)
(* ========================================================================= *)

let mg_red_frobquad_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_tate.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/jonehecke_diamondcomm.ml";;
type_invention_error := true;;

let mg_red_frobquad_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A cancellation in an abelian group, and the image of a quadratic          *)
(* expression under a homomorphism that turns one map into fb, a second      *)
(* into fb o (third) times vb, where vb o fb is the l-th power.              *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_MUL_INV_OF_MUL_CANCEL = prove
 (`!(G:A group) a b.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G
        ==> group_mul G (group_mul G a (group_inv G (group_mul G a b))) b =
            group_id G`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `p = group_mul G (a:A) b` THEN
  SUBGOAL_THEN `(p:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `group_inv G (p:A) IN group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`; `group_inv G (p:A)`; `b:A`]
    GROUP_MUL_ASSOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (p:A)) b = group_mul G b (group_inv G p)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `abelian_group (G:A group)` THEN
    REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `a:A`; `b:A`; `group_inv G (p:A)`]
    GROUP_MUL_ASSOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_RINV THEN
  FIRST_ASSUM ACCEPT_TAC);;

let GROUP_HOMOMORPHISM_QUADRATIC_EQ_ID = prove
 (`!(G:A group) (G':B group) red s hk dm fb vb l z.
        abelian_group G' /\ group_homomorphism (G,G') red /\
        (!w. w IN group_carrier G
             ==> s w IN group_carrier G /\ dm w IN group_carrier G /\
                 hk w IN group_carrier G) /\
        (!w. w IN group_carrier G ==> s (dm w) = dm (s w)) /\
        (!w. w IN group_carrier G ==> red (s w) = fb (red w)) /\
        (!w. w IN group_carrier G
             ==> red (hk w) = group_mul G' (fb (red (dm w))) (vb (red w))) /\
        (!y. y IN group_carrier G' ==> vb (fb y) = group_pow G' y l) /\
        z IN group_carrier G
        ==> red (group_mul G
                  (group_mul G (dm (s (s z))) (group_inv G (hk (s z))))
                  (group_pow G z l)) = group_id G'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "comm") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hs") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ht") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "he") ASSUME_TAC) THEN
  MAP_EVERY (fun t ->
     USE_THEN "cl" (MP_TAC o SPEC t) THEN
     ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC])
   [`z:A`; `(s:A->A) z`; `(dm:A->A) ((s:A->A) z)`; `(s:A->A) (s z)`] THEN
  USE_THEN "hom" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [group_homomorphism] th) in
    LABEL_TAC "hsub" (REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] (el 0 cs)) THEN
    LABEL_TAC "hinv" (el 2 cs) THEN LABEL_TAC "hmul" (el 3 cs)) THEN
  SUBGOAL_THEN `(red:A->B) z IN group_carrier G'` ASSUME_TAC THENL
   [USE_THEN "hsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:A->B) (dm (s ((s:A->A) z))) = fb (red (dm (s z)))`
  ASSUME_TAC THENL
   [USE_THEN "comm" (MP_TAC o SPEC `(s:A->A) z`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "hs" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fb:B->B) ((red:A->B) (dm ((s:A->A) z))) IN group_carrier G'`
  ASSUME_TAC THENL
   [POP_ASSUM(fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN
    USE_THEN "hsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(red:A->B) (hk ((s:A->A) z)) =
    group_mul G' (fb (red (dm (s z)))) (group_pow G' (red z) l)`
  ASSUME_TAC THENL
   [USE_THEN "ht" (MP_TAC o SPEC `(s:A->A) z`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    USE_THEN "hs" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "he" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "hmul" (MP_TAC o SPECL
   [`group_mul G (dm (s ((s:A->A) z))) (group_inv G (hk (s z))):A`;
    `group_pow G (z:A) l`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "hmul" (MP_TAC o SPECL
   [`(dm:A->A) (s ((s:A->A) z))`;
    `group_inv G ((hk:A->A) ((s:A->A) z))`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "hinv" (MP_TAC o SPEC `(hk:A->A) ((s:A->A) z)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `red:A->B`]
    GROUP_HOMOMORPHISM_POW) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`z:A`; `l:num`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABELIAN_GROUP_MUL_INV_OF_MUL_CANCEL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_POW THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* The elements killed by t are stable under products, inverses, powers and  *)
(* homomorphisms.                                                            *)

let GROUP_POW_EQ_ID_MUL = prove
 (`!(G:A group) x y t.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G /\
        group_pow G x t = group_id G /\ group_pow G y t = group_id G
        ==> group_mul G x y IN group_carrier G /\
            group_pow G (group_mul G x y) t = group_id G`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `t:num`]
      ABELIAN_GROUP_MUL_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL_LID THEN
    REWRITE_TAC[GROUP_ID]]);;

let GROUP_POW_EQ_ID_INV = prove
 (`!(G:A group) x t.
        x IN group_carrier G /\ group_pow G x t = group_id G
        ==> group_inv G x IN group_carrier G /\
            group_pow G (group_inv G x) t = group_id G`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:A group`; `x:A`; `t:num`] GROUP_INV_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[GROUP_INV_ID]]);;

let GROUP_POW_EQ_ID_POW = prove
 (`!(G:A group) x l t.
        x IN group_carrier G /\ group_pow G x t = group_id G
        ==> group_pow G x l IN group_carrier G /\
            group_pow G (group_pow G x l) t = group_id G`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`G:A group`; `x:A`; `l:num`; `t:num`] GROUP_POW_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `t:num`; `l:num`] GROUP_POW_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[GROUP_POW_ID]]);;

let GROUP_POW_EQ_ID_HOMOMORPHISM = prove
 (`!(G:A group) (G':B group) f x t.
        group_homomorphism (G,G') f /\
        x IN group_carrier G /\ group_pow G x t = group_id G
        ==> f x IN group_carrier G' /\ group_pow G' (f x) t = group_id G'`,
  REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,G') (f:A->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `t:num`] o
      MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_homomorphism (G,G') (f:A->B)` THEN
    SIMP_TAC[group_homomorphism]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke algebra of J_1(M) acts through its generators: the Hecke        *)
(* operator at a prime l and the diamond operator at d.                      *)
(* ------------------------------------------------------------------------- *)

let JONE_HECKE_OPERATOR_ONE_BAR_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M l.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\ prime l
        ==> group_homomorphism (jone k h M,jone k h M)
              (hecke_operator_one_bar k h M l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k:B ring) (h:real->B)`
        THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_operator_one_bar] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    HECKE_OPERATOR_ONE_ALONG_EQ_PIC0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_0];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC HECKE_PIC0_ONE_BAR_HOMOMORPHISM THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    HECKE_DIAMOND_INPUTS_ALL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[hecke_diamond_inputs_all] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let JONE_HECKE_MODULE_ONE_BAR_GENERATOR = prove
 (`!(k:B ring) (h:real->B) M i x.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
        i IN {INL l | prime l} UNION IMAGE INR (:num) /\ x IN group_carrier
            (jone k h M)
        ==> hecke_module_one_bar k h M (poly_var integer_ring i) x =
            hecke_diamond_gen_bar k h M i x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k:B ring) (h:real->B)`
        THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    HECKE_DIAMOND_COMMUTE_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `abelian_group (jone (k:B ring) h M)` ASSUME_TAC THENL
   [REWRITE_TAC[jone] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    UNDISCH_TAC
     `field_extension (k:B ring,x1_function_field_bar k h M)
        (laurent_const k)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jone (k:B ring) h M,\a c. group_zpow (jone k h M) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN {INL l | prime l} UNION IMAGE INR (:num)
        ==> group_homomorphism (jone (k:B ring) h M,jone k h M)
              (hecke_diamond_gen_bar k h M j)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(X_CHOOSE_THEN `q:num`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      REWRITE_TAC[HECKE_DIAMOND_GEN_BAR_INL] THEN
      MATCH_MP_TAC JONE_HECKE_OPERATOR_ONE_BAR_GROUP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
      REWRITE_TAC[HECKE_DIAMOND_GEN_BAR_INR] THEN
      MATCH_MP_TAC DIAMOND_ONE_BAR_GROUP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_module_one_bar; hecke_eval_one_bar;
              hecke_eval_one_bar_aux] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `jone (k:B ring) (h:real->B) M`;
    `\a c. group_zpow (jone (k:B ring) (h:real->B) M) c a`;
    `{INL l | prime l} UNION IMAGE INR (:num)`; `hecke_diamond_gen_bar (k:B
        ring) (h:real->B) M`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num+num` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_SIMP_TAC[FST];
      REWRITE_TAC[GSYM hecke_diamond_commute_bar] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `i:num+num` o CONJUNCT1 o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let JONE_HECKE_MODULE_ONE_BAR_HECKE_GEN_ONE = prove
 (`!(k:B ring) (h:real->B) M l x.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
        prime l /\ x IN group_carrier (jone k h M)
        ==> hecke_module_one_bar k h M (hecke_gen_one l) x =
            hecke_operator_one_bar k h M l x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_gen_one; GSYM HECKE_DIAMOND_GEN_BAR_INL] THEN
  MATCH_MP_TAC JONE_HECKE_MODULE_ONE_BAR_GENERATOR THEN
  ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
  EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]);;

let JONE_HECKE_MODULE_ONE_BAR_DIAMOND_GEN = prove
 (`!(k:B ring) (h:real->B) M d x.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
        x IN group_carrier (jone k h M)
        ==> hecke_module_one_bar k h M (diamond_gen d) x =
            diamond_one_bar k h M d x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[diamond_gen; GSYM HECKE_DIAMOND_GEN_BAR_INR] THEN
  MATCH_MP_TAC JONE_HECKE_MODULE_ONE_BAR_GENERATOR THEN
  ASM_REWRITE_TAC[IN_UNION; IN_IMAGE; IN_UNIV] THEN DISJ2_TAC THEN
  EXISTS_TAC `d:num` THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Galois action on J_1(M) commutes with the diamond operators.          *)
(* ------------------------------------------------------------------------- *)

let JONE_GALOIS_SMUL_DIAMOND_ONE_BAR = prove
 (`!(k:B ring) (h:real->B) M d sg w.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
        sg IN group_carrier (galois_group (rational_field,k) h) /\
        w IN group_carrier (jone k h M) /\
        IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) w IN
            group_carrier (jone k h M)
        ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg)))
            (diamond_one_bar k h M d w) =
            diamond_one_bar k h M d (IMAGE (frag_extend (frag_of o IMAGE
                (laurent_coeffmap (k,k) sg))) w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k:B ring) (h:real->B)`
        THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`; `diamond_gen d`;
       `w:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
   JONE_GALOIS_SMUL_HECKE_ALG_ONE_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[diamond_gen; hecke_alg_one; POLY_VAR; IN_UNION;
                    IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`;
      `w:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
    JONE_HECKE_MODULE_ONE_BAR_DIAMOND_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`;
                 `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
                     ring,k) sg)))
                     (w:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->
                     bool)`]
    JONE_HECKE_MODULE_ONE_BAR_DIAMOND_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element is in the Galois group, and the Galois group acts on  *)
(* J_1(M) by group homomorphisms.                                            *)
(* ------------------------------------------------------------------------- *)

let IS_FROBENIUS_AT_IMP_IN_GALOIS_GROUP = prove
 (`!(k0:A ring) (k:B ring) h v m q sg.
        is_frobenius_at (k0,k) h (v,m) q sg
        ==> sg IN group_carrier (galois_group (k0,k) h)`,
  REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

let JONE_GALOIS_SMUL_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M sg.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        sg IN group_carrier (galois_group (rational_field,k) h)
        ==> group_homomorphism (jone k h M,jone k h M) (IMAGE (frag_extend
            (frag_of o IMAGE (laurent_coeffmap (k,k) sg))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k:B ring) (h:real->B)`
        THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism k (sg:B->B)` THEN
    MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[jone] THEN
  MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN EXISTS_TAC `sg:B->B` THEN
  ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION;
               LAURENT_COEFFMAP_CONST] THEN
  REWRITE_TAC[x1_function_field_bar; x1_function_field;
              x1_function_field_c] THEN
  MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The quadratic relation on the classes killed by a number prime to l,      *)
(* from the reduction of the Hecke operator at l.                            *)
(* ------------------------------------------------------------------------- *)

let mg_red_frobquad_step lemma args =
  MP_TAC(ISPECL args lemma) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

let FROBENIUS_QUADRATIC_JONE_TORSION_OF_HECKE_REDUCTION = prove
 (`!(k:B ring) (h:real->B) M l v m sg t z.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ prime l /\ ~(l divides M) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (rational_field,k) h (v,m) l sg /\
        (!w. w IN group_carrier (jone k h M)
             ==> reduction_qexp_mod_l (k:B ring) h (v,m)
                 (congruence_subgroup_1 M)
                 (hecke_operator_one_bar k h M l w) =
                 group_mul (curve_pic0 (quotient_ring (subring_generated (k:B
                     ring) v) m,x1_function_field_c (quotient_ring
                     (subring_generated (k:B ring) v) m) M) (laurent_const
                     (quotient_ring (subring_generated (k:B ring) v) m)))
                  (qexp_frobenius_pushforward_mod_l (quotient_ring
                      (subring_generated (k:B ring) v) m)
                          (congruence_subgroup_1 M) l
                      (reduction_qexp_mod_l (k:B ring) h (v,m)
                       (congruence_subgroup_1 M)
                      (diamond_one_bar k h M l w)))
                  (qexp_frobenius_pullback_mod_l (quotient_ring
                      (subring_generated (k:B ring) v) m)
                          (congruence_subgroup_1 M) l
                      (reduction_qexp_mod_l (k:B ring) h (v,m)
                       (congruence_subgroup_1 M) w)))
                      /\
        ~(l divides t) /\
        z IN group_carrier (jone k h M) /\
        group_pow (jone k h M) z t = group_id (jone k h M)
        ==> group_mul (jone k h M)
             (group_mul (jone k h M)
               (diamond_one_bar k h M l (IMAGE (frag_extend (frag_of o IMAGE
                   (laurent_coeffmap (k,k) sg))) (IMAGE (frag_extend (frag_of o
                   IMAGE (laurent_coeffmap (k,k) sg))) z)))
               (group_inv (jone k h M)
                 (hecke_operator_one_bar k h M l (IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) sg))) z))))
             (group_pow (jone k h M) z l) = group_id (jone k h M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x1_function_field_c] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "hk" o check (is_forall o concl)) THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k:B ring) (h:real->B)`
        THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `{n | &n IN {(&1):int}} = {1}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `{1}`] GAMMAH_FINITE_INDEX_T) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `curve_pic0 (k:B ring,laurent_base_change (rational_field,k) h
      (qexp_function_field_c rational_field (congruence_subgroup_1 M)))
          (laurent_const k) =
      jone k h M`
  ASSUME_TAC THENL
   [REWRITE_TAC[jone; x1_function_field_bar; x1_function_field;
                x1_function_field_c];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `{(&1):int}`; `l:num`; `v:B->bool`;
    `m:B->bool`]
   EXISTS_TRANSCENDENTAL_AND_REDUCTION_INPUTS_QEXP_MOD_L_GAMMAH) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; xh_function_field_c;
                  GAMMAH_TRIVIAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`; `l:num`]
    VALUATION_LIES_OVER_RESIDUE_CHAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_QUOTIENT_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`rational_field`; `k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
    `l:num`; `sg:B->B`] IS_FROBENIUS_AT_IMP_IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`]
    JONE_GALOIS_SMUL_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "act") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    DIAMOND_ONE_BAR_GROUP_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "dia")] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`]
    JONE_HECKE_OPERATOR_ONE_BAR_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hec") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `congruence_subgroup_1 M`] REDUCTION_QEXP_MOD_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "red" o CONJUNCT1 o CONJUNCT2) THEN
  USE_THEN "act" (LABEL_TAC "actc" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  USE_THEN "dia" (LABEL_TAC "diac" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  USE_THEN "hec" (LABEL_TAC "hecc" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `curve_pic0 (quotient_ring (subring_generated (k:B
       ring) v) m,qexp_function_field_c (quotient_ring (subring_generated (k:B
       ring) v) m) (congruence_subgroup_1 M))
           (laurent_const (quotient_ring (subring_generated
       (k:B ring) v) m))`; `reduction_qexp_mod_l (k:B ring) h (v,m)
           (congruence_subgroup_1
       M)`; `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
       sg)))`;
    `hecke_operator_one_bar (k:B ring) h M l`;
    `diamond_one_bar (k:B ring) h M l`; `qexp_frobenius_pushforward_mod_l
        (quotient_ring (subring_generated (k:B ring) v) m)
            (congruence_subgroup_1 M) l`;
        `qexp_frobenius_pullback_mod_l (quotient_ring (subring_generated (k:B
        ring) v) m) (congruence_subgroup_1 M) l`; `l:num`;
    `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
   GROUP_HOMOMORPHISM_QUADRATIC_EQ_ID) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[LAURENT_FIELD; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
      USE_THEN "red" ACCEPT_TAC;
      X_GEN_TAC `w:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`
          THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [USE_THEN "actc" MATCH_MP_TAC; USE_THEN "diac" MATCH_MP_TAC;
        USE_THEN "hecc" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `w:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`
          THEN DISCH_TAC THEN
      MATCH_MP_TAC JONE_GALOIS_SMUL_DIAMOND_ONE_BAR THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "actc" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `w:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`
          THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
        `congruence_subgroup_1 M`;
        `l:num`; `sg:B->B`;
            `w:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
       REDUCTION_QEXP_MOD_L_SMUL_OF_IS_FROBENIUS_AT) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "hk" ACCEPT_TAC;
      X_GEN_TAC `y:((((((1->num)->(B->bool))#((1->num)->(B->bool))->bool)->
          bool)frag)->bool)` THEN
      DISCH_TAC THEN
      MATCH_MP_TAC
        QEXP_FROBENIUS_PULLBACK_PUSHFORWARD_MOD_L_OF_TRANSCENDENTAL THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN `abelian_group (jone (k:B ring) h M)` ASSUME_TAC THENL
   [REWRITE_TAC[jone] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
    ALL_TAC] THEN
  mg_red_frobquad_step GROUP_POW_EQ_ID_HOMOMORPHISM
   [`jone (k:B ring) h M`; `jone (k:B ring) h M`; `IMAGE (frag_extend (frag_of
       o IMAGE (laurent_coeffmap (k:B ring,k) sg)))`;
       `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`; `t:num`]
       THEN
  mg_red_frobquad_step GROUP_POW_EQ_ID_HOMOMORPHISM
   [`jone (k:B ring) h M`; `jone (k:B ring) h M`; `IMAGE (frag_extend (frag_of
       o IMAGE (laurent_coeffmap (k:B ring,k) sg)))`; `IMAGE (frag_extend
       (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
       (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool)`; `t:num`]
       THEN
  mg_red_frobquad_step GROUP_POW_EQ_ID_HOMOMORPHISM
   [`jone (k:B ring) h M`; `jone (k:B ring) h M`; `diamond_one_bar (k:B ring) h
       M l`; `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
       ring,k) sg))) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
       (k:B ring,k) sg)))
       (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool))`;
    `t:num`] THEN
  mg_red_frobquad_step GROUP_POW_EQ_ID_HOMOMORPHISM
   [`jone (k:B ring) h M`; `jone (k:B ring) h M`; `hecke_operator_one_bar (k:B
       ring) h M l`; `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
       (k:B ring,k) sg)))
       (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool)`;
    `t:num`] THEN
  mg_red_frobquad_step GROUP_POW_EQ_ID_INV [`jone (k:B ring) h M`;
      `hecke_operator_one_bar (k:B ring) h M l (IMAGE (frag_extend (frag_of o
      IMAGE (laurent_coeffmap (k:B ring,k) sg)))
      (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool))`; `t:num`]
      THEN
  mg_red_frobquad_step GROUP_POW_EQ_ID_MUL
   [`jone (k:B ring) h M`; `diamond_one_bar (k:B ring) h M l (IMAGE
       (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
       (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
       sg))) (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool)))`;
       `group_inv (jone (k:B ring) h M) (hecke_operator_one_bar (k:B ring) h M
       l (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
       sg))) (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool)))`;
       `t:num`] THEN
  mg_red_frobquad_step GROUP_POW_EQ_ID_POW
   [`jone (k:B ring) h M`;
       `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`; `l:num`;
       `t:num`] THEN
  mg_red_frobquad_step GROUP_POW_EQ_ID_MUL
   [`jone (k:B ring) h M`; `group_mul (jone (k:B ring) h M) (diamond_one_bar
       (k:B ring) h M l (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap
       (k:B ring,k) sg))) (IMAGE (frag_extend (frag_of o IMAGE
       (laurent_coeffmap (k:B ring,k) sg)))
       (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool))))
       (group_inv (jone (k:B ring) h M) (hecke_operator_one_bar (k:B ring) h M
       l (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
       sg))) (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool))))`;
    `group_pow (jone (k:B ring) h M)
        (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) l`;
        `t:num`] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `{(&1):int}`; `l:num`; `v:B->bool`;
    `m:B->bool`; `t:num`; `group_mul (jone (k:B ring) h M) (group_mul (jone
        (k:B ring) h M) (diamond_one_bar (k:B ring) h M l (IMAGE (frag_extend
        (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg))) (IMAGE
        (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k) sg)))
        (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool))))
        (group_inv (jone (k:B ring) h M) (hecke_operator_one_bar (k:B ring) h M
        l (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B ring,k)
        sg))) (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool)))))
        (group_pow (jone (k:B ring) h M)
        (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) l)`]
   EQ_ZERO_OF_REDUCTION_QEXP_MOD_L_GAMMAH_EQ_ZERO_OF_NSMUL_EQ_ZERO) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The statement on the Tate module, from the reduction of the Hecke         *)
(* operators at the primes not dividing the level.                           *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_QUADRATIC_TATE_MODULE_JONE_OF_HECKE_REDUCTION =
  prove
 (`!(k:B ring) (h:real->B).
        (!M l v m z.
            algebraically_closed_field k /\
            algebraic_extension (rational_field,k) h /\
            ~(M = 0) /\ prime l /\ ~(l divides M) /\
            valuation_lies_over k (v,m) l /\
            hecke_diamond_inputs_all k h M /\
            reduction_inputs_qexp_mod_l k h (v,m) (congruence_subgroup_1 M) /\
            z IN group_carrier (jone k h M)
            ==> reduction_qexp_mod_l (k:B ring) h (v,m)
                (congruence_subgroup_1 M)
                (hecke_operator_one_bar k h M l z) =
                group_mul (curve_pic0 (quotient_ring (subring_generated (k:B
                    ring) v) m,x1_function_field_c (quotient_ring
                    (subring_generated (k:B ring) v) m) M) (laurent_const
                    (quotient_ring (subring_generated (k:B ring) v) m)))
                 (qexp_frobenius_pushforward_mod_l (quotient_ring
                     (subring_generated (k:B ring) v) m)
                         (congruence_subgroup_1 M) l
                     (reduction_qexp_mod_l (k:B ring) h (v,m)
                      (congruence_subgroup_1 M)
                     (diamond_one_bar k h M l z)))
                 (qexp_frobenius_pullback_mod_l (quotient_ring
                     (subring_generated (k:B ring) v) m)
                         (congruence_subgroup_1 M) l
                     (reduction_qexp_mod_l (k:B ring) h (v,m)
                      (congruence_subgroup_1 M) z)))
        ==> jone_frobenius_quadratic_hyp k h`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "m246") THEN
  REWRITE_TAC[jone_frobenius_quadratic_hyp] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[tate_hecke_rep_one; TATE_MODULE_MUL_ID; TATE_MODULE_INV;
              TATE_MODULE_POW] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  SUBGOAL_THEN `~(l divides M) /\ ~(l divides p)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l divides M * p)` THEN
    MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    UNDISCH_TAC `algebraic_extension (rational_field,k:B ring) (h:real->B)`
        THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL
   [`rational_field`; `k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
    `l:num`; `sg:B->B`] IS_FROBENIUS_AT_IMP_IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`]
    JONE_GALOIS_SMUL_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "actc" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN `abelian_group (jone (k:B ring) h M)` ASSUME_TAC THENL
   [REWRITE_TAC[jone] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`;
      `x:num->(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
      IN_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  MP_TAC(SPECL [`n:num`; `l:num`; `p:num`] PRIME_DIVEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
      ring,k) sg)))
      ((x:num->(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) n) IN
      group_carrier (jone (k:B ring) h M)` ASSUME_TAC THENL
   [USE_THEN "actc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
      ring,k) sg))) (IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
      ring,k) sg)))
      ((x:num->(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) n)) IN
      group_carrier (jone (k:B ring) h M)`
  ASSUME_TAC THENL
   [USE_THEN "actc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`;
                 `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
                     ring,k) sg))) (IMAGE (frag_extend (frag_of o IMAGE
                     (laurent_coeffmap (k:B ring,k) sg)))
                     ((x:num->(((((1->num)->B)#((1->num)->B)->bool)->
                     bool)frag)->bool) n))`]
    JONE_HECKE_MODULE_ONE_BAR_DIAMOND_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `l:num`;
                 `IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
                     ring,k) sg)))
                     ((x:num->(((((1->num)->B)#((1->num)->B)->bool)->
                     bool)frag)->bool) n)`]
    JONE_HECKE_MODULE_ONE_BAR_HECKE_GEN_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `l:num`; `v:B->bool`; `m:B->bool`;
    `sg:B->B`; `p EXP n`;
        `(x:num->(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) n`]
   FROBENIUS_QUADRATIC_JONE_TORSION_OF_HECKE_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `w:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool` THEN
      DISCH_TAC THEN
  USE_THEN "m246" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_INPUTS_ALL THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `{i | &i IN {(&1):int}} = {1}` ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `M:num`; `{(&1):int}`; `l:num`; `v:B->bool`;
      `m:B->bool`]
     EXISTS_TRANSCENDENTAL_AND_REDUCTION_INPUTS_QEXP_MOD_L_GAMMAH) THEN
    ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
    SIMP_TAC[]]);;

the_interface := mg_red_frobquad_saved_interface;;
type_invention_error := mg_red_frobquad_saved_tie;;
