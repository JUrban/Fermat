(* ========================================================================= *)
(* Inertia acts trivially on the Tate module of J_1(M) away from the level.  *)
(*                                                                           *)
(* k an algebraic closure of the rationals, v a valuation ring of k with     *)
(* maximal ideal m over a prime l not dividing M, sg in the inertia group    *)
(* of (v,m). A degree-zero divisor class z of X_H(M) over k with t z = 0, l  *)
(* not dividing t, is fixed by sg: the class sg z - z is killed by t and     *)
(* its reduction is 0, since the reduction does not see the action of the    *)
(* inertia group; so it is 0 by the injectivity of the reduction on the      *)
(* torsion prime to l. For H trivial and t a power of a prime p other than   *)
(* l this is the statement on the p-adic Tate module of J_1(M).              *)
(* ========================================================================= *)

let mg_red_tate_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_red_tors.ml";;
type_invention_error := true;;

let mg_red_tate_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The inertia group fixes the torsion prime to l of the Jacobian of X_H.    *)
(* ------------------------------------------------------------------------- *)

let XH_BAR_PIC0_TORSION_EQ_SELF_OF_MEM_INERTIA = prove
 (`!(k:B ring) (h:real->B) M (H:int->bool) l v m sg t z.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
        prime l /\ ~(l divides M) /\ valuation_lies_over k (v,m) l /\
        sg IN group_carrier
               (inertia_group (rational_field,k) h (subring_generated k v) m)
                   /\
        ~(l divides t) /\
        z IN group_carrier (curve_pic0 (k,laurent_base_change
            (rational_field,k) h (xh_function_field M H)) (laurent_const k)) /\
        group_pow (curve_pic0 (k,laurent_base_change (rational_field,k) h
            (xh_function_field M H)) (laurent_const k)) z t = group_id
            (curve_pic0 (k,laurent_base_change (rational_field,k) h
            (xh_function_field M H)) (laurent_const k))
        ==> IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) z
            = z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`; `v:B->bool`;
    `m:B->bool`]
   EXISTS_TRANSCENDENTAL_AND_REDUCTION_INPUTS_QEXP_MOD_L_GAMMAH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL
   [`h:real->B`; `rational_field`; `k:B ring`; `v:B->bool`; `m:B->bool`;
    `sg:B->B`] VALUATION_SUBRING_INERTIA_GROUP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (sg:B->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_automorphism k (sg:B->B)` THEN
    MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `{n | &n IN (H:int->bool)}`]
    GAMMAH_FINITE_INDEX_T) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = gammaH M {n | &n IN (H:int->bool)}` THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let eq = el 3 (CONJUNCTS th) in
    RULE_ASSUM_TAC(REWRITE_RULE[eq]) THEN REWRITE_TAC[eq] THEN
    ASSUME_TAC eq THEN
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0; 1; 4]) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_coeffmap (k:B ring,k) sg (laurent_const k c) =
            laurent_const k (sg c)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `G:mat2->bool`; `sg:B->B`]
    QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
       ring)`;
    `laurent_coeffmap (k:B ring,k) sg`; `sg:B->B`]
   CURVE_PIC0_IMAGE_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "act")] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) G`; `laurent_const (k:B
       ring)`;
    `laurent_coeffmap (k:B ring,k) sg`; `sg:B->B`; `t:num`;
        `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
   CURVE_PIC0_TORSION_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`;
                 `G:mat2->bool`] REDUCTION_QEXP_MOD_L) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "red" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `v:B->bool`; `m:B->bool`; `G:mat2->bool`;
    `sg:B->B`; `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
   REDUCTION_QEXP_MOD_L_SMUL_EQ_SELF_OF_MEM_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abelian_group (curve_pic0 (k:B ring,qexp_function_field_c (k:B
      ring) G) (laurent_const k))` ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    UNDISCH_TAC `field_extension (k:B ring,qexp_function_field_c (k:B ring) G)
        (laurent_const k)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ABBREV_TAC `J = curve_pic0 (k:B ring,qexp_function_field_c (k:B ring) G)
      (laurent_const k)` THEN
  ABBREV_TAC `sz = IMAGE (frag_extend (frag_of o IMAGE (laurent_coeffmap (k:B
      ring,k) sg)))
      (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool)` THEN
  SUBGOAL_THEN `(sz:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) IN
      group_carrier J` ASSUME_TAC THENL
   [EXPAND_TAC "sz" THEN USE_THEN "act" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `H:int->bool`; `l:num`; `v:B->bool`;
    `m:B->bool`; `t:num`; `group_div J
        (sz:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) z`]
   EQ_ZERO_OF_REDUCTION_QEXP_MOD_L_GAMMAH_EQ_ZERO_OF_NSMUL_EQ_ZERO) THEN
  REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[group_div] THEN
      MP_TAC(ISPECL
          [`J:((((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) group`;
          `sz:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`;
          `group_inv J
          (z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool)`;
                     `t:num`] ABELIAN_GROUP_MUL_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
          [`J:((((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) group`;
          `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`; `t:num`]
          GROUP_INV_POW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[GROUP_INV_ID] THEN
      SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
      USE_THEN "red" (MP_TAC o SPECL
          [`sz:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`;
          `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`] o
        MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_DIV_REFL THEN
      USE_THEN "red" MP_TAC THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:((((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool)
      group`; `sz:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`;
      `z:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
      GROUP_DIV_EQ_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main statement: the Tate module of J_1(M) at a prime p other than l.  *)
(* ------------------------------------------------------------------------- *)

let REP_TATE_MODULE_JONE_EQ_SELF_OF_MEM_INERTIA_SUBGROUP = prove
 (`!(k:B ring) (h:real->B). jone_inertia_fix_hyp k h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[jone_inertia_fix_hyp] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l divides M) /\ ~(l divides p)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(l divides M * p)` THEN
    MESON_TAC[DIVIDES_RMUL; DIVIDES_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `{n | &n IN {(&1):int}} = {1}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `{1}`] GAMMAH_FINITE_INDEX_T) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`]
    QEXP_FIELD_BAR_CURVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
                       ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `abelian_group (jone (k:B ring) h M)` ASSUME_TAC THENL
   [REWRITE_TAC[jone; x1_function_field_bar; x1_function_field;
                x1_function_field_c] THEN
    MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `field_extension
         (k:B ring,qexp_function_field_c k (congruence_subgroup_1 M))
        (laurent_const k)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`;
      `x:num->(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool`]
    IN_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  MP_TAC(SPECL [`n:num`; `l:num`; `p:num`] PRIME_DIVEXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `{(&1):int}`; `l:num`; `v:B->bool`;
    `m:B->bool`; `sg:B->B`; `p EXP n`;
        `(x:num->(((((1->num)->B)#((1->num)->B)->bool)->bool)frag)->bool) n`]
   XH_BAR_PIC0_TORSION_EQ_SELF_OF_MEM_INERTIA) THEN
  ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `curve_pic0 (k:B ring,laurent_base_change (rational_field,k) h
       (xh_function_field M {(&1):int})) (laurent_const k) = jone k h M`
  SUBST1_TAC THENL
   [REWRITE_TAC[jone; x1_function_field_bar; x1_function_field;
                x1_function_field_c; xh_function_field;
                xh_function_field_c] THEN
    ASM_REWRITE_TAC[GAMMAH_TRIVIAL];
    ASM_REWRITE_TAC[]]);;

the_interface := mg_red_tate_saved_interface;;
type_invention_error := mg_red_tate_saved_tie;;
