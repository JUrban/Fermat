(* ========================================================================= *)
(* The norm-free part of the Tate module of J_1(M) at a prime q that divides *)
(* the level once: its dimension is at most 2 g(X_1(M)) - 2 g(X_D), where    *)
(* X_D is the curve of Gamma_1(M / q) INTER Gamma_0(M). No hypotheses: the   *)
(* Galois theory of the function field of X_1(M) over that of X_D is an      *)
(* antecedent of the main statement.                                         *)
(*                                                                           *)
(* The function field fd of X_D over a field k of characteristic 0 is the    *)
(* function field of a curve (CURVE_OVER_X1X0_BASE_CHANGE). Let the function *)
(* field fm of X_1(M) be Galois over fd with group the diamond automorphisms *)
(* of the d in norm_free_reps_at M q, one for each d. Then the norm-free     *)
(* endomorphism of J_1(M) is the norm-free endomorphism of the Galois        *)
(* extension (NORM_FREE_END_EQ_GALOIS), so the norm Pic0(fm) -> Pic0(fd)     *)
(* kills the norm-free part. On the rational Tate modules the norm is onto,  *)
(* since norm o conorm is multiplication by the degree, and its kernel       *)
(* contains every sequence of elements of the norm-free part; the count of   *)
(* dimensions gives the statement (JONE_NORM_FREE_TATE_DIMENSION).           *)
(*                                                                           *)
(* Loading. The prioritize calls between the needs lines are such that in a *)
(* fresh load Library/sl2z.ml, Algebra/hopf.ml and the files after them are  *)
(* read under numeral priorities under which checked files read them. The    *)
(* texts are read under prioritize_num with type_invention_error on; the     *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_g6_nf0_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_pic0_normcon.ml";;
type_invention_error := false;;
needs "FLT/mg_top_tatefg.ml";;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1bar.ml";;
type_invention_error := false;;
needs "FLT/jonetorsion.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "Algebra/hopf.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/xhdiamondcomm.ml";;
type_invention_error := false;;
needs "FLT/jonediamondaut.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x1.ml";;

let mg_g6_nf0_base_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The function field of Gamma_1(N) INTER Gamma_0(M) over a field of         *)
(* characteristic 0 is the function field of a curve.                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_OVER_X1X0_BASE_CHANGE = prove
 (`!(k:B ring) (h:real->B) N M.
        field k /\ ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ N divides M
        ==> field_extension
             (k,laurent_base_change (rational_field,k) h
                  (x1x0_function_field_c rational_field N M))
             (laurent_const k) /\
            curve_over
             (k,laurent_base_change (rational_field,k) h
                  (x1x0_function_field_c rational_field N M))
             (laurent_const k) /\
            finitely_generated_extension
             (k,laurent_base_change (rational_field,k) h
                  (x1x0_function_field_c rational_field N M))
             (laurent_const k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[x1x0_function_field_c;
                 LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 QEXP_FUNCTION_FIELD_C_FIELD_EXTENSION];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `congruence_subgroup_1 N INTER
          congruence_subgroup_0 M`]
    JONE_ES_EXISTS_TRANSCENDENTAL_FINITE_DIMENSIONAL_LAURENT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[GSYM x1x0_function_field_c] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                  SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
      MP_TAC(SPEC `M:num` GAMMA1_COSET_REPS) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`N:num`; `M:num`] GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0) THEN
      ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
      REWRITE_TAC[IN_INTER; SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
      MESON_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; GAMMA1_SUBSET_GAMMA0; SUBSET]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
        RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                  REAL_OF_NUM_EQ];
      ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]];
    MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[transcendental_over]]);;

(* ------------------------------------------------------------------------- *)
(* The norm-free endomorphism of J_1(M) for a set s of residues whose        *)
(* diamond automorphisms are, one for each, the Galois group of the function *)
(* field of X_1(M) over a subfield fd, is the norm-free endomorphism of that *)
(* Galois extension.                                                         *)
(* ------------------------------------------------------------------------- *)

let NORM_FREE_END_EQ_GALOIS = prove
 (`!(k:B ring) (h:real->B) M s fd x.
        field k /\ FINITE s /\
        group_carrier(galois_group (fd,x1_function_field_bar k h M) I) =
        IMAGE (diamond_aut_bar k h M) s /\
        (!d d'. d IN s /\ d' IN s /\
                diamond_aut_bar k h M d = diamond_aut_bar k h M d'
                ==> d = d')
        ==> norm_free_end k h M s x =
            galois_norm_free_end (k,x1_function_field_bar k h M)
              (laurent_const k) fd x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (jone (k:B ring) h M)` ASSUME_TAC THENL
   [REWRITE_TAC[jone] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC] THEN
  REWRITE_TAC[norm_free_end; galois_norm_free_end; GSYM jone] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `CARD (IMAGE (diamond_aut_bar (k:B ring) h M) s) = CARD s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `diamond_aut_bar (k:B ring) h M`;
    `\sg:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool).
        IMAGE (frag_extend (frag_of o IMAGE sg))
            (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)`;
    `s:num->bool`] GROUP_SUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[o_DEF; diamond_one_bar]);;

(* ------------------------------------------------------------------------- *)
(* The count for a subfield fd of the function field of X_1(M) over which it *)
(* is Galois with group the diamond automorphisms of norm_free_reps_at M q.  *)
(* ------------------------------------------------------------------------- *)

let JONE_NORM_FREE_TATE_DIMENSION_GEN = prove
 (`!(k:B ring) (h:real->B) M q p fd bs.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\ prime p /\
        field_extension (k,fd) (laurent_const k) /\
        curve_over (k,fd) (laurent_const k) /\
        finitely_generated_extension (k,fd) (laurent_const k) /\
        finite_extension (fd,x1_function_field_bar k h M) I /\
        galois_extension (fd,x1_function_field_bar k h M) I /\
        group_carrier(galois_group (fd,x1_function_field_bar k h M) I) =
        IMAGE (diamond_aut_bar k h M) (norm_free_reps_at M q) /\
        (!d d'. d IN norm_free_reps_at M q /\ d' IN norm_free_reps_at M q /\
                diamond_aut_bar k h M d = diamond_aut_bar k h M d'
                ==> d = d') /\
        module_independent (padic_number_field p)
          (rational_tate_module (jone k h M) p) bs /\
        (!y n. y IN bs ==> y n IN norm_free_part_at k h M q)
        ==> CARD bs + 2 * curve_genus (k,fd) (laurent_const k) <=
            2 * curve_genus (k,x1_function_field_bar k h M) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(k:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (norm_free_reps_at M q)` ASSUME_TAC THENL
   [REWRITE_TAC[norm_free_reps_at] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d:num | d < M}` THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    IS_CURVE_OVER_X1_FUNCTION_FIELD_BAR) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    ESS_FINITE_TYPE_X1_FUNCTION_FIELD_BAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_has_principal_divisors
     (k:B ring,x1_function_field_bar k h M) (laurent_const k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_OVER_IMP]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_SEPARABLE_EXTENSION) THEN
  MP_TAC(REWRITE_RULE[I_O_ID] (ISPECL
   [`k:B ring`; `fd:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `x1_function_field_bar (k:B ring) h M`; `laurent_const (k:B ring)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `p:num`;
    `bs:(num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->bool`]
   CURVE_PIC0_TATE_NORM_KERNEL_CARD)) THEN
  ASM_SIMP_TAC[GSYM jone; RATIONAL_TATE_MODULE_JONE_FINITELY_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o C MATCH_MP th)) THEN
  REWRITE_TAC[norm_free_part_at; IN_IMAGE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `norm_free_reps_at M q`;
    `fd:(((1->num)->B)#((1->num)->B)->bool)ring`]
   NORM_FREE_END_EQ_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC GALOIS_NORM_FREE_END_NORM THEN ASM_REWRITE_TAC[GSYM jone]);;

(* ------------------------------------------------------------------------- *)
(* The count at fd = the function field of Gamma_1(M DIV q) INTER            *)
(* Gamma_0(M).                                                               *)
(* ------------------------------------------------------------------------- *)

let JONE_NORM_FREE_TATE_DIMENSION = prove
 (`!(k:B ring) (h:real->B) M q p bs.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
        galois_extension
         (laurent_base_change (rational_field,k) h
            (x1x0_function_field_c rational_field (M DIV q) M),
          x1_function_field_bar k h M) I /\
        extension_degree
         (laurent_base_change (rational_field,k) h
            (x1x0_function_field_c rational_field (M DIV q) M),
          x1_function_field_bar k h M) I = q - 1 /\
        group_carrier
         (galois_group
           (laurent_base_change (rational_field,k) h
              (x1x0_function_field_c rational_field (M DIV q) M),
            x1_function_field_bar k h M) I) =
        IMAGE (diamond_aut_bar k h M) (norm_free_reps_at M q) /\
        (!d d'. d IN norm_free_reps_at M q /\ d' IN norm_free_reps_at M q /\
                diamond_aut_bar k h M d = diamond_aut_bar k h M d'
                ==> d = d') /\
        module_independent (padic_number_field p)
          (rational_tate_module (jone k h M) p) bs /\
        (!y n. y IN bs ==> y n IN norm_free_part_at k h M q)
        ==> CARD bs +
            2 * curve_genus
                 (k,laurent_base_change (rational_field,k) h
                      (x1x0_function_field_c rational_field (M DIV q) M))
                 (laurent_const k) <=
            2 * curve_genus (k,x1_function_field_bar k h M) (laurent_const k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k:B ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M DIV q) divides M` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `q:num` THEN
    ASM_SMT_TAC[DIVIDES_DIV_MULT; MULT_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M DIV q`; `M:num`]
    CURVE_OVER_X1X0_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC JONE_NORM_FREE_TATE_DIMENSION_GEN THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `p:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`;
    `laurent_base_change (rational_field,k:B ring) h
       (x1x0_function_field_c rational_field (M DIV q) M)`;
    `x1_function_field_bar (k:B ring) h M`] EXTENSION_DEGREE_EQ_0) THEN
  ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION] THEN
  MP_TAC(SPEC `q:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(q - 1 = 0)` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

the_interface := mg_g6_nf0_base_saved_interface;;
type_invention_error := mg_g6_nf0_base_saved_tie;;
