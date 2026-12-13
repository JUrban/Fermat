(* ========================================================================= *)
(* The rational Tate module of J_1(M) is finitely generated over Q_p.        *)
(*                                                                           *)
(* For an abelian group G and a prime p the rational Tate module V_p(G) is   *)
(* the union of the p^(-k) T_p(G): every element of V_p(G) has a multiple by *)
(* a power of p in the Tate module T_p(G), and the scalars of Z_p act on     *)
(* T_p(G) as their images in Q_p act on V_p(G). So a finite set that         *)
(* generates T_p(G) over Z_p generates V_p(G) over Q_p                       *)
(* (RATIONAL_TATE_MODULE_FINITELY_GENERATED). For G = J_1(M) over an         *)
(* algebraically closed field of characteristic 0 the Tate module is         *)
(* finitely generated over Z_p (MODULE_FINITE_PADIC_INT_TATE_MODULE_JONE),   *)
(* hence the statement of the title                                          *)
(* (RATIONAL_TATE_MODULE_JONE_FINITELY_GENERATED). It is what the algebra of *)
(* the Hecke operators on V_p(J_1(M)) needs to be finite over Q_p.           *)
(*                                                                           *)
(* The first section holds general lemmas. No new definitions.               *)
(* ========================================================================= *)

let mg_top_tatefg_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonetorsion.ml";;

let mg_top_tatefg_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Generators of the Tate module over the p-adic integers generate the       *)
(* rational Tate module over the p-adic numbers. No divisibility of G and no *)
(* count of its torsion is asked: for the trivial group both modules are     *)
(* trivial.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_FINITELY_GENERATED = prove
 (`!(G:A group) p.
        prime p /\ abelian_group G /\
        finitely_generated_module (padic_integer_ring p)
          (tate_module G p,tate_module_smul G p)
        ==> finitely_generated_module (padic_number_field p)
              (rational_tate_module G p)`,
  let ops = prove
   (`!(G:A group) p.
        group_mul (tate_module G p) =
        group_mul (FST(rational_tate_module G p)) /\
        group_inv (tate_module G p) =
        group_inv (FST(rational_tate_module G p)) /\
        group_id (tate_module G p) =
        group_id (FST(rational_tate_module G p))`,
    REWRITE_TAC[tate_module; rational_tate_module; SUBGROUP_GENERATED;
                FST]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `bs:(num->A)->bool` STRIP_ASSUME_TAC))) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PAIR] THEN
  REWRITE_TAC[finitely_generated_module] THEN
  EXISTS_TAC `bs:(num->A)->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PADIC_NUMBER_FIELD) THEN
  REWRITE_TAC[field_of_fractions; RING_MONOMORPHISM_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_integer_ring p)
        ==> padic_integer_inclusion p a IN
            ring_carrier(padic_number_field p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_homomorphism (padic_integer_ring p,padic_number_field p)
                        (padic_integer_inclusion p)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(bs:(num->A)->bool) SUBSET
    group_carrier(FST(rational_tate_module G p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN
    ASM_SMT_TAC[TATE_MODULE_IN_RATIONAL_TATE_MODULE; SUBSET];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `module (padic_number_field p) (rational_tate_module (G:A group) p)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `bs SUBSET module_span (padic_number_field p) (rational_tate_module G p)
               (bs:(num->A)->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`;
                   `FST(rational_tate_module (G:A group) p)`;
                   `SND(rational_tate_module (G:A group) p)`;
                   `bs:(num->A)->bool`] MODULE_SPAN_SUPERSET) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(rational_tate_module (G:A group) p))
        ==> SND(rational_tate_module G p) (ring_1(padic_number_field p)) z =
            z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_number_field p`;
                   `FST(rational_tate_module (G:A group) p)`;
                   `SND(rational_tate_module (G:A group) p)`]
      MODULE_1_SMUL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (padic_number_field p) (rational_tate_module (G:A group) p)
     (module_span (padic_number_field p) (rational_tate_module G p) bs)`
  MP_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "clo")) THEN
  SUBGOAL_THEN
   `group_carrier(tate_module (G:A group) p) SUBSET
    module_span (padic_number_field p) (rational_tate_module G p) bs`
  (LABEL_TAC "tin") THENL
   [MP_TAC(ISPECL
     [`padic_integer_ring p`; `tate_module (G:A group) p`;
      `tate_module_smul (G:A group) p`; `bs:(num->A)->bool`;
      `module_span (padic_number_field p)
         (rational_tate_module (G:A group) p) bs INTER
       group_carrier(tate_module G p)`] MODULE_SPAN_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(SET_RULE
       `(x:C->bool) SUBSET s ==> t INTER x SUBSET s INTER t`) THEN
      FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[submodule; IN_INTER] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `module_span (padic_number_field p)
          (rational_tate_module (G:A group) p) bs subgroup_of
        FST(rational_tate_module G p)` THEN
      MP_TAC(ISPEC `tate_module (G:A group) p` GROUP_ID) THEN
      MP_TAC(ISPEC `tate_module (G:A group) p` GROUP_INV) THEN
      MP_TAC(ISPEC `tate_module (G:A group) p` GROUP_MUL) THEN
      REWRITE_TAC[subgroup_of; IN_INTER; INTER_SUBSET; ops] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:num->int->bool`; `x:num->A`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC TATE_MODULE_SMUL THEN ASM_SIMP_TAC[PRIME_IMP_NZ]] THEN
    SUBGOAL_THEN
     `padic_integer_inclusion p a IN ring_carrier(padic_number_field p)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `tate_module_smul (G:A group) p a x =
      SND(rational_tate_module G p) (padic_integer_inclusion p a) x`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`G:A group`; `p:num`; `x:num->A`]
        TATE_MODULE_IN_RATIONAL_TATE_MODULE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `p:num`; `padic_integer_inclusion p a`;
                     `x:num->A`; `0`; `a:num->int->bool`; `0`]
        RATIONAL_TATE_MODULE_SMUL_EQ) THEN
      ASM_SIMP_TAC[EXP; RING_OF_NUM_1; RING_MUL_RID; GROUP_POW_1;
                   GROUP_ID] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[tate_module_smul; ADD_CLAUSES];
      USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET); ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `y:num->A`]
    IN_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num` o CONJUNCT2) THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `y:num->A`; `k:num`]
    RATIONAL_TATE_MODULE_PRIME_POWER_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = \n. group_pow G ((y:num->A) n) (p EXP k)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_of_num (padic_number_field p) (p EXP k) =
      ring_0(padic_number_field p))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`p:num`; `ring_1(padic_number_field p)`; `k:num`]
      PADIC_NUMBER_FIELD_MUL_PRIME_POWER_EQ_0) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_OF_NUM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:num->A) =
    SND(rational_tate_module G p)
     (ring_inv (padic_number_field p)
       (ring_of_num (padic_number_field p) (p EXP k))) w`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `SND(rational_tate_module (G:A group) p)
       (ring_mul (padic_number_field p)
         (ring_inv (padic_number_field p)
           (ring_of_num (padic_number_field p) (p EXP k)))
         (ring_of_num (padic_number_field p) (p EXP k))) y` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_MUL_LINV; RING_OF_NUM];
      ASM_SIMP_TAC[RATIONAL_TATE_MODULE_SMUL_ASSOC; RING_INV; RING_OF_NUM]];
    ALL_TAC] THEN
  USE_THEN "clo" MATCH_MP_TAC THEN SIMP_TAC[RING_INV; RING_OF_NUM] THEN
  USE_THEN "tin" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* The Jacobian J_1(M).                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rational Tate module of J_1(M) is finitely generated over Q_p, for    *)
(* every level M other than 0 (where J_1(M) is trivial the module is too).   *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_JONE_FINITELY_GENERATED = prove
 (`!(k:B ring) (h:real->B) M p.
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\ prime p
        ==> finitely_generated_module (padic_number_field p)
              (rational_tate_module (jone k h M) p)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_FINITELY_GENERATED THEN
  ASM_SIMP_TAC[MODULE_FINITE_PADIC_INT_TATE_MODULE_JONE] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `field(x1_function_field_bar (k:B ring) (h:real->B) M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ASM_SIMP_TAC[jone; ABELIAN_CURVE_PIC0]]);;

the_interface := mg_top_tatefg_saved_interface;;
type_invention_error := mg_top_tatefg_saved_tie;;
