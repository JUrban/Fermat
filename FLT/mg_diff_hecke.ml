(* ========================================================================= *)
(* The Hecke correspondence T_l of X_1(M) at a prime l not dividing M on     *)
(* q-expansions of differentials: a_n(T_l om) = a_(n l)(om) + l a_(n/l)      *)
(* (<l> om), where <l> om is the correspondence of the diamond               *)
(* automorphism (COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_NOT_DVD).   *)
(*                                                                           *)
(* The map q -> q^l carries the field l0 of X_1(M) into the field l1 of      *)
(* Gamma_1(M) INTER Gamma_0(M l) with degree l + 1. The l + 1 embeddings of  *)
(* l1 over the image are the l twists q -> z^b q and x |-> (W x)(q^l), W     *)
(* the automorphism of l1 that exchanges the two embeddings of l0 (the       *)
(* Atkin-Lehner exchange): LAURENT_QEXPAND_TRACE_SUM_QTWIST_EXTRA. The       *)
(* correspondence of an automorphism s of a field that fixes j is the        *)
(* pullback along its inverse: om = f dj |-> (s^-1 f) dj.                    *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

let mg_diff_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_trace.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_eisgn.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma1eisint.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_gamma0unitsfaith.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/integralextend.ml";;
type_invention_error := false;;
needs "FLT/hopfpointcount.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj.ml";;
type_invention_error := false;;
needs "FLT/mf_frickeconj2.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_frickesum.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_dazlevel.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_posdet.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
type_invention_error := false;;
needs "FLT/modcurve_starbank.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_zetaeven.ml";;
type_invention_error := false;;
needs "FLT/cyclotomicembed.ml";;
type_invention_error := false;;
needs "FLT/mf_cyclofixed.ml";;
type_invention_error := false;;
needs "FLT/mf_qcoeffadjoin.ml";;
type_invention_error := false;;
needs "FLT/mf_qcoeffdvd.ml";;
type_invention_error := false;;
needs "FLT/modcurve_alintegral.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_ops_exchange.ml";;
type_invention_error := true;;

let mg_diff_hecke_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_la",`:((1->num)->A)#((1->num)->A)->bool`);;
new_type_abbrev("mgd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The q^p-expansion of the trace along q -> q^p when the degree is p + 1.   *)
(* ------------------------------------------------------------------------- *)

let NOT_PRIME_INT_DIVIDES_NEG_1 = prove
 (`!p. prime p ==> ~((&p:int) divides -- &1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p divides 1` MP_TAC THENL
   [REWRITE_TAC[num_divides] THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]]);;

let LAURENT_QEXPAND_TRACE_SUM_QTWIST_EXTRA = prove
 (`!(k:A ring) (l0:mgd_la ring) (l1:mgd_la ring) p z W x.
     field k /\ ring_char k = 0 /\ prime p /\
     subfield_generated (laurent_field k) (ring_carrier l0) = l0 /\
     subfield_generated (laurent_field k) (ring_carrier l1) = l1 /\
     finite_extension (l0,l1) (laurent_qexpand k p) /\
     extension_degree (l0,l1) (laurent_qexpand k p) = p + 1 /\
     modular_jq k IN ring_carrier l1 /\
     z IN ring_carrier k /\ ring_order k z = p /\
     ring_homomorphism (l1,l1) W /\
     (!y. y IN ring_carrier l0 ==> W (laurent_qexpand k p y) = y) /\
     x IN ring_carrier l1
     ==> laurent_qexpand k p
          (algebra_trace (l0,l1) (laurent_qexpand k p) x) =
         ring_add (laurent_field k)
          (ring_sum (laurent_field k) {b | b < p}
            (\b. laurent_qtwist k (ring_pow k z b) x))
          (laurent_qexpand k p (W x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `separable_extension (l0:mgd_la ring,l1:mgd_la ring)
      (laurent_qexpand (k:A ring) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = ring_0 (k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_order (k:A ring) (ring_0 k) = p` THEN
    REWRITE_TAC[RING_ORDER_0] THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[PRIME_0; PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (k:A ring) z p = ring_1 k` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_pow (k:A ring) z i IN ring_carrier k /\
        ~(ring_pow k z i = ring_0 k) /\
        ring_pow k (ring_pow k z i) p = ring_1 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; RING_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `laurent_field (k:A ring)`
    ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`mc:(mgd_la#num)ring`; `e:mgd_la->mgd_la#num`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  REWRITE_TAC[field_extension; ring_monomorphism] THEN STRIP_TAC THEN
  POP_ASSUM(LABEL_TAC "einj") THEN
  SUBGOAL_THEN
   `!gq. ring_homomorphism(laurent_field (k:A ring),laurent_field k) gq
         ==> ring_homomorphism(l0,mc)
               (\y. (e:mgd_la->mgd_la#num) (gq y)) /\
             ring_homomorphism(l1,mc) (\y. e (gq y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INCLUSION_COMPOSE THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l1 ==> (W:mgd_la->mgd_la) y IN ring_carrier l1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (l1,l1) (W:mgd_la->mgd_la)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l1,mc)
     (\y:mgd_la.
        (e:mgd_la->mgd_la#num) (laurent_qexpand (k:A ring) p (W y)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `laurent_qexpand (k:A ring) p`) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `ring_homomorphism (l1,l1) (W:mgd_la->mgd_la)` THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k:A ring) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier (k:A ring) /\ ~(u = ring_0 k)
        ==> laurent_qtwist k u (modular_jq k) IN
            ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ~((e:mgd_la->mgd_la#num)
            (laurent_qtwist (k:A ring) (ring_pow k z i) (modular_jq k)) =
          e (laurent_qexpand k p (W (modular_jq k))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `laurent_qtwist (k:A ring) (ring_pow k z i) (modular_jq k) =
      laurent_qexpand k p (W (modular_jq k))`
    MP_TAC THENL
     [USE_THEN "einj" MATCH_MP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&1))`) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_NEG1_QTWIST_MODULAR_JQ; LAURENT_QEXPAND;
                 NOT_PRIME_INT_DIVIDES_NEG_1] THEN
    DISCH_THEN(MP_TAC o AP_TERM `ring_inv (k:A ring)`) THEN
    ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT; RING_INV_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) p`;
    `\y. (e:mgd_la->mgd_la#num) (laurent_qexpand (k:A ring) p y)`;
    `l0:mgd_la ring`; `l1:mgd_la ring`; `mc:(mgd_la#num)ring`;
    `\i y. if i < p
           then (e:mgd_la->mgd_la#num)
                  (laurent_qtwist (k:A ring) (ring_pow k z i) y)
           else e (laurent_qexpand k p (W y))`;
    `{b:num | b < p + 1}`; `x:mgd_la`]
   ALGEBRA_TRACE_SUM_DISTINCT_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `laurent_qexpand (k:A ring) p`) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `i:num < p` THEN ASM_REWRITE_TAC[] THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPEC
            `laurent_qtwist (k:A ring) (ring_pow k z i)`) THEN
          ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
          X_GEN_TAC `y:mgd_la` THEN DISCH_TAC THEN AP_TERM_TAC THEN
          MATCH_MP_TAC LAURENT_QTWIST_QEXPAND_ROOT_OF_UNITY THEN
          ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      ASM_CASES_TAC `i:num < p` THEN ASM_CASES_TAC `j:num < p` THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `laurent_qtwist (k:A ring) (ring_pow k z i) (modular_jq k) =
          laurent_qtwist k (ring_pow k z j) (modular_jq k)`
        MP_TAC THENL
         [USE_THEN "einj" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff (k:A ring) (--(&1))`) THEN
        ASM_SIMP_TAC[LAURENT_COEFF_NEG1_QTWIST_MODULAR_JQ] THEN
        DISCH_THEN(MP_TAC o AP_TERM `ring_inv (k:A ring)`) THEN
        ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN
        ASM_SIMP_TAC[RING_POW_EQ_LT_EQ];
        FIRST_X_ASSUM(MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
        ASM_REWRITE_TAC[];
        ASM_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand (k:A ring) p (W (x:mgd_la)) IN
    ring_carrier(laurent_field k) /\
    (e:mgd_la->mgd_la#num) (laurent_qexpand k p (W x)) IN ring_carrier mc`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND]; DISCH_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "einj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND] THEN
    ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER; SUBSET];
    MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{b:num | b < p + 1} = p INSERT {b | b < p}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; LT_REFL] THEN
  MP_TAC(ISPECL
   [`\b. laurent_qtwist (k:A ring) (ring_pow k z b) (x:mgd_la)`;
    `{b:num | b < p}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism(laurent_field (k:A ring),
                                mc:(mgd_la#num)ring)
               (e:mgd_la->mgd_la#num)`))) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; o_DEF] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field (k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`ring_sum (laurent_field (k:A ring)) {b | b < p}
       (\b. laurent_qtwist k (ring_pow k z b) (x:mgd_la))`;
    `laurent_qexpand (k:A ring) p (W (x:mgd_la))`]
   (MATCH_MP RING_HOMOMORPHISM_ADD
     (ASSUME `ring_homomorphism(laurent_field (k:A ring),
                                mc:(mgd_la#num)ring)
               (e:mgd_la->mgd_la#num)`))) THEN
  ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum (mc:(mgd_la#num)ring) {b | b < p}
     (\i. if i < p
          then (e:mgd_la->mgd_la#num)
                 (laurent_qtwist (k:A ring) (ring_pow k z i) x)
          else e (laurent_qexpand k p (W x))) =
    ring_sum mc {b | b < p}
     (\b. e (laurent_qtwist k (ring_pow k z b) x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence of an automorphism s of a function field l over k      *)
(* that fixes a separating element t: the trace along s of om = f dt is      *)
(* (s^-1 f) dt.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) t s om.
     field_extension (k,l) h /\ transcendental_over (k,l) h t /\
     finite_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     separable_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     s IN group_carrier(galois_group (k,l) h) /\ s t = t /\
     om IN group_carrier(FST(kahler_module (k,l) h))
     ==> curve_differential_correspondence (k,l,l) h h s I om =
         SND(kahler_module (k,l) h)
           (inverse s (curve_kahler_coeff (k,l) h t om))
           (kahler_d (k,l) h t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
  STRIP_TAC THEN
  REWRITE_TAC[curve_differential_correspondence; restrict_scalars; I_THM;
              ETA_AX; PAIR] THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `t IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
  ABBREV_TAC `f = curve_kahler_coeff (k:A ring,l:B ring) h t om` THEN
  SUBGOAL_THEN
   `f IN ring_carrier (l:B ring) /\
    om = SND(kahler_module (k:A ring,l) h) f (kahler_d (k,l) h t)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    USE_THEN "c1" (MP_TAC o SPEC `om:(B->B)->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `kahler_lift (k:A ring,l:B ring) h (kahler_module (k,l) h)
     (kahler_d (k,l) h)
     (SND(kahler_module (k,l) h) f (kahler_d (k,l) h t)) =
    SND(kahler_module (k,l) h) f (kahler_d (k,l) h t)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `h:A->B`; `I:B->B`;
      `f:B`; `t:B`] KAHLER_PULLBACK_SMUL_D_GEN) THEN
    ASM_REWRITE_TAC[I_THM; ETA_AX; PAIR; FIELD_EXTENSION_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (l:B ring,l) (s:B->B) /\ finite_extension (l,l) s /\
    separable_extension (l,l) s /\ ring_homomorphism (l,l) s /\
    extension_degree (l,l) s = 1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_ISOMORPHISM; FINITE_EXTENSION_ISOMORPHISM;
                 SEPARABLE_EXTENSION_ISOMORPHISM;
                 EXTENSION_DEGREE_ISOMORPHISM;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_module (k:A ring,l:B ring) ((s:B->B) o (h:A->B)) =
    kahler_module (k,l) h /\
    kahler_d (k,l) (s o h) = kahler_d (k,l) h`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC KAHLER_MODULE_BASE_IMAGE THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN u ==> (f:A->B) x = g x) ==> IMAGE f u = IMAGE g u`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t w. curve_kahler_coeff (k:A ring,l:B ring) ((s:B->B) o (h:A->B)) t w =
          curve_kahler_coeff (k,l) h t w`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[curve_kahler_coeff]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:B`;
    `SND(kahler_module (k:A ring,l:B ring) h) f (kahler_d (k,l) h t)`]
   CURVE_DIFFERENTIAL_TRACE_SEPARATING) THEN
  ASM_SIMP_TAC[KAHLER_MODULE_SMUL; KAHLER_D_IN_CARRIER] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `inverse (s:B->B) f IN ring_carrier l /\ s (inverse s f) = f`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE; PERMUTES_INVERSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B->B`; `l:B ring`; `l:B ring`; `inverse (s:B->B) f`]
    ALGEBRA_TRACE_NORM_BASE) THEN
  ASM_SIMP_TAC[RING_OF_NUM_1; RING_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphisms of the function field of X_1(M) fix j.          *)
(* ------------------------------------------------------------------------- *)

let FIELD_DIV_MUL_CANCEL_RIGHT = prove
 (`!(r:A ring) x g.
        field r /\ x IN ring_carrier r /\ g IN ring_carrier r /\
        ~(g = ring_0 r)
        ==> ring_div r (ring_mul r x g) g = x`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let IS_DIAMOND_AUT_MODULAR_JQ = prove
 (`!M d s.
     s IN group_carrier
           (galois_group (rational_field,x1_function_field M)
                         (laurent_const rational_field)) /\
     is_diamond_aut M d s
     ==> s (modular_jq rational_field) = modular_jq rational_field`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_diamond_aut] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `group_carrier modular_group`]
    MODULAR_JQ_IN_INT_FORM_RATIOS_C) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET_REFL; INT_FORM_RATIOS_C;
              IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`w:num`; `f:complex->complex`; `fd:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `modular_jq rational_field`)) THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(gm:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`w:num`; `f:complex->complex`; `fd:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_SUBGROUP THEN
    EXISTS_TAC `group_carrier modular_group` THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[slash_qexp_c] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (modular_slash (&w) gm (f:complex->complex)) =
       qcoefficient (&1) f /\
    qcoefficient (&1) (modular_slash (&w) gm (fd:complex->complex)) =
        qcoefficient (&1) fd`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_SLASH_INVARIANT THEN
    EXISTS_TAC `group_carrier modular_group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `fd:complex->complex`; `pf:(1->num)->int`;
    `pg:(1->num)->int`] LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s (modular_jq rational_field) IN
    ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP_FIELD_CARRIER_SUBSET THEN
    EXISTS_TAC `congruence_subgroup_1 M` THEN
    UNDISCH_TAC
     `s IN group_carrier
            (galois_group (rational_field,x1_function_field M)
                          (laurent_const rational_field))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP; x1_function_field; x1_function_field_c] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
    SIMP_TAC[FFK_JQ_IN_QEXP_FUNCTION_FIELD_C; FIELD_RATIONAL_FIELD;
             GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
              RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULAR_JQ; FIELD_RATIONAL_FIELD] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    aconv (rhs(concl th))
     `laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) (f:complex->complex) (m one))`)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_MUL_CANCEL_RIGHT THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; LAURENT_EMBED_QCOEFF_IN;
               LAURENT_EMBED_QCOEFF_EQ_0; LAURENT_COEFFMAP;
               FIELD_RATIONAL_FIELD;
               RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX]);;

let DIAMOND_AUT_BAR_MODULAR_JQ = prove
 (`!(k:B ring) (h:real->B) M d.
        field k /\ ring_homomorphism (rational_field,k) h
        ==> diamond_aut_bar k h M d (modular_jq k) = modular_jq k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `diamond_aut M d (modular_jq rational_field) = modular_jq rational_field`
  ASSUME_TAC THENL
   [REWRITE_TAC[diamond_aut] THEN COND_CASES_TAC THEN REWRITE_TAC[I_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP IS_DIAMOND_AUT_MODULAR_JQ);
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`; `diamond_aut M
          d`]
    BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_c; GSYM x1_function_field;
                  DIAMOND_AUT_IN_GALOIS_GROUP; GSYM diamond_aut_bar] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[is_base_change_aut_of] THEN
  DISCH_THEN(MP_TAC o SPEC `modular_jq rational_field`) THEN
  ASM_SIMP_TAC[MODULAR_JQ_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
  SIMP_TAC[FFK_JQ_IN_QEXP_FUNCTION_FIELD_C; FIELD_RATIONAL_FIELD;
           GAMMA1_SUBSET_SL2Z]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism W of a function field l over k that exchanges two         *)
(* elements t and t', t separating: if dt' = w dt then W(w) * w = 1          *)
(* (pull dt' = w dt back along W).                                           *)
(* ------------------------------------------------------------------------- *)

let KAHLER_D_RATIO_EXCHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) W t t' w.
     field_extension (k,l) h /\ transcendental_over (k,l) h t /\
     separable_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     ring_homomorphism (l,l) W /\
     (!c. c IN ring_carrier k ==> W (h c) = h c) /\
     t' IN ring_carrier l /\ w IN ring_carrier l /\
     W t = t' /\ W t' = t /\
     SND(kahler_module (k,l) h) w (kahler_d (k,l) h t) = kahler_d (k,l) h t'
     ==> ring_mul l (W w) w = ring_1 l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(W:B->B) w IN ring_carrier l /\ W (ring_1 l) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    KAHLER_D_BASIS_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_1; KAHLER_MODULE_MUL_SMUL;
               KAHLER_MODULE_SMUL_1; KAHLER_D_IN_CARRIER] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `h:A->B`; `W:B->B`;
    `w:B`; `t:B`] KAHLER_PULLBACK_SMUL_D_TWIST) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `h:A->B`; `W:B->B`;
    `ring_1 (l:B ring)`; `t':B`] KAHLER_PULLBACK_SMUL_D_TWIST) THEN
  ASM_SIMP_TAC[RING_1; KAHLER_MODULE_SMUL_1; KAHLER_D_IN_CARRIER] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The correspondence "trace along q -> q^p of the pullback along the        *)
(* inclusion" on q-expansions of differentials when the degree is p + 1 and  *)
(* an endomorphism W of l1 exchanges the two embeddings of l0 up to a map    *)
(* si of l0: W(x(q^p)) = x and W x = (si x)(q^p). Then                       *)
(* a_i |-> a_(i p) + p * a_(i/p) of (si f) theta(j), for om = f dj.          *)
(* ------------------------------------------------------------------------- *)

let COEFF_DIFF_QEXP_CORRESPONDENCE_QEXPAND_EXCHANGE = prove
 (`!(k:A ring) (l0:mgd_la ring) (l1:mgd_la ring) p W si om i.
     field k /\ ring_char k = 0 /\ prime p /\
     (?z. z IN ring_carrier k /\ ring_order k z = p) /\
     subfield_generated (laurent_field k) (ring_carrier l0) = l0 /\
     subfield_generated (laurent_field k) (ring_carrier l1) = l1 /\
     ring_carrier l0 SUBSET ring_carrier l1 /\
     IMAGE (laurent_const k) (ring_carrier k) SUBSET ring_carrier l0 /\
     modular_jq k IN ring_carrier l0 /\
     finite_extension
      (subfield_generated l0
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       l0) I /\
     finite_extension
      (subfield_generated l1
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       l1) I /\
     finite_extension (l0,l1) (laurent_qexpand k p) /\
     extension_degree (l0,l1) (laurent_qexpand k p) = p + 1 /\
     ring_homomorphism (l1,l1) W /\
     (!c. c IN ring_carrier k
          ==> W (laurent_const k c) = laurent_const k c) /\
     (!x. x IN ring_carrier l0 ==> W (laurent_qexpand k p x) = x) /\
     (!x. x IN ring_carrier l0
          ==> si x IN ring_carrier l0 /\
              W x = laurent_qexpand k p (si x)) /\
     si (modular_jq k) = modular_jq k /\
     om IN group_carrier(FST(kahler_module (k,l0) (laurent_const k)))
     ==> laurent_coeff k i
          (modular_diff_qexp k l0
            (curve_differential_correspondence (k,l0,l1)
               (laurent_const k) (laurent_const k)
               (laurent_qexpand k p) I om)) =
         ring_add k
          (laurent_coeff k (i * &p) (modular_diff_qexp k l0 om))
          (ring_mul k (ring_of_num k p)
            (if &p divides i
             then laurent_coeff k (i div &p)
                   (ring_mul (laurent_field k)
                     (si (curve_kahler_coeff (k,l0) (laurent_const k)
                            (modular_jq k) om))
                     (laurent_theta k (modular_jq k)))
             else ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:mgd_la ring`; `l1:mgd_la ring`; `p:num`;
    `om:(mgd_la->mgd_la)->bool`]
   COEFF_DIFF_QEXP_CORRESPONDENCE_QEXPAND_CORE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:mgd_la`
   (X_CHOOSE_THEN `w:mgd_la` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[modular_diff_qexp] THEN
  ABBREV_TAC
   `f = curve_kahler_coeff (k:A ring,l0:mgd_la ring) (laurent_const k)
          (modular_jq k) om` THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PERFECT_FIELD_CHAR_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k) (ring_carrier (k:A ring)) SUBSET
    ring_carrier (l1:mgd_la ring) /\
    modular_jq k IN ring_carrier l1`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`]
    LAURENT_SUBFIELD_DIFF_QEXP_SETTING) THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:mgd_la ring`]
    LAURENT_SUBFIELD_DIFF_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l1:mgd_la ring`] LAURENT_SUBFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_theta (k:A ring) (modular_jq k) IN
    ring_carrier(laurent_field k) /\
    laurent_qexpand k p (laurent_theta k (modular_jq k)) IN
    ring_carrier(laurent_field k) /\
    (u:mgd_la) IN ring_carrier(laurent_field k) /\
    (w:mgd_la) IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ; LAURENT_QEXPAND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l0:mgd_la ring`; `laurent_const (k:A ring)`;
                 `modular_jq (k:A ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(mgd_la->mgd_la)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(si:mgd_la->mgd_la) f IN ring_carrier l0 /\
    (W:mgd_la->mgd_la) f = laurent_qexpand (k:A ring) p (si f) /\
    W (modular_jq k) = laurent_qexpand k p (modular_jq k) /\
    W (laurent_qexpand k p (modular_jq k)) = modular_jq k /\
    (!y. y IN ring_carrier l1 ==> W y IN ring_carrier l1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ring_homomorphism (l1,l1) (W:mgd_la->mgd_la)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand (k:A ring) p (modular_jq k) IN
    ring_carrier (l1:mgd_la ring)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      aconv (lhs(concl th)) `(W:mgd_la->mgd_la) (modular_jq (k:A ring))`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:A ring)) ((W:mgd_la->mgd_la) w) w =
    ring_1(laurent_field k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l1:mgd_la ring`; `laurent_const (k:A ring)`;
      `W:mgd_la->mgd_la`; `modular_jq (k:A ring)`;
      `laurent_qexpand (k:A ring) p (modular_jq k)`; `w:mgd_la`]
     KAHLER_D_RATIO_EXCHANGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(W:mgd_la->mgd_la) u IN ring_carrier(laurent_field (k:A ring)) /\
    ring_mul (laurent_field k) (laurent_const k (ring_of_num k p))
     (laurent_qexpand k p
       (ring_mul (laurent_field k) ((si:mgd_la->mgd_la) f)
          (laurent_theta k (modular_jq k)))) =
    ring_mul (laurent_field k) (W u) (laurent_theta k (modular_jq k))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    CONV_TAC SYM_CONV THEN
    SUBGOAL_THEN
     `(W:mgd_la->mgd_la) w IN ring_carrier(laurent_field (k:A ring)) /\
      (si:mgd_la->mgd_la) f IN ring_carrier(laurent_field k) /\
      laurent_qexpand k p (si f) IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(W:mgd_la->mgd_la) u =
      ring_mul (laurent_field (k:A ring))
        (laurent_qexpand k p ((si:mgd_la->mgd_la) f)) w`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`u:mgd_la`; `w:mgd_la`]
       (MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism (l1,l1) (W:mgd_la->mgd_la)`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
    MP_TAC(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field (k:A ring)`))))) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MUL_SYM; RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC
   `tr = algebra_trace (l0:mgd_la ring,l1:mgd_la ring)
           (laurent_qexpand (k:A ring) p) u` THEN
  SUBGOAL_THEN `(tr:mgd_la) IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN ASM_SMT_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l0:mgd_la ring`; `l1:mgd_la ring`; `p:num`; `z:A`;
    `W:mgd_la->mgd_la`; `u:mgd_la`]
   LAURENT_QEXPAND_TRACE_SUM_QTWIST_EXTRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`;
    `ring_mul (laurent_field (k:A ring)) tr (laurent_theta k (modular_jq k))`;
    `i:int`] LAURENT_COEFF_QEXPAND_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `laurent_qexpand (k:A ring) p
     (ring_mul (laurent_field k) tr (laurent_theta k (modular_jq k))) =
    ring_add (laurent_field k)
     (ring_mul (laurent_field k)
       (ring_sum (laurent_field k) {b | b < p}
         (\b. laurent_qtwist k (ring_pow k z b) u))
       (laurent_qexpand k p (laurent_theta k (modular_jq k))))
     (laurent_qexpand k p
       (ring_mul (laurent_field k) ((W:mgd_la->mgd_la) u)
          (laurent_theta k (modular_jq k))))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_ADD_RDISTRIB THEN
    ASM_SIMP_TAC[RING_SUM; LAURENT_QEXPAND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_mul (laurent_field (k:A ring))
       (ring_sum (laurent_field k) {b | b < p}
         (\b. laurent_qtwist k (ring_pow k z b) (u:mgd_la)))
       (laurent_qexpand k p (laurent_theta k (modular_jq k)))`;
    `laurent_qexpand (k:A ring) p
       (ring_mul (laurent_field k) ((W:mgd_la->mgd_la) u)
          (laurent_theta k (modular_jq k)))`;
    `&p * i:int`] LAURENT_COEFF_ADD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUM; LAURENT_QEXPAND];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`;
    `ring_mul (laurent_field (k:A ring)) ((W:mgd_la->mgd_la) u)
       (laurent_theta k (modular_jq k))`;
    `i:int`] LAURENT_COEFF_QEXPAND_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV) [INT_MUL_SYM] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:A ring)) f (laurent_theta k (modular_jq k)) =
    ring_mul (laurent_field k) (laurent_const k (ring_of_num k p))
     (ring_mul (laurent_field k) u
       (laurent_qexpand k p (laurent_theta k (modular_jq k))))`
  SUBST1_TAC THENL
   [UNDISCH_THEN `ring_mul (laurent_field (k:A ring)) u w = f`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN
    MP_TAC(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (CONJUNCT1(MATCH_MP LAURENT_CONST (ASSUME `field (k:A ring)`))))) THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_OF_NUM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[RING_MUL_SYM; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(si:mgd_la->mgd_la) f IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    aconv (rhs(concl th))
     `ring_mul (laurent_field (k:A ring)) ((W:mgd_la->mgd_la) u)
        (laurent_theta k (modular_jq k))`)) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_SUM_QTWIST_MUL_QEXPAND;
               LAURENT_COEFF_CONST_MUL_FIELD; LAURENT_QEXPAND;
               RING_OF_NUM; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence of X_1(M) at a prime l not dividing M.           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "mgd_la";;
remove_type_abbrev "mgd_lb";;
the_interface := mg_diff_hecke_saved_interface;;
type_invention_error := mg_diff_hecke_saved_tie;;
