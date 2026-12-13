(* ========================================================================= *)
(* Local fields, the rings R_w of finite extensions of Q_p. For a complete   *)
(* DVR r                                                                     *)
(* with finite residue field r/m, a uniformizer t, and a field extension l   *)
(* of K = fraction_ring r with a basis of n elements, n nonzero in K, let    *)
(* O_l be the integral closure of r in l, which is the unit ball of the      *)
(* absolute value of l (COMPLETE_DVR_ABSOLUTE_VALUE_EXTENSION of             *)
(* FLT/localfield_absval.ml). O_l is a complete                              *)
(* DVR (COMPLETE_DVR_INTEGRAL_CLOSURE of FLT/dvrextension.ml),               *)
(* and with M its maximal                                                    *)
(* ideal, e the ramification index and f the residue degree, (t) O_l = M^e,  *)
(* |O_l/M| = |r/m|^f and e f = n                                             *)
(* (COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA), and the same holds  *)
(* relatively for a tower l1 -> l2                                           *)
(* (COMPLETE_DVR_INTEGRAL_CLOSURE_RELATIVE_RAMIFICATION_INERTIA). Sections 1 *)
(* and 2 have the                                                            *)
(* absolute and relative identities, section 3 conjugates                    *)
(* (INTEGRAL_ELEMENT_AUTOMORPHISM), and                                      *)
(* section 4 the case r = Z_p (PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA), *)
(* where roots of unity of order prime to p are determined by their residues *)
(* (PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_RESIDUE, from                      *)
(* ROOTS_OF_UNITY_EQ_MOD_IDEAL of Library/ringtheory.ml).                    *)
(* ========================================================================= *)

needs "FLT/localfield_absval.ml";;
needs "FLT/localfield.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/ideal_norm.ml";;

(* ------------------------------------------------------------------------- *)
(* The identity e f = n. O_l is free of rank n over r                        *)
(* (COMPLETE_DVR_INTEGRAL_CLOSURE), so |O_l/(t)| = |r/m|^n by                *)
(* FREE_BASIS_QUOTIENT_RING_PRINCIPAL of Library/ring_det.ml and             *)
(* FREE_BASIS_HAS_SIZE. The ideal (t) of the DVR O_l is a power of M         *)
(* (DEDEKIND_LOCAL_IDEAL_MAXIMAL_POW), with exponent the ramification index  *)
(* e, since M contracts to m (DVR_INTEGRAL_EXTENSION_RAMIFICATION of         *)
(* FLT/localfield_absval.ml). Then |O_l/M^e| = |O_l/M|^e                     *)
(* (IDEAL_NORM_IDEAL_POW) and |O_l/M| = |r/m|^f                              *)
(* (RESIDUE_DEGREE_QUOTIENT_RING, CARD_EXTENSION_DEGREE), and |r/m| > 1      *)
(* gives n = e f.                                                            *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA = prove
 (`!r (l:B ring) h n b m t.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        t IN ring_carrier r /\ ideal_generated r {t} = m /\
        field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n b /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?M e f.
              maximal_ideal
               (subring_generated l
                 {x | integral_element (r,l)
                       (h o ring_fractionate r {a:A | ring_regular r a}) x})
               M /\
              adically_complete
               (subring_generated l
                 {x | integral_element (r,l)
                       (h o ring_fractionate r {a | ring_regular r a}) x})
               M /\
              e = ramification_index
                   (r,subring_generated l
                       {x | integral_element (r,l)
                             (h o ring_fractionate r {a | ring_regular r a})
                             x})
                   (h o ring_fractionate r {a | ring_regular r a}) M /\
              f = residue_degree
                   (r,subring_generated l
                       {x | integral_element (r,l)
                             (h o ring_fractionate r {a | ring_regular r a})
                             x})
                   (h o ring_fractionate r {a | ring_regular r a}) M /\
              0 < e /\ 0 < f /\
              ideal_generated
               (subring_generated l
                 {x | integral_element (r,l)
                       (h o ring_fractionate r {a | ring_regular r a}) x})
               {h(ring_fractionate r {a | ring_regular r a} t)} =
              ideal_pow
               (subring_generated l
                 {x | integral_element (r,l)
                       (h o ring_fractionate r {a | ring_regular r a}) x})
               M e /\
              FINITE(ring_carrier
                      (quotient_ring
                        (subring_generated l
                          {x | integral_element (r,l)
                                (h o ring_fractionate r
                                       {a | ring_regular r a}) x})
                        M)) /\
              CARD(ring_carrier
                    (quotient_ring
                      (subring_generated l
                        {x | integral_element (r,l)
                              (h o ring_fractionate r
                                     {a | ring_regular r a}) x})
                      M)) =
              CARD(ring_carrier(quotient_ring r m)) EXP f /\
              e * f = n`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `j = ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC
   `ic = {x | integral_element (r:A ring,l) ((h:(A#A->bool)->B) o j) x}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_domain(r:A ring) /\ local_ring r /\ ~field r /\
    prime_ideal r m /\ ~(m = {ring_0 r}) /\
    field_of_fractions (r,fraction_ring r) (j:A->A#A->bool)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[DVR_IMP_DEDEKIND]; DISCH_TAC] THEN
    EXPAND_TAC "j" THEN
    ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; MAXIMAL_IMP_PRIME_IDEAL;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
    ASM_SMT_TAC[DVR; MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `b:num->B`; `m:A->bool`] COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_TAC `w:num->B`) (X_CHOOSE_THEN `M:B->bool` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `M:B->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `finite_extension (fraction_ring r,l) (h:(A#A->bool)->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[finite_extension] THEN
    EXISTS_TAC `IMAGE (b:num->B) {i | i < n}` THEN
    MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                   `l:B ring`; `n:num`; `b:num->B`] FREE_BASIS_FIELD) THEN
    ASM_SIMP_TAC[ring_basis; ring_spanning; FINITE_IMAGE; FINITE_NUMSEG_LT;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    ASM_SMT_TAC[field_of_fractions];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`]
    INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(r:A ring,l) ((h:(A#A->bool)->B) o j)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    EXPAND_TAC "j" THEN REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    IMAGE ((h:(A#A->bool)->B) o j) (ring_carrier(r:A ring)) SUBSET ic`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(r:A ring,subring_generated l ic)
      ((h:(A#A->bool)->B) o j) /\
    integral_extension (r:A ring,subring_generated l ic)
      ((h:(A#A->bool)->B) o j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_INTO_SUBRING; integral_extension;
                 RING_HOMOMORPHISM_INTO_SUBRING;
                 INTEGRAL_ELEMENT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                 `fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                 `(h:(A#A->bool)->B) o (j:A->A#A->bool)`;
                 `j:A->A#A->bool`; `I:B->B`;
                 `h:(A#A->bool)->B`; `m:A->bool`; `M:B->bool`]
    DVR_INTEGRAL_EXTENSION_RAMIFICATION) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; o_THM; I_THM] THEN
  ABBREV_TAC
   `e = ramification_index (r:A ring,subring_generated l ic)
          ((h:(A#A->bool)->B) o j) M` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(M = {ring_0(subring_generated l (ic:B->bool))})`
  ASSUME_TAC THENL [ASM_SMT_TAC[DVR; MAXIMAL_IDEAL_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN m /\ ~(t = ring_0 r)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(m = {ring_0 r:A})` THEN
    SUBST1_TAC(SYM(ASSUME `ideal_generated r {t:A} = m`)) THEN
    REWRITE_TAC[IDEAL_GENERATED_EQ_0; IN_IDEAL_GENERATED_SELF] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:(A#A->bool)->B)(j(t:A)) IN ring_carrier(subring_generated l ic) /\
    ~(h(j t) = ring_0(subring_generated l ic)) /\ h(j t) IN M`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      UNDISCH_TAC
       `IMAGE ((h:(A#A->bool)->B) o j) (ring_carrier(r:A ring)) SUBSET ic` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                     `(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `t:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[o_THM];
      MP_TAC(ASSUME `(t:A) IN m`) THEN
      ONCE_REWRITE_TAC[SYM(ASSUME
       `{a | a IN ring_carrier r /\
             (h:(A#A->bool)->B)((j:A->A#A->bool) a) IN M} = m`)] THEN
      SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                 `(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `n:num`;
                 `w:num->B`; `t:A`] FREE_BASIS_QUOTIENT_RING_PRINCIPAL) THEN
  ASM_SIMP_TAC[o_THM; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`g:(A->bool)->(B->bool)`; `quotient_ring r (m:A->bool)`;
                 `quotient_ring (subring_generated l ic)
                    (ideal_generated (subring_generated l ic)
                      {(h:(A#A->bool)->B)(j(t:A))})`;
                 `n:num`;
                 `ring_coset (subring_generated l ic)
                   (ideal_generated (subring_generated l ic)
                     {(h:(A#A->bool)->B)(j(t:A))}) o (w:num->B)`]
    FREE_BASIS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ideal_generated (subring_generated l ic) {(h:(A#A->bool)->B)(j(t:A))} =
    ideal_pow (subring_generated l ic) M e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (ic:B->bool)`; `M:B->bool`;
                   `ideal_generated (subring_generated l ic)
                     {(h:(A#A->bool)->B)(j(t:A))}`]
      DEDEKIND_LOCAL_IDEAL_MAXIMAL_POW) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; RING_IDEAL_IDEAL_GENERATED;
                 IDEAL_GENERATED_EQ_0] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num`
     (fun th -> SUBST1_TAC th THEN ASSUME_TAC th)) THEN
    AP_TERM_TAC THEN EXPAND_TAC "e" THEN
    REWRITE_TAC[ramification_index; o_THM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                   `(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `{t:A}`]
      IDEAL_GENERATED_IMAGE_IDEAL_GENERATED) THEN
    ASM_SIMP_TAC[SING_SUBSET; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 IMAGE_CLAUSES; o_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (ic:B->bool)`; `M:B->bool`;
                   `M:B->bool`; `k:num`] IDEAL_VALUATION_IDEAL_POW) THEN
    MP_TAC(ISPECL [`subring_generated l (ic:B->bool)`; `M:B->bool`;
                   `M:B->bool`] IDEAL_VALUATION_PRIME) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL;
                 MAXIMAL_IMP_RING_IDEAL] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (subring_generated l ic) (M:B->bool)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_QUOTIENT_RING_MONO THEN
    EXISTS_TAC `ideal_generated (subring_generated l ic)
                 {(h:(A#A->bool)->B)(j(t:A))}` THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; MAXIMAL_IMP_RING_IDEAL];
      ASM_SMT_TAC[HAS_SIZE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = residue_degree (r:A ring,subring_generated l ic)
          ((h:(A#A->bool)->B) o j) M` THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring (subring_generated l ic) (M:B->bool))) =
    CARD(ring_carrier(quotient_ring r (m:A->bool))) EXP f`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                   `(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `M:B->bool`]
      RESIDUE_DEGREE_QUOTIENT_RING) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; MAXIMAL_IMP_RING_IDEAL;
                 o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `g':(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CARD_EXTENSION_DEGREE THEN
    ASM_REWRITE_TAC[field_extension] THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < CARD(ring_carrier(quotient_ring r (m:A->bool)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ideal_norm] THEN MATCH_MP_TAC IDEAL_NORM_GT_1 THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * f = (n:num)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (ic:B->bool)`; `M:B->bool`; `e:num`]
      IDEAL_NORM_IDEAL_POW) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_RING_IDEAL; ideal_norm] THEN
    STRIP_TAC THEN
    UNDISCH_TAC
     `ring_carrier
       (quotient_ring (subring_generated l ic)
         (ideal_generated (subring_generated l ic)
           {(h:(A#A->bool)->B)(j(t:A))})) HAS_SIZE
      CARD(ring_carrier(quotient_ring r (m:A->bool))) EXP n` THEN
    ASM_REWRITE_TAC[HAS_SIZE; EXP_EXP; EQ_EXP] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 < q ==> ~(q = 0) /\ ~(q = 1)`; MULT_SYM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `f:num`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(ring_of_num (fraction_ring r) n =
        ring_0 (fraction_ring(r:A ring)))` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_0];
    ALL_TAC] THEN
  REWRITE_TAC[LT_NZ] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `e * f = (n:num)` THEN ASM_REWRITE_TAC[MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Towers. For field extensions l1 -> l2 over K along g, g maps O_l1 into    *)
(* O_l2, which is integral over O_l1, so M_2 contracts to M_1                *)
(* (MAXIMAL_IDEAL_INTEGRAL_EXTENSION). With e and f the ramification index   *)
(* and residue degree of O_l1 -> O_l2, the towers (RAMIFICATION_INDEX_TOWER, *)
(* RESIDUE_DEGREE_TOWER of ANT/relative_split.ml) and section 1 for l1 and   *)
(* l2 give M_1 O_l2 = M_2^e, |O_l2/M_2| = |O_l1/M_1|^f and n_2 = n_1 e f     *)
(* (COMPLETE_DVR_INTEGRAL_CLOSURE_RELATIVE_RAMIFICATION_INERTIA).            *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_DVR_INTEGRAL_CLOSURE_RELATIVE_RAMIFICATION_INERTIA = prove
 (`!r (l1:B ring) (l2:C ring) h g n1 b1 n2 b2 m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\
        field_extension(fraction_ring r,l1) h /\
        free_basis (fraction_ring r,l1) h n1 b1 /\
        ~(ring_of_num (fraction_ring r) n1 = ring_0 (fraction_ring r)) /\
        field_extension(l1,l2) g /\
        free_basis (fraction_ring r,l2) (g o h) n2 b2 /\
        ~(ring_of_num (fraction_ring r) n2 = ring_0 (fraction_ring r))
        ==> ?M1 M2 e f.
              maximal_ideal
               (subring_generated l1
                 {x | integral_element (r,l1)
                       (h o ring_fractionate r {a:A | ring_regular r a}) x})
               M1 /\
              maximal_ideal
               (subring_generated l2
                 {x | integral_element (r,l2)
                       ((g o h) o ring_fractionate r {a | ring_regular r a})
                       x})
               M2 /\
              (!x. integral_element (r,l1)
                    (h o ring_fractionate r {a | ring_regular r a}) x
                   ==> integral_element (r,l2)
                        ((g o h) o ring_fractionate r {a | ring_regular r a})
                        (g x)) /\
              0 < e /\ 0 < f /\
              ideal_generated
               (subring_generated l2
                 {x | integral_element (r,l2)
                       ((g o h) o ring_fractionate r {a | ring_regular r a})
                       x})
               (IMAGE g M1) =
              ideal_pow
               (subring_generated l2
                 {x | integral_element (r,l2)
                       ((g o h) o ring_fractionate r {a | ring_regular r a})
                       x})
               M2 e /\
              CARD(ring_carrier
                    (quotient_ring
                      (subring_generated l2
                        {x | integral_element (r,l2)
                              ((g o h) o
                               ring_fractionate r {a | ring_regular r a}) x})
                      M2)) =
              CARD(ring_carrier
                    (quotient_ring
                      (subring_generated l1
                        {x | integral_element (r,l1)
                              (h o ring_fractionate r {a | ring_regular r a})
                              x})
                      M1)) EXP f /\
              n2 = n1 * (e * f)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `j = ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC
   `ic1 = {x | integral_element (r:A ring,l1)
                 ((h:(A#A->bool)->B) o j) x}` THEN
  ABBREV_TAC
   `ic2 = {x | integral_element (r:A ring,l2)
                 (((g:B->C) o (h:(A#A->bool)->B)) o j) x}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN_REWRITE_RULE I [DVR] (ASSUME `DVR(r:A ring)`)) THEN
    REWRITE_TAC[PID; principal_ideal] THEN
    ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l1:B ring`; `h:(A#A->bool)->B`; `n1:num`;
                 `b1:num->B`; `m:A->bool`; `t:A`]
    COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA) THEN
  MP_TAC(ISPECL [`r:A ring`; `l2:C ring`;
                 `(g:B->C) o (h:(A#A->bool)->B)`; `n2:num`;
                 `b2:num->C`; `m:A->bool`; `t:A`]
    COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA) THEN
  MP_TAC(ISPECL [`r:A ring`; `l2:C ring`;
                 `(g:B->C) o (h:(A#A->bool)->B)`; `n2:num`;
                 `b2:num->C`; `m:A->bool`] COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
  MP_TAC(ISPECL [`r:A ring`; `l1:B ring`; `h:(A#A->bool)->B`; `n1:num`;
                 `b1:num->B`; `m:A->bool`] COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
  SUBGOAL_THEN
   `field_extension(fraction_ring r,l2) ((g:B->C) o (h:(A#A->bool)->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN
    EXISTS_TAC `l1:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(X_CHOOSE_THEN `M2:C->bool` (X_CHOOSE_THEN `e2:num`
    (X_CHOOSE_THEN `f2:num` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `e1:num`
    (X_CHOOSE_THEN `f1:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_monomorphism(r:A ring,l1) ((h:(A#A->bool)->B) o j) /\
    ring_monomorphism(r:A ring,l2) (((g:B->C) o (h:(A#A->bool)->B)) o j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    EXPAND_TAC "j" THEN REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r:A ring,l1) ((h:(A#A->bool)->B) o j) /\
    ring_homomorphism(r:A ring,l2) (((g:B->C) o (h:(A#A->bool)->B)) o j) /\
    ring_monomorphism(l1,l2) (g:B->C) /\ ring_homomorphism(l1,l2) g`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 FIELD_EXTENSION_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ic1:B->bool) subring_of l1 /\
    IMAGE ((h:(A#A->bool)->B) o j) (ring_carrier(r:A ring)) SUBSET ic1 /\
    (ic2:C->bool) subring_of l2 /\
    IMAGE (((g:B->C) o (h:(A#A->bool)->B)) o j) (ring_carrier(r:A ring))
    SUBSET ic2`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ic1"; "ic2"] THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. integral_element (r:A ring,l1) ((h:(A#A->bool)->B) o j) x
        ==> integral_element (r:A ring,l2)
             (((g:B->C) o (h:(A#A->bool)->B)) o j) (g x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `l1:B ring`; `r:A ring`; `l2:C ring`;
                   `(h:(A#A->bool)->B) o (j:A->A#A->bool)`;
                   `((g:B->C) o (h:(A#A->bool)->B)) o (j:A->A#A->bool)`;
                   `I:A->A`; `g:B->C`; `x:B`]
      INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[I_THM; o_THM] THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated l1 ic1,subring_generated l2 ic2)
      (g:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_FROM_SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MAP_EVERY EXPAND_TAC ["ic1"; "ic2"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_extension (subring_generated l1 ic1,subring_generated l2 ic2)
     (g:B->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[integral_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    X_GEN_TAC `z:C` THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subring_generated l2 (ic2:C->bool)`;
                   `subring_generated l1 (ic1:B->bool)`;
                   `subring_generated l2 (ic2:C->bool)`;
                   `((g:B->C) o (h:(A#A->bool)->B)) o (j:A->A#A->bool)`;
                   `g:B->C`;
                   `(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `I:C->C`; `z:C`]
      INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING; o_THM; I_THM;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 INTEGRAL_ELEMENT_SUBRING_GENERATED] THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID] THEN
    UNDISCH_TAC `(z:C) IN ic2` THEN EXPAND_TAC "ic2" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r:A ring,subring_generated l1 ic1)
      ((h:(A#A->bool)->B) o j) /\
    ring_monomorphism(r:A ring,subring_generated l1 ic1)
      ((h:(A#A->bool)->B) o j) /\
    integral_extension (r:A ring,subring_generated l1 ic1)
      ((h:(A#A->bool)->B) o j)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_INTO_SUBRING; integral_extension;
                 RING_HOMOMORPHISM_INTO_SUBRING;
                 INTEGRAL_ELEMENT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic1" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier(subring_generated l1 ic1) /\ (g:B->C) y IN M2} =
    M1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l1 (ic1:B->bool)`;
                   `subring_generated l2 (ic2:C->bool)`; `g:B->C`;
                   `M2:C->bool`] MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
    MP_TAC(GEN_REWRITE_RULE I [DVR]
     (ASSUME `DVR(subring_generated l1 (ic1:B->bool))`)) THEN
    REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(r:A ring) /\ (h:(A#A->bool)->B)(j a) IN M1} = m`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subring_generated l1 (ic1:B->bool)`;
                   `(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `M1:B->bool`]
      MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; o_THM] THEN DISCH_TAC THEN
    MP_TAC(GEN_REWRITE_RULE I [DVR] (ASSUME `DVR(r:A ring)`)) THEN
    REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(r:A ring) /\
         (g:B->C)((h:(A#A->bool)->B)(j a)) IN M2} = m`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME
     `{a | a IN ring_carrier(r:A ring) /\ (h:(A#A->bool)->B)(j a) IN M1} =
      m`)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `a:A` THEN
    ASM_CASES_TAC `(a:A) IN ring_carrier r` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(h:(A#A->bool)->B)(j(a:A)) IN ring_carrier(subring_generated l1 ic1)`
    MP_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      UNDISCH_TAC
       `IMAGE ((h:(A#A->bool)->B) o j) (ring_carrier(r:A ring)) SUBSET ic1` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN ASM_SIMP_TAC[];
      UNDISCH_TAC
       `{y | y IN ring_carrier(subring_generated l1 ic1) /\
             (g:B->C) y IN M2} = M1` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(m = {ring_0 r:A}) /\
    ~(M2 = {ring_0(subring_generated l2 (ic2:C->bool))}) /\
    ~(M1 = {ring_0(subring_generated l1 (ic1:B->bool))})`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; MAXIMAL_IDEAL_0]; ALL_TAC] THEN
  ABBREV_TAC
   `e = ramification_index
         (subring_generated l1 ic1,subring_generated l2 ic2) (g:B->C) M2` THEN
  ABBREV_TAC
   `f = residue_degree
         (subring_generated l1 ic1,subring_generated l2 ic2) (g:B->C) M2` THEN
  SUBGOAL_THEN `e2 = e * (e1:num) /\ f2 = f * (f1:num)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `subring_generated l1 (ic1:B->bool)`;
                     `subring_generated l2 (ic2:C->bool)`;
                     `(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `g:B->C`;
                     `M2:C->bool`] RAMIFICATION_INDEX_TOWER) THEN
      ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; o_THM];
      MP_TAC(ISPECL [`r:A ring`; `subring_generated l1 (ic1:B->bool)`;
                     `subring_generated l2 (ic2:C->bool)`;
                     `(h:(A#A->bool)->B) o (j:A->A#A->bool)`; `g:B->C`;
                     `M2:C->bool`] RESIDUE_DEGREE_TOWER) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM]]
    THEN REWRITE_TAC[o_ASSOC] THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      let l = lhs(concl th) in is_var l && mem (fst(dest_var l))
       ["e1"; "e2"; "f1"; "f2"]))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let l,r = dest_eq(concl th) in is_var l &&
    let c = fst(strip_comb r) in is_const c &&
    mem (fst(dest_const c)) ["ramification_index"; "residue_degree"]))) THEN
  SUBGOAL_THEN
   `M1 SUBSET ring_carrier(subring_generated l1 (ic1:B->bool)) /\
    IMAGE (g:B->C) M1 SUBSET ring_carrier(subring_generated l2 ic2)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`g:B->C`; `subring_generated l1 (ic1:B->bool)`;
                   `subring_generated l2 (ic2:C->bool)`]
      RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (subring_generated l2 ic2) (IMAGE (g:B->C) M1) =
    ideal_pow (subring_generated l2 ic2) M2 e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l2 (ic2:C->bool)`; `M2:C->bool`;
                   `ideal_generated (subring_generated l2 ic2)
                     (IMAGE (g:B->C) M1)`]
      DEDEKIND_LOCAL_IDEAL_MAXIMAL_POW) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; RING_IDEAL_IDEAL_GENERATED] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
      SUBGOAL_THEN
       `?y:B. y IN M1 /\ ~(y = ring_0(subring_generated l1 ic1))`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(MATCH_MP IN_RING_IDEAL_0 (MATCH_MP MAXIMAL_IMP_RING_IDEAL
         (ASSUME `maximal_ideal (subring_generated l1 ic1) (M1:B->bool)`)))
        THEN UNDISCH_TAC
         `~(M1 = {ring_0(subring_generated l1 (ic1:B->bool))})` THEN
        SET_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(g:B->C) y IN
        ideal_generated (subring_generated l2 ic2) (IMAGE g M1)`
      MP_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC[] THEN
        ASM SET_TAC[];
        ASM_REWRITE_TAC[IN_SING]] THEN
      MP_TAC(ISPECL [`subring_generated l1 (ic1:B->bool)`;
                     `subring_generated l2 (ic2:C->bool)`; `g:B->C`; `y:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `k:num`
       (fun th -> SUBST1_TAC th THEN ASSUME_TAC th))] THEN
    AP_TERM_TAC THEN EXPAND_TAC "e" THEN
    REWRITE_TAC[ramification_index] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated l2 (ic2:C->bool)`; `M2:C->bool`;
                   `M2:C->bool`; `k:num`] IDEAL_VALUATION_IDEAL_POW) THEN
    MP_TAC(ISPECL [`subring_generated l2 (ic2:C->bool)`; `M2:C->bool`;
                   `M2:C->bool`] IDEAL_VALUATION_PRIME) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL;
                 MAXIMAL_IMP_RING_IDEAL] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring (subring_generated l2 ic2) (M2:C->bool))) =
    CARD(ring_carrier(quotient_ring (subring_generated l1 ic1) (M1:B->bool)))
    EXP f`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXP_EXP] THEN REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`M1:B->bool`; `M2:C->bool`; `e:num`; `f:num`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `e2:num`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhs(concl th) = `f2:num`)) THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
    check (fun th -> rhs(concl th) = v))) [`n1:num`; `n2:num`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LT_MULT]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXP_EXP] THEN REWRITE_TAC[MULT_AC]);;

(* ------------------------------------------------------------------------- *)
(* Conjugates. Integrality is preserved by homomorphisms compatible with the *)
(* structure maps (INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN), so an            *)
(* automorphism s of l fixing the image of r, and its inverse, map integral  *)
(* elements to integral elements (INTEGRAL_ELEMENT_AUTOMORPHISM).            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_AUTOMORPHISM = prove
 (`!(r:A ring) (l:B ring) f s x.
        ring_homomorphism(r,l) f /\ ring_automorphism l s /\
        (!a. a IN ring_carrier r ==> s(f a) = f a) /\ x IN ring_carrier l
        ==> (integral_element (r,l) f (s x) <=> integral_element (r,l) f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `s':B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `!(g:B->B) y. ring_homomorphism(l,l) g /\
                 (!a. a IN ring_carrier r ==> g((f:A->B) a) = f a) /\
                 integral_element (r,l) f y
                 ==> integral_element (r,l) f (g y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `r:A ring`; `l:B ring`;
                   `f:A->B`; `f:A->B`; `I:A->A`; `g:B->B`; `y:B`]
      INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[I_THM] THEN REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `x = (s':B->B)(s x)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:A->B) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:B->B)((f:A->B) a) = f a`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THENL
     [ASM_SIMP_TAC[]; ASM_MESON_TAC[]];
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The case of Z_p. With r = Z_p, m = (p), t = p and |Z_p/(p)| = p           *)
(* (INTEGER_ADIC_COMPLETION of FLT/localfield.ml), and n nonzero in Q_p      *)
(* since Q_p has characteristic 0, every finite extension of Q_p with a      *)
(* basis of n elements has (p) O_w = M^e, |O_w/M| = p^f and e f = n          *)
(* (PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA). Every maximal ideal M of   *)
(* the integral closure contracts to (p), so it contains the integer k       *)
(* exactly when p divides k, and the k-th roots of unity are determined by   *)
(* their residues modulo M when p does not divide k                          *)
(* (PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_RESIDUE, from                      *)
(* ROOTS_OF_UNITY_EQ_MOD_IDEAL of Library/ringtheory.ml).                    *)
(* ------------------------------------------------------------------------- *)

let PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA = prove
 (`!p (l:B ring) h n b.
        prime p /\ field_extension(padic_number_field p,l) h /\
        free_basis (padic_number_field p,l) h n b
        ==> DVR(subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       (h o padic_integer_inclusion p) x}) /\
            ?M e f.
              maximal_ideal
               (subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       (h o padic_integer_inclusion p) x}) M /\
              adically_complete
               (subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       (h o padic_integer_inclusion p) x}) M /\
              e = ramification_index
                   (padic_integer_ring p,
                    subring_generated l
                     {x | integral_element (padic_integer_ring p,l)
                           (h o padic_integer_inclusion p) x})
                   (h o padic_integer_inclusion p) M /\
              f = residue_degree
                   (padic_integer_ring p,
                    subring_generated l
                     {x | integral_element (padic_integer_ring p,l)
                           (h o padic_integer_inclusion p) x})
                   (h o padic_integer_inclusion p) M /\
              0 < e /\ 0 < f /\
              ideal_generated
               (subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       (h o padic_integer_inclusion p) x})
               {h(padic_integer_inclusion p (padic_integer_map p (&p)))} =
              ideal_pow
               (subring_generated l
                 {x | integral_element (padic_integer_ring p,l)
                       (h o padic_integer_inclusion p) x}) M e /\
              FINITE(ring_carrier
                      (quotient_ring
                        (subring_generated l
                          {x | integral_element (padic_integer_ring p,l)
                                (h o padic_integer_inclusion p) x}) M)) /\
              CARD(ring_carrier
                    (quotient_ring
                      (subring_generated l
                        {x | integral_element (padic_integer_ring p,l)
                              (h o padic_integer_inclusion p) x}) M)) =
              p EXP f /\
              e * f = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_1 l:B` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [free_basis]) THEN
    REWRITE_TAC[RING_1; LT; EMPTY_GSPEC; RING_SUM_CLAUSES] THEN
    ASM_MESON_TAC[field_extension; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(padic_number_field p) = 0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_RING_CHAR] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `ring_char(padic_integer_ring p)` THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THENL
     [EXISTS_TAC `padic_integer_map p`; EXISTS_TAC `padic_integer_inclusion p`]
    THEN ASM_REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                         RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (padic_integer_ring p)
     (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}))) /\
    CARD(ring_carrier(quotient_ring (padic_integer_ring p)
     (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}))) =
    p`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`quotient_ring (padic_integer_ring p)
        (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`;
      `integer_mod_ring p`] ISOMORPHIC_RING_CARD) THEN
    MP_TAC(ISPECL
     [`quotient_ring (padic_integer_ring p)
        (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`;
      `integer_mod_ring p`] ISOMORPHIC_RING_FINITENESS) THEN
    ASM_SIMP_TAC[FINITE_INTEGER_MOD_RING; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `l:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `n:num`; `b:num->B`;
                 `ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}`;
                 `padic_integer_map p (&p)`]
    COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA) THEN
  MP_TAC(ISPECL [`padic_integer_ring p`; `l:B ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->B`;
                 `n:num`; `b:num->B`;
                 `ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}`]
    COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
  REWRITE_TAC[GSYM padic_number_field; GSYM padic_integer_inclusion] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
  SUBGOAL_THEN
   `padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p)`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
    SIMP_TAC[]]);;

let PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_RESIDUE = prove
 (`!p (l:B ring) h M k x y.
        prime p /\ field_extension(padic_number_field p,l) h /\
        maximal_ideal
         (subring_generated l
           {x | integral_element (padic_integer_ring p,l)
                 (h o padic_integer_inclusion p) x}) M /\
        ~(p divides k) /\
        integral_element (padic_integer_ring p,l)
         (h o padic_integer_inclusion p) x /\
        integral_element (padic_integer_ring p,l)
         (h o padic_integer_inclusion p) y /\
        ring_pow l x k = ring_1 l /\ ring_pow l y k = ring_1 l /\
        ring_sub l x y IN M
        ==> x = y`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `ic = {x | integral_element (padic_integer_ring p,l)
               ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
                padic_integer_inclusion p) x}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INTEGER_ADIC_COMPLETION) THEN
  SUBGOAL_THEN
   `ring_monomorphism(padic_integer_ring p,l)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field p` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    REWRITE_TAC[padic_integer_inclusion; padic_number_field;
                RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    IMAGE ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET ic`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring p,subring_generated l ic)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p) /\
    integral_extension (padic_integer_ring p,subring_generated l ic)
     ((h:((num->int->bool)#(num->int->bool)->bool)->B) o
      padic_integer_inclusion p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[integral_extension; RING_HOMOMORPHISM_INTO_SUBRING;
                 INTEGRAL_ELEMENT_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(padic_integer_ring p) /\
         (h:((num->int->bool)#(num->int->bool)->bool)->B)
          (padic_integer_inclusion p a) IN M} =
    ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `subring_generated l (ic:B->bool)`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->B) o
                    padic_integer_inclusion p`;
                   `M:B->bool`] MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; o_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPEC `padic_integer_ring p` DVR) THEN
    ASM_REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated l (ic:B->bool)`; `M:B->bool`; `k:num`;
                 `x:B`; `y:B`] ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_POW_SUBRING_GENERATED;
               RING_SUB_SUBRING_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
               CONJUNCT2 SUBRING_GENERATED; MAXIMAL_IMP_RING_IDEAL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
    ASM_SMT_TAC[field_extension; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC;
    EXPAND_TAC "ic" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    EXPAND_TAC "ic" THEN ASM_REWRITE_TAC[IN_ELIM_THM]] THEN
  SUBGOAL_THEN
   `ring_of_num l k =
    (h:((num->int->bool)#(num->int->bool)->bool)->B)
     (padic_integer_inclusion p (ring_of_num (padic_integer_ring p) k))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`padic_integer_ring p`; `l:B ring`;
                   `(h:((num->int->bool)#(num->int->bool)->bool)->B) o
                    padic_integer_inclusion p`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  UNDISCH_TAC `~(p divides (k:num))` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})) =
    p`
  (SUBST1_TAC o SYM) THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_CHAR) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CHAR];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `quotient_ring (padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`;
    `ring_coset (padic_integer_ring p)
      (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})`]
   RING_HOMOMORPHISM_RING_OF_NUM) THEN
  SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED] THEN
  SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_GENERATED; RING_OF_NUM] THEN
  SUBST1_TAC(SYM(ASSUME
   `{a | a IN ring_carrier (padic_integer_ring p) /\
         (h:((num->int->bool)#(num->int->bool)->bool)->B)
          (padic_integer_inclusion p a) IN M} =
    ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}`)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM]);;
