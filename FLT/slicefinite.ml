(* ========================================================================= *)
(* Finiteness of the scalar slice ring over a power series ring in three     *)
(* variables (R6c sec. 5.4): the map scalar_slice_wmap from powser_ring r    *)
(* (1..3) to scalar_slice_ring r s xi y (sending the variables to y 6,       *)
(* y 2 - y 4 and y 3 - y 5) as a ring homomorphism, its values on variables  *)
(* and constants, the slice ring local and noetherian, every power series    *)
(* congruent, modulo the slice relations, the nonunits of r and the three    *)
(* images, to an r-combination of 1, y 1, y 2, y 3, y 1 y 2 and y 1 y 3, and *)
(* finiteness by complete Nakayama with the Krull intersection theorem;      *)
(* then, for several slices, scalar_slices_ring (from slicedomain.ml) is a   *)
(* finite algebra over a power series ring in enough variables.              *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 12 theorems of this file are kept.   *)

needs "FLT/scalarslice.ml";;
needs "FLT/slicedomain.ml";;

(* ------------------------------------------------------------------------- *)
(* Several slices (R6c sec. 5.4). A quotient of a power series ring over a   *)
(* complete local noetherian ring with finite residue field by a proper      *)
(* ideal is local, noetherian and complete with finite residue field; the    *)
(* substitution map from a power series ring into such a quotient is a ring  *)
(* homomorphism; and scalar_slices_ring is a finite algebra over a power     *)
(* series ring in m variables once m bounds three variables per slice plus   *)
(* the unused variables.                                                     *)
(* ------------------------------------------------------------------------- *)

let POWSER_QUOTIENT_LOCAL_NOETHERIAN = prove
 (`!(r:A ring) (s:V->bool) (j0:((V->num)->A)->bool).
     local_ring r /\ noetherian_ring r /\ FINITE s /\
     ring_ideal (powser_ring r s) j0 /\ ~(ring_1 (powser_ring r s) IN j0)
     ==> local_ring(quotient_ring (powser_ring r s) j0) /\
         noetherian_ring(quotient_ring (powser_ring r s) j0)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
     `j0:((V->num)->A)->bool`]
      RING_EPIMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
      [TAUT `a /\ b ==> c <=> a ==> b ==> c`] LOCAL_RING_EPIMORPHIC_IMAGE)) THEN
    ASM_SIMP_TAC[LOCAL_POWSER_RING; TRIVIAL_QUOTIENT_RING] THEN
    ASM_REWRITE_TAC[PROPER_IDEAL_ALT] THEN ASM_MESON_TAC[RING_1];
    ASM_SIMP_TAC[NOETHERIAN_QUOTIENT_RING; NOETHERIAN_POWSER_RING]]);;

let RING_NONUNIT_QUOTIENT_LOCAL = prove
 (`!(P:B ring) (j0:B->bool) (p:B).
     local_ring P /\ ring_ideal P j0 /\ ~(ring_1 P IN j0) /\
     p IN ring_carrier P /\ ~ring_unit P p
     ==> ~ring_unit (quotient_ring P j0) (ring_coset P j0 p)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~ring_unit (P:B ring) p` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_LIFT_JACOBSON_RADICAL THEN
  EXISTS_TAC `j0:B->bool` THEN
  ASM_SIMP_TAC[JACOBSON_RADICAL_LOCAL_RING; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier P` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(ring_1 (P:B ring) IN j0)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_1 (P:B ring) = ring_mul P x (ring_inv P x)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_RINV]; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_INV]);;

let POWSER_RING_NONUNITS_COMPLETE = prove
 (`!(r:A ring) (s:V->bool) (t:num->bool) (u:num->(V->num)->A).
     local_ring r /\
     adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
     FINITE s /\
     (!i. i IN t
          ==> u i IN ring_carrier(powser_ring r s) /\
              u i monomial_1 = ring_0 r)
     ==> ring_ideal (powser_ring r s)
           {p | p IN ring_carrier(powser_ring r s) /\
                ~ring_unit (powser_ring r s) p} /\
         adically_complete (powser_ring r s)
           {p | p IN ring_carrier(powser_ring r s) /\
                ~ring_unit (powser_ring r s) p} /\
         (!i. i IN t
              ==> u i IN {p | p IN ring_carrier(powser_ring r s) /\
                              ~ring_unit (powser_ring r s) p})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_IMP_NONTRIVIAL_RING) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
    ASM_SIMP_TAC[LOCAL_POWSER_RING];
    MATCH_MP_TAC ADICALLY_COMPLETE_POWSER_RING_LOCAL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; RING_UNIT_POWSER_RING] THEN
    ASM_SIMP_TAC[RING_UNIT_0]]);;

let POWSER_QUOTIENT_COMPLETE_LOCAL = prove
 (`!(r:A ring) (s:V->bool) (j0:((V->num)->A)->bool).
     local_ring r /\ noetherian_ring r /\
     adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
     FINITE(ring_carrier(quotient_ring r
       {a | a IN ring_carrier r /\ ~ring_unit r a})) /\
     FINITE s /\ ring_ideal (powser_ring r s) j0 /\
     ~(ring_1 (powser_ring r s) IN j0)
     ==> local_ring(quotient_ring (powser_ring r s) j0) /\
         noetherian_ring(quotient_ring (powser_ring r s) j0) /\
         maximal_ideal (quotient_ring (powser_ring r s) j0)
           {x | x IN ring_carrier(quotient_ring (powser_ring r s) j0) /\
                ~ring_unit (quotient_ring (powser_ring r s) j0) x} /\
         adically_complete (quotient_ring (powser_ring r s) j0)
           {x | x IN ring_carrier(quotient_ring (powser_ring r s) j0) /\
                ~ring_unit (quotient_ring (powser_ring r s) j0) x} /\
         FINITE(ring_carrier(quotient_ring (quotient_ring (powser_ring r s) j0)
           {x | x IN ring_carrier(quotient_ring (powser_ring r s) j0) /\
                ~ring_unit (quotient_ring (powser_ring r s) j0) x}))`,
  let ra74_quotmax = prove
   (`!(r:A ring) (s:V->bool) (j0:((V->num)->A)->bool).
       local_ring r /\ noetherian_ring r /\
       adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
       FINITE s /\ ring_ideal (powser_ring r s) j0 /\
       ~(ring_1 (powser_ring r s) IN j0)
       ==> maximal_ideal (quotient_ring (powser_ring r s) j0)
             {x | x IN ring_carrier(quotient_ring (powser_ring r s) j0) /\
                  ~ring_unit (quotient_ring (powser_ring r s) j0) x} /\
           adically_complete (quotient_ring (powser_ring r s) j0)
             {x | x IN ring_carrier(quotient_ring (powser_ring r s) j0) /\
                  ~ring_unit (quotient_ring (powser_ring r s) j0) x}`,
    let AEI = prove
     (`!(r:A ring) (s:B ring) f j.
          noetherian_ring r /\ ring_ideal r j /\ adically_complete r j /\
          ring_epimorphism(r,s) f
          ==> adically_complete s (ideal_generated s (IMAGE f j))`,
      MESON_TAC[ADICALLY_COMPLETE_FINITE_ALGEBRA; FINITE_ALGEBRA_EPIMORPHISM])
        in
    let ACQ = prove
     (`!(r:A ring) j m.
          noetherian_ring r /\ ring_ideal r m /\ adically_complete r m /\
          ring_ideal r j
          ==> adically_complete (quotient_ring r j)
                (ideal_generated (quotient_ring r j) (IMAGE (ring_coset r j)
                  m))`,
      MESON_TAC[AEI; RING_EPIMORPHISM_RING_COSET]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `j0:((V->num)->A)->bool`]
      POWSER_QUOTIENT_LOCAL_NOETHERIAN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [LOCAL_RING_IDEAL_NONUNITS] o
      check (fun th -> concl th =
        `local_ring (quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0)`))
          THEN
    ASM_REWRITE_TAC[MAXIMAL_IDEAL_NONUNITS] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `{}:num->bool`;
                   `\i:num. ring_0(powser_ring (r:A ring) (s:V->bool))`]
                     POWSER_RING_NONUNITS_COMPLETE) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
      `j0:((V->num)->A)->bool`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(powser_ring (r:A ring) (s:V->bool))
          ==> ring_coset (powser_ring r s) j0 p IN
              ring_carrier(quotient_ring (powser_ring r s) j0)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
       FORALL_IN_IMAGE]) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
      `j0:((V->num)->A)->bool`;
      `{p | p IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
            ~ring_unit (powser_ring r s) p}`] ACQ) THEN
    ASM_REWRITE_TAC[NOETHERIAN_POWSER_RING] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `p:(V->num)->A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_NONUNIT_QUOTIENT_LOCAL THEN
        ASM_SIMP_TAC[LOCAL_POWSER_RING];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:((V->num)->A)->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        UNDISCH_TAC
         `x IN ring_carrier(quotient_ring (powser_ring (r:A ring) (s:V->bool))
           j0)` THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `p:(V->num)->A` STRIP_ASSUME_TAC) THEN
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `p:(V->num)->A` THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC
         `~ring_unit (quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0) x`
           THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `powser_ring (r:A ring) (s:V->bool)` THEN
          ASM_REWRITE_TAC[]]]) in
  let ra75_resfin = prove
   (`!(r:A ring) (s:V->bool) (j0:((V->num)->A)->bool).
       local_ring r /\ noetherian_ring r /\ FINITE s /\
       ring_ideal (powser_ring r s) j0 /\ ~(ring_1 (powser_ring r s) IN j0) /\
       FINITE(ring_carrier(quotient_ring r
         {a | a IN ring_carrier r /\ ~ring_unit r a}))
       ==> FINITE(ring_carrier(quotient_ring (quotient_ring (powser_ring r s)
         j0)
             {x | x IN ring_carrier(quotient_ring (powser_ring r s) j0) /\
                  ~ring_unit (quotient_ring (powser_ring r s) j0) x}))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `r:A ring` LOCAL_IMP_NONTRIVIAL_RING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `j0:((V->num)->A)->bool`]
      POWSER_QUOTIENT_LOCAL_NOETHERIAN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `local_ring(powser_ring (r:A ring) (s:V->bool))` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[LOCAL_POWSER_RING]; ALL_TAC] THEN
    SUBGOAL_THEN `!c:A. poly_const (r:A ring) c (monomial_1:V->num) = c`
    ASSUME_TAC THENL [REWRITE_TAC[poly_const]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a:A. a IN ring_carrier r
            ==> poly_const r a IN ring_carrier(powser_ring r (s:V->bool))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:V->bool`] RING_HOMOMORPHISM_POWSER_CONST)
       THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(powser_ring (r:A ring) (s:V->bool))
          ==> p monomial_1 IN ring_carrier r`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:V->bool`]
        RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                   `j0:((V->num)->A)->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!p. p IN ring_carrier(powser_ring (r:A ring) (s:V->bool))
          ==> ring_coset (powser_ring r s) j0 p IN
              ring_carrier(quotient_ring (powser_ring r s) j0)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_homomorphism; SUBSET;
        FORALL_IN_IMAGE]) THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPEC `quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0`
      LOCAL_RING_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ABBREV_TAC
     `mB = {x | x IN ring_carrier(quotient_ring (powser_ring (r:A ring)
                                      (s:V->bool)) j0) /\
                ~ring_unit (quotient_ring (powser_ring r s) j0) x}` THEN
    SUBGOAL_THEN
     `!q. q IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
          ~ring_unit r (q monomial_1)
          ==> ring_coset (powser_ring r s) j0 q IN mB`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "mB" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_NONUNIT_QUOTIENT_LOCAL THEN
      ASM_REWRITE_TAC[RING_UNIT_POWSER_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0`;
                   `mB:(((V->num)->A)->bool)->bool`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `quotient_ring (quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0)
        mB`;
      `{a | a IN ring_carrier r /\ ~ring_unit (r:A ring) a}`;
      `ring_coset (quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0) mB o
       ring_coset (powser_ring r s) j0 o poly_const r`]
     QUOTIENT_RING_UNIVERSAL_EPIMORPHISM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ring_epimorphism] THEN
        MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0`
            THEN
          ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `powser_ring (r:A ring) (s:V->bool)` THEN
          ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
          DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
          REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
          DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
        MP_TAC(ISPECL [`quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0`;
                       `mB:(((V->num)->A)->bool)->bool`] QUOTIENT_RING_CARRIER)
                         THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                       `j0:((V->num)->A)->bool`] QUOTIENT_RING_CARRIER) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
        X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
        REWRITE_TAC[IN_IMAGE; o_THM] THEN
        EXISTS_TAC `(p:(V->num)->A) monomial_1` THEN ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0`;
                       `mB:(((V->num)->A)->bool)->bool`;
                       `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0 p`;
                       `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0
                          (poly_const r ((p:(V->num)->A) monomial_1))`]
          RING_COSET_EQ) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
                       `quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0`;
                       `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0`]
          RING_HOMOMORPHISM_SUB) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`p:(V->num)->A`;
          `poly_const r ((p:(V->num)->A) monomial_1):(V->num)->A`]) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
        MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`; `r:A ring`;
                       `\p:(V->num)->A. p monomial_1`] RING_HOMOMORPHISM_SUB)
                         THEN
        REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM] THEN
        DISCH_THEN(MP_TAC o SPECL [`p:(V->num)->A`;
          `poly_const r ((p:(V->num)->A) monomial_1):(V->num)->A`]) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC[RING_SUB_REFL; RING_UNIT_0];
        ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS];
        REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
        X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0`;
                       `mB:(((V->num)->A)->bool)->bool`] RING_KERNEL_RING_COSET)
                         THEN
        ASM_REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC
          `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0 (poly_const r a)`)
            THEN
        MATCH_MP_TAC(TAUT `q /\ c ==> ((c /\ p <=> q) ==> p)`) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN(CHOOSE_THEN (MP_TAC o CONJUNCT1)) THEN
      REWRITE_TAC[ring_epimorphism] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]]) in
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[POWSER_QUOTIENT_LOCAL_NOETHERIAN;
    ra74_quotmax; ra75_resfin]);;

let RING_HOMOMORPHISM_POWSER_SUBST_QUOTIENT = prove
 (`!(r:A ring) (s:V->bool) (t:num->bool) (I:((V->num)->A)->bool)
    (u:num->(V->num)->A).
     local_ring r /\
     adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
     FINITE s /\ FINITE t /\ ring_ideal (powser_ring r s) I /\
     (!i. i IN t
          ==> u i IN ring_carrier(powser_ring r s) /\ u i monomial_1 = ring_0 r)
     ==> ring_homomorphism(powser_ring r t,quotient_ring (powser_ring r s) I)
          (ring_coset (powser_ring r s) I o
           powser_extend (r,powser_ring r s)
             {p | p IN ring_carrier(powser_ring r s) /\
                  ~ring_unit (powser_ring r s) p}
             (poly_const r) u)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `powser_ring (r:A ring) (s:V->bool)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_POWSER_EXTEND THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST;
               ADICALLY_COMPLETE_POWSER_RING_LOCAL;
               GSYM LOCAL_RING_IDEAL_NONUNITS; LOCAL_POWSER_RING] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_IMP_NONTRIVIAL_RING) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_UNIT_POWSER_RING; RING_UNIT_0]);;

let SCALAR_SLICES_FINITE = prove
 (`!(r:A ring) (s:V->bool) (k:X->bool) (xi:X->A) (y:X->num->V) m.
     local_ring r /\ noetherian_ring r /\
     adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
     ring_unit r (ring_of_num r 2) /\ FINITE k /\ FINITE s /\
     (!a i. a IN k /\ i IN 1..6 ==> y a i IN s) /\
     (!a. a IN k
          ==> xi a IN ring_carrier r /\
              ~ring_unit r (ring_sub r (ring_1 r) (xi a))) /\
     3 * CARD k +
     CARD {z | z IN s /\ ~(?a i. a IN k /\ i IN 1..6 /\ z = y a i)} <= m
     ==> ?hp. finite_algebra
                (powser_ring r {i | i < m},scalar_slices_ring r s k xi y) hp`,
  let ra72_psub = prove
   (`!(r:A ring) (s:V->bool) p q.
       poly_sub r p q = ring_sub (powser_ring r s) p q`,
    REWRITE_TAC[ring_sub; POWSER_RING; poly_sub; poly_add; poly_neg; FUN_EQ_THM]
      THEN
    REWRITE_TAC[GSYM ring_sub]) in
  let ra72_trunc = prove
   (`!(r:A ring) (s:V->bool) (j:((V->num)->A)->bool) n p.
       FINITE s /\ ring_ideal (powser_ring r s) j /\
       ideal_pow (powser_ring r s)
         (ideal_generated (powser_ring r s) (IMAGE (poly_var r) s)) n SUBSET j
           /\
       p IN ring_carrier(powser_ring r s)
       ==> ring_sub (powser_ring r s) p
             (\m. if monomial_deg m < n then p m else ring_0 r) IN j`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!m. (p:(V->num)->A) m IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(p:(V->num)->A) IN ring_carrier(powser_ring r (s:V->bool))`
       THEN
      SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries]; ALL_TAC] THEN
    SUBGOAL_THEN `(\m. if monomial_deg m < n then (p:(V->num)->A) m else ring_0
      r)
                  IN ring_carrier(powser_ring r (s:V->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:V->bool`]
       POLY_CARRIER_SUBRING_OF_POWSER_RING) THEN
      REWRITE_TAC[subring_of; SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1)
        THEN
      ASM_SIMP_TAC[POWSER_TRUNCATION_POLY]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_SIMP_TAC[POWSER_RING_IDEAL_GENERATED_VARS] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `{ring_0 (r:A ring)}`; `n:num`]
      IDEAL_POW_POWSER_RING) THEN
    ASM_REWRITE_TAC[RING_IDEAL_0; IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB] THEN
    REWRITE_TAC[GSYM(ISPECL [`r:A ring`; `s:V->bool`] ra72_psub)] THEN
    REWRITE_TAC[poly_sub] THEN X_GEN_TAC `m:V->num` THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_REFL] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      SUBGOAL_THEN `n - monomial_deg (m:V->num) = 0` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[ideal_pow; RING_SUB; RING_0]]) in
  let ra72_cube =
    let RAID = prove
     (`!(R:B ring) x1 x2 x3 x4 x5 x6 c.
        x1 IN ring_carrier R /\
        x2 IN ring_carrier R /\
        x3 IN ring_carrier R /\
        x4 IN ring_carrier R /\
        x5 IN ring_carrier R /\
        x6 IN ring_carrier R /\
        c IN ring_carrier R
        ==> ring_pow R x1 3 = ring_mul (R:B ring) (x1) (ring_sub (R:B ring)
          (ring_add (R:B ring) (ring_sub (R:B ring) (ring_add (R:B ring)
          (ring_mul (R:B ring) (x1) (x1)) (ring_mul (R:B ring) (x2) (x3)))
          (c:B)) (c:B)) (ring_sub (R:B ring) (ring_add (R:B ring) (ring_mul (R:B
          ring) (x3) (ring_sub (R:B ring) (x2) (x4))) (ring_mul (R:B ring) (x1)
          (x6))) (ring_sub (R:B ring) (ring_mul (R:B ring) (x1) (x6)) (ring_mul
          (R:B ring) (x3) (x4))))) /\
        ring_pow R x2 3 = ring_add (R:B ring) (ring_mul (R:B ring) (x2)
          (ring_sub (R:B ring) (ring_sub (R:B ring) (ring_mul (R:B ring) (x2)
          (ring_sub (R:B ring) (x2) (x4))) (ring_mul (R:B ring) (x1) (ring_sub
          (R:B ring) (x3) (x5)))) (ring_sub (R:B ring) (ring_mul (R:B ring) (x1)
          (x5)) (ring_mul (R:B ring) (x2) (x4))))) (ring_mul (R:B ring) (x1)
          (ring_sub (R:B ring) (ring_add (R:B ring) (ring_mul (R:B ring) (x3)
          (ring_sub (R:B ring) (x2) (x4))) (ring_mul (R:B ring) (x1) (x6)))
          (ring_sub (R:B ring) (ring_mul (R:B ring) (x1) (x6)) (ring_mul (R:B
          ring) (x3) (x4))))) /\
        ring_pow R x3 3 = ring_mul (R:B ring) (x3) (ring_sub (R:B ring)
          (ring_add (R:B ring) (ring_mul (R:B ring) (x3) (ring_sub (R:B ring)
          (x3) (x5))) (ring_mul (R:B ring) (x2) (x6))) (ring_sub (R:B ring)
          (ring_mul (R:B ring) (x2) (x6)) (ring_mul (R:B ring) (x3) (x5)))) /\
        ring_pow R x4 3 = ring_sub (R:B ring) (ring_add (R:B ring) (ring_mul
          (R:B ring) (x2) (ring_sub (R:B ring) (ring_sub (R:B ring) (ring_mul
          (R:B ring) (x2) (ring_sub (R:B ring) (x2) (x4))) (ring_mul (R:B ring)
          (x1) (ring_sub (R:B ring) (x3) (x5)))) (ring_sub (R:B ring) (ring_mul
          (R:B ring) (x1) (x5)) (ring_mul (R:B ring) (x2) (x4))))) (ring_mul
          (R:B ring) (x1) (ring_sub (R:B ring) (ring_add (R:B ring) (ring_mul
          (R:B ring) (x3) (ring_sub (R:B ring) (x2) (x4))) (ring_mul (R:B ring)
          (x1) (x6))) (ring_sub (R:B ring) (ring_mul (R:B ring) (x1) (x6))
          (ring_mul (R:B ring) (x3) (x4)))))) (ring_mul (R:B ring) (ring_add
          (R:B ring) (ring_add (R:B ring) (ring_mul (R:B ring) (x2) (x2))
          (ring_mul (R:B ring) (x2) (x4))) (ring_mul (R:B ring) (x4) (x4)))
          (ring_sub (R:B ring) (x2) (x4))) /\
        ring_pow R x5 3 = ring_mul (R:B ring) (x5) (ring_sub (R:B ring)
          (ring_sub (R:B ring) (ring_mul (R:B ring) (x2) (x6)) (ring_sub (R:B
          ring) (ring_mul (R:B ring) (x2) (x6)) (ring_mul (R:B ring) (x3)
          (x5)))) (ring_mul (R:B ring) (x5) (ring_sub (R:B ring) (x3) (x5)))) /\
        ring_pow R x6 3 = ring_mul (R:B ring) (ring_mul (R:B ring) (x6) (x6))
          (x6)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN RING_TAC) in
    prove
   (`!(r:A ring) (s:V->bool) (xi:A) (y:num->V) (j:((V->num)->A)->bool).
       ring_ideal (powser_ring r s) j /\
       (!i. i IN 1..6 ==> y i IN s) /\
       slice_relations r xi y SUBSET j /\
       poly_var r (y 6) IN j /\
       poly_sub r (poly_var r (y 2)) (poly_var r (y 4)) IN j /\
       poly_sub r (poly_var r (y 3)) (poly_var r (y 5)) IN j /\
       poly_const r (ring_pow r (ring_div r (ring_sub r (ring_1 r) xi)
                                    (ring_of_num r 2)) 2) IN j
       ==> !i. i IN 1..6
               ==> ring_pow (powser_ring r s) (poly_var r (y i)) 3 IN j`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[slice_relations; INSERT_SUBSET; EMPTY_SUBSET] THEN
    SUBGOAL_THEN
     `poly_mul (r:A ring) = ring_mul (powser_ring r (s:V->bool)) /\
      poly_add r = ring_add (powser_ring r s) /\
      (!p q. poly_sub r p q = ring_sub (powser_ring r s) p q)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[POWSER_RING; ring_sub; poly_sub; poly_add; poly_neg;
                  FUN_EQ_THM] THEN REWRITE_TAC[GSYM ring_sub];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!i. i IN 1..6 ==> poly_var (r:A ring) ((y:num->V) i) IN
                   ring_carrier(powser_ring r (s:V->bool))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[POWSER_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:(V->num)->A. x IN j ==> x IN ring_carrier(powser_ring r s)`
    ASSUME_TAC THENL [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC]
      THEN
    SUBGOAL_THEN
     `(!x y. x IN j /\ y IN j ==> ring_add (powser_ring (r:A ring) (s:V->bool))
       x y IN j) /\
      (!x y. x IN j /\ y IN j ==> ring_sub (powser_ring r s) x y IN j) /\
      (!x y. x IN ring_carrier (powser_ring r s) /\ y IN j
             ==> ring_mul (powser_ring r s) x y IN j)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_RING_IDEAL_ADD; IN_RING_IDEAL_SUB; IN_RING_IDEAL_LMUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_var (r:A ring) ((y:num->V) 1) IN ring_carrier(powser_ring r
       (s:V->bool)) /\
      poly_var r (y 2) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 3) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 4) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 5) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 6) IN ring_carrier(powser_ring r s) /\
      poly_const (r:A ring) (ring_pow r (ring_div r (ring_sub r (ring_1 r)
        (xi:A)) (ring_of_num r 2)) 2) IN ring_carrier(powser_ring r s)`
        STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[POWSER_VAR; IN_NUMSEG; ARITH];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
       `poly_var (r:A ring) ((y:num->V) 1)`; `poly_var (r:A ring) ((y:num->V)
         2)`;
       `poly_var (r:A ring) ((y:num->V) 3)`; `poly_var (r:A ring) ((y:num->V)
         4)`;
       `poly_var (r:A ring) ((y:num->V) 5)`; `poly_var (r:A ring) ((y:num->V)
         6)`;
       `(poly_const (r:A ring) (ring_pow r (ring_div r (ring_sub r (ring_1 r)
         (xi:A)) (ring_of_num r 2)) 2)):(V->num)->A`] RAID) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_NUMSEG] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6`
     MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN REPEAT
        CONJ_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN REPEAT
        CONJ_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      REPEAT CONJ_TAC])) in
  let ra72_allcube = prove
   (`!(r:A ring) (s:V->bool) (k:X->bool) (xi:X->A) (y:X->num->V)
      (j:((V->num)->A)->bool).
       ring_ideal (powser_ring r s) j /\
       (!a i. a IN k /\ i IN 1..6 ==> y a i IN s) /\
       (!a. a IN k
            ==> slice_relations r (xi a) (y a) SUBSET j /\
                poly_var r (y a 6) IN j /\
                poly_sub r (poly_var r (y a 2)) (poly_var r (y a 4)) IN j /\
                poly_sub r (poly_var r (y a 3)) (poly_var r (y a 5)) IN j /\
                poly_const r (ring_pow r (ring_div r (ring_sub r (ring_1 r) (xi
                  a))
                                             (ring_of_num r 2)) 2) IN j) /\
       (!z. z IN s /\ ~(?a i. a IN k /\ i IN 1..6 /\ z = y a i)
            ==> poly_var r z IN j)
       ==> !z. z IN s ==> ring_pow (powser_ring r s) (poly_var r z) 3 IN j`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    ASM_CASES_TAC `?a i. a IN k /\ i IN 1..6 /\ z = (y:X->num->V) a i` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `a:X` (X_CHOOSE_THEN `i:num`
        STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:X` o check (fun th -> can (find_term
        ((=) `slice_relations:A ring->A->(num->V)->((V->num)->A)->bool`))
        (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `(xi:X->A) a`; `(y:X->num->V) a`;
                     `j:((V->num)->A)->bool`] ra72_cube) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[ARITH_RULE `3 = SUC 2`] THEN REWRITE_TAC[ring_pow] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[RING_POW; POWSER_VAR]
        THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
  let ra72_varpow = prove
   (`!(r:A ring) (s:V->bool) (j:((V->num)->A)->bool).
       noetherian_ring r /\ FINITE s /\ ring_ideal (powser_ring r s) j /\
       (!z. z IN s ==> ring_pow (powser_ring r s) (poly_var r z) 3 IN j)
       ==> ?n. ideal_pow (powser_ring r s)
                 (ideal_generated (powser_ring r s) (IMAGE (poly_var r) s)) n
               SUBSET j`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`powser_ring (r:A ring) (s:V->bool)`;
      `j:((V->num)->A)->bool`]
      NOETHERIAN_RING_RADICAL_POW_SUBSET) THEN
    ASM_SIMP_TAC[NOETHERIAN_POWSER_RING] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC(SET_RULE `(a:((V->num)->A)->bool) SUBSET b ==> b SUBSET c ==> a
      SUBSET c`) THEN
    MATCH_MP_TAC IDEAL_POW_MONO THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RADICAL; SUBSET; FORALL_IN_IMAGE; radical;
      IN_ELIM_THM;
                 POWSER_VAR] THEN
    X_GEN_TAC `z:V` THEN DISCH_TAC THEN EXISTS_TAC `3` THEN
    ASM_SIMP_TAC[ARITH_EQ]) in
  let ra73_hpnonunit = prove
   (`!(r:A ring) (s:V->bool) (t:num->bool) (j0:((V->num)->A)->bool)
      (u:num->(V->num)->A) (a:(num->num)->A).
       local_ring r /\
       adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
       FINITE s /\ FINITE t /\ ring_ideal (powser_ring r s) j0 /\
       ~(ring_1 (powser_ring r s) IN j0) /\
       (!i. i IN t
            ==> u i IN ring_carrier(powser_ring r s) /\
                u i monomial_1 = ring_0 r) /\
       a IN ring_carrier(powser_ring r t) /\ ~ring_unit (powser_ring r t) a
       ==> ~ring_unit (quotient_ring (powser_ring r s) j0)
            ((ring_coset (powser_ring r s) j0 o
              powser_extend (r,powser_ring r s)
                {p | p IN ring_carrier(powser_ring r s) /\
                     ~ring_unit (powser_ring r s) p}
                (poly_const r) u) a)`,
    let IDL = prove
     (`!(R:B ring) j q c.
         ring_ideal R j /\ q IN ring_carrier R /\ c IN ring_carrier R /\
         ring_sub R q c IN j /\ c IN j ==> q IN j`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `q:B = ring_add R (ring_sub R q c) c` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add (R:B ring) (ring_sub R q c) c = q`];
        ASM_SIMP_TAC[IN_RING_IDEAL_ADD]]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_IMP_NONTRIVIAL_RING) THEN
    SUBGOAL_THEN `local_ring(powser_ring (r:A ring) (s:V->bool))` ASSUME_TAC
    THENL [ASM_SIMP_TAC[LOCAL_POWSER_RING]; ALL_TAC] THEN
    ABBREV_TAC `NP = {p | p IN ring_carrier(powser_ring (r:A ring) (s:V->bool))
      /\
                          ~ring_unit (powser_ring r s) p}` THEN
    SUBGOAL_THEN
     `ring_ideal (powser_ring (r:A ring) (s:V->bool)) NP /\
      adically_complete (powser_ring r s) NP /\
      (!v. v IN t ==> (u:num->(V->num)->A) v IN NP)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "NP" THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC ADICALLY_COMPLETE_POWSER_RING_LOCAL THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM; RING_UNIT_POWSER_RING] THEN
        ASM_SIMP_TAC[RING_UNIT_0]];
      ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN MATCH_MP_TAC RING_NONUNIT_QUOTIENT_LOCAL THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) (s:V->bool)`;
       `NP:((V->num)->A)->bool`; `poly_const (r:A ring):A->(V->num)->A`;
       `t:num->bool`; `u:num->(V->num)->A`; `a:(num->num)->A`]
       POWSER_EXTEND_SUB_CONSTANT) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `powser_extend (r:A ring,powser_ring r (s:V->bool))
       (NP:((V->num)->A)->bool)
        (poly_const r) (u:num->(V->num)->A) (a:(num->num)->A)
      IN ring_carrier(powser_ring (r:A ring) (s:V->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `powser_ring (r:A ring) (s:V->bool)`;
       `NP:((V->num)->A)->bool`; `poly_const (r:A ring):A->(V->num)->A`;
       `t:num->bool`; `u:num->(V->num)->A`] RING_HOMOMORPHISM_POWSER_EXTEND)
         THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:(num->num)->A) monomial_1 IN ring_carrier r /\
                  ~ring_unit r (a monomial_1)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(a:(num->num)->A) IN ring_carrier (powser_ring (r:A ring)
         t)`
        THEN REWRITE_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries] THEN
        MESON_TAC[];
        UNDISCH_TAC `~ring_unit (powser_ring (r:A ring) t) (a:(num->num)->A)`
        THEN ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `powser_extend (r:A ring,powser_ring r (s:V->bool))
       (NP:((V->num)->A)->bool)
        (poly_const r) (u:num->(V->num)->A) (a:(num->num)->A)
      IN NP`
    MP_TAC THENL
     [MATCH_MP_TAC IDL THEN
      EXISTS_TAC `powser_ring (r:A ring) (s:V->bool)` THEN
      EXISTS_TAC `poly_const (r:A ring) ((a:(num->num)->A) monomial_1):
                  (V->num)->A` THEN
      ASM_REWRITE_TAC[POWSER_CONST] THEN EXPAND_TAC "NP" THEN
      REWRITE_TAC[IN_ELIM_THM; POWSER_CONST; RING_UNIT_POWSER_RING] THEN
      REWRITE_TAC[poly_const] THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "NP" THEN SIMP_TAC[IN_ELIM_THM]]) in
  let ra73_sumcl = prove
   (`!(R:B ring) (W:B->bool) (k:K->bool) (f:K->B).
       ring_0 R IN W /\ (!x y. x IN W /\ y IN W ==> ring_add R x y IN W) /\
       FINITE k /\ (!m. m IN k ==> f m IN W) ==> ring_sum R k f IN W`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
    SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]) in
  let ra73_span = prove
   (`!(r:A ring) (s:V->bool) (t:num->bool) (j0:((V->num)->A)->bool)
      (u:num->(V->num)->A) (n:num) (q:(V->num)->A).
       local_ring r /\
       adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
       FINITE s /\ FINITE t /\ ring_ideal (powser_ring r s) j0 /\
       (!i. i IN t
            ==> u i IN ring_carrier(powser_ring r s) /\
                u i monomial_1 = ring_0 r) /\
       q IN ring_carrier(poly_ring r s) /\
       (!m. ~(q m = ring_0 r) ==> monomial_deg m < n)
       ==> ring_coset (powser_ring r s) j0 q IN
           module_span (powser_ring r t)
            (ring_additive_group (quotient_ring (powser_ring r s) j0),
             (\a x. ring_mul (quotient_ring (powser_ring r s) j0)
                     ((ring_coset (powser_ring r s) j0 o
                       powser_extend (r,powser_ring r s)
                         {p | p IN ring_carrier(powser_ring r s) /\
                              ~ring_unit (powser_ring r s) p}
                         (poly_const r) u) a) x))
            (IMAGE (\m. ring_product (quotient_ring (powser_ring r s) j0)
                          (monomial_vars m)
                          (\i. ring_pow (quotient_ring (powser_ring r s) j0)
                                (ring_coset (powser_ring r s) j0 (poly_var r i))
                                (m i)))
                   {m | monomial s m /\ monomial_deg m < n})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:num->bool`;
                   `u:num->(V->num)->A`] POWSER_RING_NONUNITS_COMPLETE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!m. (q:(V->num)->A) m IN ring_carrier r) /\
      FINITE {m | ~(q m = ring_0 r)} /\
      (!m. ~(monomial s m) ==> q m = ring_0 r)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(q:(V->num)->A) IN ring_carrier(poly_ring r s)` THEN
      REWRITE_TAC[RING_CARRIER_POLY_RING; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `B = quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0` THEN
    ABBREV_TAC
     `hp = ring_coset (powser_ring (r:A ring) (s:V->bool)) j0 o
           powser_extend (r,powser_ring r s)
             {p | p IN ring_carrier(powser_ring r s) /\
                  ~ring_unit (powser_ring r s) p}
             (poly_const r) (u:num->(V->num)->A)` THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:num->bool`;
                   `j0:((V->num)->A)->bool`; `u:num->(V->num)->A`]
                     RING_HOMOMORPHISM_POWSER_SUBST_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
    REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring (r:A ring) (s:V->bool),B)
        (ring_coset (powser_ring r s) j0)` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(poly_ring (r:A ring) (s:V->bool),B)
        (ring_coset (powser_ring r s) j0)` ASSUME_TAC THENL
     [MP_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ
        (CONJUNCT1(REWRITE_RULE[ring_monomorphism]
          (ISPECL [`r:A ring`; `s:V->bool`] RING_MONOMORPHISM_POLY_POWSER)))
        (ASSUME `ring_homomorphism(powser_ring (r:A ring) (s:V->bool),
                 (B:(((V->num)->A)->bool)ring))
                 (ring_coset (powser_ring r s) j0)`))) THEN
      REWRITE_TAC[o_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism((r:A ring),B)
        (ring_coset (powser_ring r (s:V->bool)) j0 o poly_const r)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `powser_ring (r:A ring) (s:V->bool)` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `B:(((V->num)->A)->bool)ring`; `s:V->bool`;
       `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0 o poly_const r`;
       `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0 o poly_var r`;
       `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0`;
       `q:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[poly_extend; o_THM] THEN
    MATCH_MP_TAC ra73_sumcl THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(el 4 (CONJUNCTS th)) THEN
      REWRITE_TAC[CONJUNCT1 th] THEN REWRITE_TAC[el 3 (CONJUNCTS th)]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `m:V->num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0
        (poly_const r ((q:(V->num)->A) m)) =
      (hp:((num->num)->A)->((V->num)->A)->bool)
        (poly_const r (q m):(num->num)->A)` SUBST1_TAC THENL
     [EXPAND_TAC "hp" THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC POWSER_EXTEND_CONST THEN
      EXISTS_TAC `t:num->bool` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o BETA_RULE) THEN
    ASM_REWRITE_TAC[POWSER_CONST] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP; RING_PRODUCT] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `m:V->num` THEN
    ASM_SMT_TAC[]) in
  let ra73_jgen = prove
   (`!(r:A ring) (s:V->bool) (t:num->bool) (j0:((V->num)->A)->bool)
      (u:num->(V->num)->A) (k:(V->num)->A).
       local_ring r /\
       adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
       FINITE s /\ FINITE t /\ ring_ideal (powser_ring r s) j0 /\
       (!i. i IN t
            ==> u i IN ring_carrier(powser_ring r s) /\
                u i monomial_1 = ring_0 r) /\
       k IN ideal_generated (powser_ring r s)
              (j0 UNION IMAGE u t UNION
               IMAGE (poly_const r) {a | a IN ring_carrier r /\ ~ring_unit r a})
       ==> ring_coset (powser_ring r s) j0 k IN
           ideal_generated (quotient_ring (powser_ring r s) j0)
            (IMAGE (ring_coset (powser_ring r s) j0 o
                    powser_extend (r,powser_ring r s)
                      {p | p IN ring_carrier(powser_ring r s) /\
                           ~ring_unit (powser_ring r s) p}
                      (poly_const r) u)
                   {a | a IN ring_carrier(powser_ring r t) /\
                        ~ring_unit (powser_ring r t) a})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:num->bool`;
                   `u:num->(V->num)->A`] POWSER_RING_NONUNITS_COMPLETE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_IMP_NONTRIVIAL_RING) THEN
    ABBREV_TAC `B = quotient_ring (powser_ring (r:A ring) (s:V->bool)) j0` THEN
    ABBREV_TAC
     `hp = ring_coset (powser_ring (r:A ring) (s:V->bool)) j0 o
           powser_extend (r,powser_ring r s)
             {p | p IN ring_carrier(powser_ring r s) /\
                  ~ring_unit (powser_ring r s) p}
             (poly_const r) (u:num->(V->num)->A)` THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:num->bool`;
                   `j0:((V->num)->A)->bool`; `u:num->(V->num)->A`]
                     RING_HOMOMORPHISM_POWSER_SUBST_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring (r:A ring) (s:V->bool),B)
        (ring_coset (powser_ring r s) j0)` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier(powser_ring (r:A ring) t) /\
          ~ring_unit (powser_ring r t) a
          ==> (hp:((num->num)->A)->((V->num)->A)->bool) a IN
              ideal_generated B
               (IMAGE hp {a | a IN ring_carrier(powser_ring r t) /\
                              ~ring_unit (powser_ring r t) a})`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
      UNDISCH_TAC `ring_homomorphism(powser_ring (r:A ring) t,B)
                     (hp:((num->num)->A)->((V->num)->A)->bool)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v:num. ~(monomial_1 = monomial_var v)` ASSUME_TAC THENL
     [REWRITE_TAC[monomial_1; monomial_var; FUN_EQ_THM] THEN
      X_GEN_TAC `v:num` THEN DISCH_THEN(MP_TAC o SPEC `v:num`) THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (powser_ring r s)
        (j0 UNION IMAGE u t UNION
         IMAGE (poly_const r) {a | a IN ring_carrier r /\ ~ring_unit r a})
      SUBSET {x | x IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
                  ring_coset (powser_ring r s) j0 x IN
                  ideal_generated B
                   (IMAGE (hp:((num->num)->A)->((V->num)->A)->bool)
                     {a | a IN ring_carrier(powser_ring r t) /\
                          ~ring_unit (powser_ring r t) a})}`
    MP_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [ALL_TAC;
        MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `B:(((V->num)->A)->bool)ring` THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; ETA_AX]] THEN
      REWRITE_TAC[UNION_SUBSET] THEN REPEAT CONJ_TAC THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THENL
       [X_GEN_TAC `x:(V->num)->A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(x:(V->num)->A) IN ring_carrier(powser_ring r s)`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
        SUBGOAL_THEN `ring_coset (powser_ring r s) j0 (x:(V->num)->A) =
                      ring_coset (powser_ring r s) j0 (ring_0 (powser_ring r
                        s))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_COSET_EQ; RING_0; RING_SUB_RZERO]; ALL_TAC] THEN
        MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
         `ring_homomorphism(powser_ring (r:A ring) (s:V->bool),
                            (B:(((V->num)->A)->bool)ring))
            (ring_coset (powser_ring r s) j0)`)) THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC IN_RING_IDEAL_0 THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
         `ring_coset (powser_ring r s) j0 ((u:num->(V->num)->A) i) =
          (hp:((num->num)->A)->((V->num)->A)->bool) (poly_var r i)`
        SUBST1_TAC THENL
         [EXPAND_TAC "hp" THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC POWSER_EXTEND_VAR THEN
          EXISTS_TAC `t:num->bool` THEN
          ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
        ASM_SIMP_TAC[POWSER_VAR; RING_UNIT_POWSER_RING] THEN
        ASM_REWRITE_TAC[poly_var; RING_UNIT_0];
        X_GEN_TAC `c:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[POWSER_CONST] THEN
        SUBGOAL_THEN
         `ring_coset (powser_ring r s) j0 (poly_const r c:(V->num)->A) =
          (hp:((num->num)->A)->((V->num)->A)->bool) (poly_const r c)`
        SUBST1_TAC THENL
         [EXPAND_TAC "hp" THEN REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC POWSER_EXTEND_CONST THEN
          EXISTS_TAC `t:num->bool` THEN
          ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[POWSER_CONST; RING_UNIT_POWSER_RING] THEN
        REWRITE_TAC[poly_const] THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]]) in
  let ra73_setmul = prove
   (`!(r:A ring) (s:V->bool) (t:num->bool) (j0:((V->num)->A)->bool)
      (u:num->(V->num)->A) (n:num).
       local_ring r /\
       adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
       FINITE s /\ FINITE t /\ ring_ideal (powser_ring r s) j0 /\
       (!i. i IN t
            ==> u i IN ring_carrier(powser_ring r s) /\
                u i monomial_1 = ring_0 r) /\
       ideal_pow (powser_ring r s)
         (ideal_generated (powser_ring r s) (IMAGE (poly_var r) s)) n SUBSET
       ideal_generated (powser_ring r s)
         (j0 UNION IMAGE u t UNION
          IMAGE (poly_const r) {a | a IN ring_carrier r /\ ~ring_unit r a})
       ==> group_setmul (ring_additive_group (quotient_ring (powser_ring r s)
         j0))
            (module_span (powser_ring r t)
            (ring_additive_group (quotient_ring (powser_ring r s) j0),
             (\a x. ring_mul (quotient_ring (powser_ring r s) j0)
                     ((ring_coset (powser_ring r s) j0 o
                       powser_extend (r,powser_ring r s)
                         {p | p IN ring_carrier(powser_ring r s) /\
                              ~ring_unit (powser_ring r s) p}
                         (poly_const r) u) a) x))
            (IMAGE (\m. ring_product (quotient_ring (powser_ring r s) j0)
                          (monomial_vars m)
                          (\i. ring_pow (quotient_ring (powser_ring r s) j0)
                                (ring_coset (powser_ring r s) j0 (poly_var r i))
                                (m i)))
                   {m | monomial s m /\ monomial_deg m < n}))
            (ideal_generated (quotient_ring (powser_ring r s) j0)
           (IMAGE (ring_coset (powser_ring r s) j0 o
                    powser_extend (r,powser_ring r s)
                      {p | p IN ring_carrier(powser_ring r s) /\
                           ~ring_unit (powser_ring r s) p}
                      (poly_const r) u)
                   {a | a IN ring_carrier(powser_ring r t) /\
                        ~ring_unit (powser_ring r t) a})) =
           ring_carrier(quotient_ring (powser_ring r s) j0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:num->bool`;
                   `j0:((V->num)->A)->bool`; `u:num->(V->num)->A`]
                     RING_HOMOMORPHISM_POWSER_SUBST_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
    REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(powser_ring (r:A ring) (s:V->bool),
                        quotient_ring (powser_ring r s) j0)
        (ring_coset (powser_ring r s) j0)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_setmul; RING_ADDITIVE_GROUP] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:((V->num)->A)->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_ADD THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_SPAN_SUBSET) THEN
        REWRITE_TAC[SUBSET; RING_ADDITIVE_GROUP] THEN ASM_SMT_TAC[];
        ASM_SMT_TAC[IDEAL_GENERATED_SUBSET; SUBSET]];
      DISCH_TAC] THEN
    SUBGOAL_THEN `?p. p IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
                      z = ring_coset (powser_ring r s) j0 p`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check
        (free_in `z:((V->num)->A)->bool` o concl)) THEN
      ASM_SIMP_TAC[QUOTIENT_RING] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        MESON_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `q = (\m. if monomial_deg m < n then (p:(V->num)->A) m
                         else ring_0 r)` THEN
    SUBGOAL_THEN `(q:(V->num)->A) IN ring_carrier(poly_ring r s)` ASSUME_TAC
      THENL
     [EXPAND_TAC "q" THEN MATCH_MP_TAC POWSER_TRUNCATION_POLY THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(q:(V->num)->A) IN ring_carrier(powser_ring r s)` ASSUME_TAC
    THENL
     [MP_TAC(CONJUNCT1(REWRITE_RULE[ring_monomorphism]
        (ISPECL [`r:A ring`; `s:V->bool`] RING_MONOMORPHISM_POLY_POWSER))) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`;
      `ideal_generated (powser_ring (r:A ring) (s:V->bool))
         ((j0:((V->num)->A)->bool) UNION IMAGE (u:num->(V->num)->A) t UNION
          IMAGE (poly_const r) {a | a IN ring_carrier r /\ ~ring_unit r a})`;
      `n:num`; `p:(V->num)->A`] ra72_trunc) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_TAC THEN
    EXISTS_TAC `ring_coset (powser_ring r s) j0 (q:(V->num)->A)` THEN
    EXISTS_TAC `ring_coset (powser_ring r s) j0
                  (ring_sub (powser_ring r s) p (q:(V->num)->A))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ra73_span THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "q" THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ra73_jgen THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_add (powser_ring r s) q
                      (ring_sub (powser_ring r s) p q) = (p:(V->num)->A)`
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add (R:B ring) q (ring_sub R p q) = p`];
        FIRST_ASSUM(fun th ->
          MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
        ASM_SIMP_TAC[RING_SUB]]]) in
  let ra73_powquot_finite = prove
   (`!(r:A ring) (s:V->bool) (t:num->bool) (j0:((V->num)->A)->bool)
      (u:num->(V->num)->A) (n:num).
       local_ring r /\ noetherian_ring r /\
       adically_complete r {a | a IN ring_carrier r /\ ~ring_unit r a} /\
       FINITE s /\ FINITE t /\ ring_ideal (powser_ring r s) j0 /\
       ~(ring_1 (powser_ring r s) IN j0) /\
       (!i. i IN t
            ==> u i IN ring_carrier(powser_ring r s) /\
                u i monomial_1 = ring_0 r) /\
       ideal_pow (powser_ring r s)
         (ideal_generated (powser_ring r s) (IMAGE (poly_var r) s)) n SUBSET
       ideal_generated (powser_ring r s)
         (j0 UNION IMAGE u t UNION
          IMAGE (poly_const r) {a | a IN ring_carrier r /\ ~ring_unit r a})
       ==> finite_algebra (powser_ring r t,quotient_ring (powser_ring r s) j0)
            (ring_coset (powser_ring r s) j0 o
             powser_extend (r,powser_ring r s)
               {p | p IN ring_carrier(powser_ring r s) /\
                    ~ring_unit (powser_ring r s) p}
               (poly_const r) u)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `j0:((V->num)->A)->bool`]
      POWSER_QUOTIENT_LOCAL_NOETHERIAN) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
        THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:num->bool`;
                   `j0:((V->num)->A)->bool`; `u:num->(V->num)->A`]
                     RING_HOMOMORPHISM_POWSER_SUBST_QUOTIENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `t:num->bool`;
                   `j0:((V->num)->A)->bool`; `u:num->(V->num)->A`; `n:num`]
      ra73_setmul) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[finite_algebra; algebra_module; finitely_generated_module]
      THEN
    EXISTS_TAC
     `IMAGE (\m. ring_product (quotient_ring (powser_ring (r:A ring)
                           (s:V->bool)) (j0:((V->num)->A)->bool))
                    (monomial_vars m)
                    (\i. ring_pow (quotient_ring (powser_ring r s) j0)
                           (ring_coset (powser_ring r s) j0 (poly_var r i))
                           (m i)))
             {m | monomial s m /\ monomial_deg (m:V->num) < n}` THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_MONOMIALS_DEG_LT] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP; RING_PRODUCT];
      ALL_TAC] THEN
    MATCH_MP_TAC MODULE_NAKAYAMA_COMPLETE THEN
    EXISTS_TAC
     `{a | a IN ring_carrier(powser_ring (r:A ring) (t:num->bool)) /\
            ~ring_unit (powser_ring r t) a}` THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN
     `ring_ideal (powser_ring (r:A ring) (t:num->bool))
        {a | a IN ring_carrier(powser_ring r t) /\
             ~ring_unit (powser_ring r t) a}` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
      ASM_SIMP_TAC[LOCAL_POWSER_RING];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
      REWRITE_TAC[algebra_module];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ADICALLY_COMPLETE_POWSER_RING_LOCAL THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP IDEAL_POW_ALGEBRA_MODULE
       (CONJ th (ASSUME `ring_ideal (powser_ring (r:A ring) (t:num->bool))
        {a | a IN ring_carrier(powser_ring r t) /\
             ~ring_unit (powser_ring r t) a}`)))) THEN
      REWRITE_TAC[algebra_module] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      MATCH_MP_TAC KRULL_INTERSECTION_RING_LOCAL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[proper_ideal; RING_IDEAL_IDEAL_GENERATED; PSUBSET;
                  IDEAL_GENERATED_SUBSET] THEN
      MATCH_MP_TAC(SET_RULE
       `!c:X. c IN k /\ ~(c IN j) /\ j SUBSET k ==> ~(j = k)`) THEN
      EXISTS_TAC `ring_1 (quotient_ring (powser_ring (r:A ring) (s:V->bool))
                    (j0:((V->num)->A)->bool))` THEN
      REWRITE_TAC[RING_1; IDEAL_GENERATED_SUBSET] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ideal_generated (quotient_ring (powser_ring (r:A ring) (s:V->bool))
                          (j0:((V->num)->A)->bool))
         (IMAGE (ring_coset (powser_ring r s) j0 o
                 powser_extend (r,powser_ring r s)
                   {p | p IN ring_carrier(powser_ring r s) /\
                        ~ring_unit (powser_ring r s) p}
                   (poly_const r) (u:num->(V->num)->A))
                {a | a IN ring_carrier(powser_ring r t) /\
                     ~ring_unit (powser_ring r t) a}) SUBSET
        {x | x IN ring_carrier(quotient_ring (powser_ring r s) j0) /\
             ~ring_unit (quotient_ring (powser_ring r s) j0) x}`
      MP_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `a:(num->num)->A` THEN STRIP_TAC THEN CONJ_TAC THENL
         [FIRST_ASSUM(fun th ->
            MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ring_homomorphism] th))) THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC ra73_hpnonunit THEN EXISTS_TAC `t:num->bool` THEN
          ASM_REWRITE_TAC[]];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `ring_1 (quotient_ring (powser_ring (r:A ring)
                    (s:V->bool)) (j0:((V->num)->A)->bool))`) THEN
        ASM_REWRITE_TAC[RING_UNIT_1]];
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_MONOMIALS_DEG_LT];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_PRODUCT];
      MP_TAC(ISPECL [`powser_ring (r:A ring) (t:num->bool)`;
        `quotient_ring (powser_ring (r:A ring) (s:V->bool))
           (j0:((V->num)->A)->bool)`;
        `ring_coset (powser_ring (r:A ring) (s:V->bool)) j0 o
         powser_extend (r,powser_ring r s)
           {p | p IN ring_carrier(powser_ring r s) /\
                ~ring_unit (powser_ring r s) p}
           (poly_const r) (u:num->(V->num)->A)`;
        `{a | a IN ring_carrier(powser_ring (r:A ring) (t:num->bool)) /\
            ~ring_unit (powser_ring r t) a}`; `1`] IDEAL_POW_ALGEBRA_MODULE)
              THEN
      ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IDEAL_GENERATED; module_ideal_pow;
                   algebra_module; RING_ADDITIVE_GROUP] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]) in
  let ra74_relnps = prove
   (`!(r:A ring) (s:V->bool) (xi:A) (y:num->V).
       local_ring r /\ ring_unit r (ring_of_num r 2) /\ xi IN ring_carrier r /\
       ~ring_unit r (ring_sub r (ring_1 r) xi) /\
       (!i. i IN 1..6 ==> y i IN s)
       ==> slice_relations r xi y SUBSET
           {p | p IN ring_carrier(powser_ring r s) /\
                ~ring_unit (powser_ring r s) p}`,
    let PR = CONJUNCTS POWSER_RING in
    let ADDS = el 4 PR and MULS = el 5 PR in
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_IMP_NONTRIVIAL_RING) THEN
    SUBGOAL_THEN `!v:V. poly_var r v monomial_1 = ring_0 (r:A ring)` ASSUME_TAC
      THENL
     [GEN_TAC THEN REWRITE_TAC[poly_var] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN POP_ASSUM(MP_TAC o C AP_THM `v:V`) THEN
      REWRITE_TAC[monomial_var; monomial_1; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `!c:A. poly_const (r:A ring) c (monomial_1:V->num) = c`
      ASSUME_TAC THENL
     [REWRITE_TAC[poly_const]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i IN 1..6 ==> poly_var r ((y:num->V) i) IN ring_carrier(powser_ring
       (r:A ring) s)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[POWSER_VAR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_var r ((y:num->V) 1) IN ring_carrier(powser_ring (r:A ring) s) /\
      poly_var r (y 2) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 3) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 4) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 5) IN ring_carrier(powser_ring r s) /\
      poly_var r (y 6) IN ring_carrier(powser_ring r s)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_NUMSEG; ARITH]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow r (ring_div r (ring_sub r (ring_1 r) xi) (ring_of_num r 2)) 2
      IN ring_carrier (r:A ring)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; ring_div; RING_MUL; RING_SUB; RING_1; RING_INV;
                   RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~ring_unit r (ring_pow r (ring_div r (ring_sub r (ring_1 r) xi)
                     (ring_of_num r 2)) 2) /\
      ~ring_unit r (ring_0 (r:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_0; RING_UNIT_POW_EQ; ring_div; RING_UNIT_MUL_EQ;
        RING_UNIT_INV; RING_MUL; RING_SUB; RING_1; RING_INV; RING_OF_NUM;
        ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`]
      RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
    DISCH_THEN(fun th ->
      let f th' = BETA_RULE(MATCH_MP th' th) in
      ASSUME_TAC(f RING_HOMOMORPHISM_SUB) THEN
      ASSUME_TAC(f RING_HOMOMORPHISM_ADD) THEN
      ASSUME_TAC(f RING_HOMOMORPHISM_MUL)) THEN
    REWRITE_TAC[slice_relations; SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM]
      THEN
    REWRITE_TAC[GSYM(ISPECL [`r:A ring`; `s:V->bool`] ADDS);
                GSYM(ISPECL [`r:A ring`; `s:V->bool`] MULS);
                ISPECL [`r:A ring`; `s:V->bool`] ra72_psub] THEN
    REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
    GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; POWSER_CONST] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_LZERO; RING_SUB_LZERO; RING_SUB_REFL;
      RING_0; RING_UNIT_NEG_EQ]) in
  let CARDL = prove
   (`!(f:B->D) (g:C->D) a b m.
       FINITE a /\ FINITE b /\ CARD a + CARD b <= m
       ==> CARD(IMAGE f a UNION IMAGE g b) <= m`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC LE_TRANS `CARD(IMAGE (f:B->D) a) + CARD(IMAGE (g:C->D) b)` THEN
    ASM_SIMP_TAC[CARD_UNION_LE; FINITE_IMAGE] THEN
    TRANS_TAC LE_TRANS `CARD(a:B->bool) + CARD(b:C->bool)` THEN
    ASM_SIMP_TAC[LE_ADD2; CARD_IMAGE_LE]) in
  let isw th = try fst(dest_var(fst(dest_forall(concl th)))) = "w" with Failure
    _ -> false in
  let XIFACT = SUBGOAL_THEN
    `(xi:X->A) a IN ring_carrier (r:A ring) /\ ~ring_unit r (ring_sub r (ring_1
      r) (xi a))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] in
  let isjs th = try let b = snd(dest_forall(concl th)) in is_imp b && rand b =
    `(x:(V->num)->A) IN (J:((V->num)->A)->bool)` with Failure _ -> false in
  let iswj th = try let b = snd(dest_forall(concl th)) in is_imp b && rand b =
    `(w:(V->num)->A) IN (J:((V->num)->A)->bool)` with Failure _ -> false in
  REPEAT STRIP_TAC THEN REWRITE_TAC[scalar_slices_ring] THEN
  SUBGOAL_THEN `!v:V. poly_var r v monomial_1 = ring_0 (r:A ring)` ASSUME_TAC
    THENL
   [GEN_TAC THEN REWRITE_TAC[poly_var] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN POP_ASSUM(MP_TAC o C AP_THM `v:V`) THEN
    REWRITE_TAC[monomial_var; monomial_1; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
          q IN ring_carrier(powser_ring r s) /\
          p monomial_1 = ring_0 r /\ q monomial_1 = ring_0 r
          ==> poly_sub r p q IN ring_carrier(powser_ring r s) /\
              poly_sub r p q monomial_1 = ring_0 r`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ISPECL [`r:A ring`; `s:V->bool`] ra72_psub] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`]
      RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
    SIMP_TAC[RING_SUB_REFL; RING_0];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = IMAGE (\p:X#num. if SND p = 1 then poly_var (r:A ring) ((y:X->num->V)
     (FST p) 6)
                         else if SND p = 2
                         then poly_sub r (poly_var r (y (FST p) 2)) (poly_var r
                           (y (FST p) 4))
                         else poly_sub r (poly_var r (y (FST p) 3)) (poly_var r
                           (y (FST p) 5)))
              ((k:X->bool) CROSS (1..3)) UNION
            IMAGE (poly_var r)
              {z | z IN (s:V->bool) /\ ~(?a i. a IN k /\ i IN 1..6 /\ z = y a
                i)}` THEN
  SUBGOAL_THEN
   `!w. w IN W
        ==> w IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
            w monomial_1 = ring_0 r`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                IN_NUMSEG; IN_ELIM_THM; FST; SND] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[POWSER_VAR; IN_NUMSEG; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (W:((V->num)->A)->bool) /\ CARD W <= m` STRIP_ASSUME_TAC
    THENL
   [EXPAND_TAC "W" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_UNION_IMP THEN CONJ_TAC THEN
      MATCH_MP_TAC FINITE_IMAGE THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_CROSS; FINITE_NUMSEG];
      MATCH_MP_TAC CARDL THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_CROSS; FINITE_NUMSEG; CARD_CROSS;
                   CARD_NUMSEG_1] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:((V->num)->A)->bool`; `CARD(W:((V->num)->A)->bool)`]
    HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->(V->num)->A`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fw"))) THEN
  ABBREV_TAC
   `u = \i:num. if i < CARD(W:((V->num)->A)->bool) then (f:num->(V->num)->A) i
                else ring_0(powser_ring (r:A ring) (s:V->bool))` THEN
  SUBGOAL_THEN
   `!i. i < m ==> (u:num->(V->num)->A) i IN ring_carrier(powser_ring (r:A ring)
     s) /\
                  u i monomial_1 = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "u" THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `(f:num->(V->num)->A) i` o check isw) THEN
      ASM_SIMP_TAC[];
      CONJ_TAC THENL [REWRITE_TAC[RING_0]; REWRITE_TAC[POWSER_RING; poly_0;
        poly_const]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W:((V->num)->A)->bool) SUBSET IMAGE (u:num->(V->num)->A) {i | i
    < m}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `w:(V->num)->A` THEN DISCH_TAC THEN
    REMOVE_THEN "fw" (MP_TAC o SPEC `w:(V->num)->A`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN EXPAND_TAC "u" THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC (`J = ideal_generated (powser_ring (r:A ring) (s:V->bool))
    (ideal_generated (powser_ring (r:A ring) (s:V->bool)) (UNIONS
    {slice_relations r ((xi:X->A) a) ((y:X->num->V) a) | a IN (k:X->bool)})
    UNION IMAGE (u:num->(V->num)->A) {i | i < m} UNION IMAGE (poly_const r) {a |
    a IN ring_carrier (r:A ring) /\ ~ring_unit r a})`) THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (r:A ring) (s:V->bool)) J` ASSUME_TAC
    THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN (`UNIONS {slice_relations r ((xi:X->A) a) ((y:X->num->V) a) | a
    IN (k:X->bool)} SUBSET {p | p IN ring_carrier(powser_ring (r:A ring)
    (s:V->bool)) /\ ~ring_unit (powser_ring r s) p}`)
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `a:X` THEN
    DISCH_TAC THEN MATCH_MP_TAC ra74_relnps THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (`!x. x IN ideal_generated (powser_ring (r:A ring) (s:V->bool))
    (UNIONS {slice_relations r ((xi:X->A) a) ((y:X->num->V) a) | a IN
    (k:X->bool)}) \/ x IN IMAGE (u:num->(V->num)->A) {i | i < m} \/ x IN IMAGE
    (poly_const r) {a | a IN ring_carrier (r:A ring) /\ ~ring_unit r a} ==> x IN
    J`)
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_UNION; UNION_SUBSET] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_GENERATED];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; POWSER_CONST] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (`~(ring_1 (powser_ring (r:A ring) (s:V->bool)) IN
    ideal_generated (powser_ring (r:A ring) (s:V->bool)) (UNIONS
    {slice_relations r ((xi:X->A) a) ((y:X->num->V) a) | a IN (k:X->bool)}))`)
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `{}:num->bool`;
                   `u:num->(V->num)->A`] POWSER_RING_NONUNITS_COMPLETE) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
    SUBGOAL_THEN (`ideal_generated (powser_ring (r:A ring) (s:V->bool)) (UNIONS
      {slice_relations r ((xi:X->A) a) ((y:X->num->V) a) | a IN (k:X->bool)})
      SUBSET {p | p IN ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\
      ~ring_unit (powser_ring r s) p}`) MP_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (powser_ring (r:A ring) (s:V->bool))`) THEN
    ASM_REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN (W:((V->num)->A)->bool) ==> w IN J` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o check isjs) THEN
    DISJ2_TAC THEN DISJ1_TAC THEN
    UNDISCH_TAC `(W:((V->num)->A)->bool) SUBSET IMAGE (u:num->(V->num)->A) {i |
      i < m}` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN s ==> ring_pow (powser_ring (r:A ring) (s:V->bool))
    (poly_var r z) 3 IN J`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ra72_allcube THEN
    MAP_EVERY EXISTS_TAC [`k:X->bool`; `xi:X->A`; `y:X->num->V`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `a:X` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:(V->num)->A` THEN DISCH_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check isjs) THEN DISJ1_TAC THEN
        MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (`{p | p IN
           ring_carrier(powser_ring (r:A ring) (s:V->bool)) /\ ~ring_unit
           (powser_ring r s) p}`) THEN
          ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
            MESON_TAC[];
          REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
          EXISTS_TAC `slice_relations r ((xi:X->A) a) ((y:X->num->V) a)` THEN
          ASM_REWRITE_TAC[] THEN EXISTS_TAC `a:X` THEN ASM_REWRITE_TAC[]];
        FIRST_ASSUM(MATCH_MP_TAC o check iswj) THEN EXPAND_TAC "W" THEN
        REWRITE_TAC[IN_UNION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG;
          FST; SND] THEN
        DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`a:X`; `1`] THEN
          ASM_REWRITE_TAC[ARITH];
        FIRST_ASSUM(MATCH_MP_TAC o check iswj) THEN EXPAND_TAC "W" THEN
        REWRITE_TAC[IN_UNION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG;
          FST; SND] THEN
        DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`a:X`; `2`] THEN
          ASM_REWRITE_TAC[ARITH];
        FIRST_ASSUM(MATCH_MP_TAC o check iswj) THEN EXPAND_TAC "W" THEN
        REWRITE_TAC[IN_UNION; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG;
          FST; SND] THEN
        DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`a:X`; `3`] THEN
          ASM_REWRITE_TAC[ARITH];
        FIRST_ASSUM(MATCH_MP_TAC o check isjs) THEN DISJ2_TAC THEN DISJ2_TAC
          THEN
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC `ring_pow r (ring_div r (ring_sub r (ring_1 r) ((xi:X->A) a))
                      (ring_of_num r 2)) 2` THEN
        REWRITE_TAC[ring_div] THEN XIFACT THEN
        ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUB; RING_1; RING_INV;
          RING_OF_NUM; RING_UNIT_POW_EQ; RING_UNIT_MUL_EQ; RING_UNIT_INV;
            ARITH_EQ]];
      X_GEN_TAC `z:V` THEN STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check iswj) THEN EXPAND_TAC "W" THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC `z:V` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `J:((V->num)->A)->bool`] ra72_varpow)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:V->bool`; `{i:num | i < m}`; `ideal_generated
    (powser_ring (r:A ring) (s:V->bool)) (UNIONS {slice_relations r ((xi:X->A)
    a) ((y:X->num->V) a) | a IN (k:X->bool)})`;
                 `u:num->(V->num)->A`; `n:num`] ra73_powquot_finite) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; RING_IDEAL_IDEAL_GENERATED; IN_ELIM_THM];
    DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN ACCEPT_TAC th)]);;
