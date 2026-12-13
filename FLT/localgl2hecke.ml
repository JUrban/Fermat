(* ========================================================================= *)
(* Local GL2 Hecke double cosets.                                            *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   GL2_UPPER_TRIANGULAR_MEM_DOUBLE_COSET_ZPOW_IFF                          *)
(*   GL2_UNIPOTENT_MEM_DOUBLE_COSET_ZPOW                                     *)
(*   GL2_SUM_INDICATOR_WORD_INV_MUL_EQ_WALK_COUNT                            *)
(*   GL2_SUM_INDICATOR_WORD_INV_MUL_SCALAR_MUL_UNIPOTENT_EQ_WALK_COUNT       *)
(*   GL2_HECKE_COSET_SYSTEM_DIAG_PI_HAS_SIZE_NORM_ADD_ONE, through its       *)
(*     local form GL2_HECKE_COSET_SYSTEM_DIAG_HAS_SIZE (any DVR r).          *)
(*   GL2_SLOT_HECKE_WORD_SUM_EQ_MAP_HECKE_WORD_SUM (inertia degree 1, so     *)
(*     the slot sum is its single term), through its local form              *)
(*     GL2_HECKE_WORD_COUNT_RING_ISO (any two DVRs).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 8 theorems of this file are kept.    *)

needs "FLT/localgl2.ml";;
needs "FLT/localfield.ml";;

(* ------------------------------------------------------------------------- *)
(* Hecke coset systems of K diag(h p,1) K, K = GL2 of a DVR r with an        *)
(* irreducible p and r/(p) finite: any two systems have the same size, and   *)
(* the system diag(h p,1), [h p, h b; 0, 1] (b in a residue system) has      *)
(* CARD(r/(p)) + 1 members (local form); then the form for the adic          *)
(* completion of a Dedekind domain r at a nonzero prime P, where the         *)
(* residue field is r/P.                                                     *)
(* ------------------------------------------------------------------------- *)

let GL2_HECKE_COSET_SYSTEM_DIAG_HAS_SIZE =
  let h9rsys = prove
   (`!(r:A ring) p.
       ring_irreducible r p /\
       FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
       ==> ?c. c SUBSET ring_carrier r /\ FINITE c /\
               CARD c =
               CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
               (!x. x IN ring_carrier r
                    ==> ?!b. b IN c /\ ring_divides r p (ring_sub r x b))`,
    REPEAT GEN_TAC THEN
    SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(p:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:A. x IN ring_carrier r /\ y IN ring_carrier r
              ==> (ring_divides r p (ring_sub r x y) <=>
                   ring_coset r (ideal_generated r {p}) x =
                   ring_coset r (ideal_generated r {p}) y)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_GENERATED;
                   IDEAL_GENERATED_SING; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?rep:(A->bool)->A.
        !C. C IN {ring_coset r (ideal_generated r {p}) a | a |
                  a IN ring_carrier r}
            ==> rep C IN ring_carrier r /\
                ring_coset r (ideal_generated r {p}) (rep C) = C`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `IMAGE (rep:(A->bool)->A)
        {ring_coset r (ideal_generated r {p}) a | a | a IN ring_carrier r}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_IMAGE; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `(rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) x)`
      THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_coset r (ideal_generated r {p}) (x:A) IN
        {ring_coset r (ideal_generated r {p}) a | a | a IN ring_carrier r}`
      ASSUME_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
                        ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `C1:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a1:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
       ASSUME_TAC)
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `C2:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a2:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))
       ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!a b:A. a IN ring_carrier r /\
              b = (rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) a) /\
              ring_divides r p (ring_sub r x b)
              ==> ring_coset r (ideal_generated r {p}) a =
                  ring_coset r (ideal_generated r {p}) x`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `ring_coset r (ideal_generated r {p}) (a:A)`)
        THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
        STRIP_TAC] THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL
        [`x:A`; `(rep:(A->bool)->A)(ring_coset r (ideal_generated r {p}) a)`]
        th)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`a1:A`; `b1:A`] th) THEN
      MP_TAC(SPECL [`a2:A`; `b2:A`] th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  let h9bij = prove
   (`!(G:A group) (u:A->bool) (g:A) (s:K->bool) (reps:K->A) (t:L->bool)
      (reps':L->A) n.
       hecke_coset_system G u g s reps /\ hecke_coset_system G u g t reps' /\
       t HAS_SIZE n
       ==> s HAS_SIZE n`,
    REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?f:K->L. !i. i IN s
                   ==> f i IN t /\
                       left_coset (G:A group) ((reps:K->A) i) (u:A->bool) =
                       left_coset G ((reps':L->A) (f i)) u`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?f':L->K. !j. j IN t
                    ==> f' j IN s /\
                        left_coset (G:A group) ((reps':L->A) j) (u:A->bool) =
                        left_coset G ((reps:K->A) (f' j)) u`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`t:L->bool`; `s:K->bool`; `f':L->K`; `f:K->L`]
                   BIJECTIONS_HAS_SIZE) THEN
    ASM_SMT_TAC[]) in
  let h9canon = prove
   (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool) m.
       field_of_fractions(r,k) h /\ ring_irreducible r p /\
       c SUBSET ring_carrier r /\ c HAS_SIZE m
       ==> (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) INSERT
            IMAGE (\b. ring_mat2 (h p) (h b) (ring_0 k) (ring_1 k)) c)
           HAS_SIZE (m + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier r /\ y IN ring_carrier r /\ (h:A->B) x = h y
            ==> x = y`
    ASSUME_TAC THENL [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) p = ring_1 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B)(ring_1 r) = ring_1 k` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_1]; ALL_TAC] THEN
      SUBGOAL_THEN `p:A = ring_1 r` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_irreducible; RING_1]; ALL_TAC] THEN
      ASM_SMT_TAC[ring_irreducible; RING_UNIT_1];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ADD1; HAS_SIZE_CLAUSES] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p)`;
      `IMAGE (\b. ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k)) c`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
      ASM SET_TAC[];
      REWRITE_TAC[IN_IMAGE; RING_MAT2_EQ] THEN ASM_MESON_TAC[]]) in
  prove
  (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (s:C->bool) (reps:C->B^2^2).
     DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
     FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
     hecke_coset_system (general_linear_group k)
       (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r)))
       (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) s reps
     ==> s HAS_SIZE
         (CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))) + 1)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`] h9rsys) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(ISPECL
     [`general_linear_group (k:B ring):(B^2^2)group`;
      `IMAGE (ring_matrix_map (h:A->B))
         (group_carrier(general_linear_group (r:A ring):(A^2^2)group))`;
      `ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)`;
      `s:C->bool`; `reps:C->B^2^2`;
      `ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) ((h:A->B) p) INSERT
       IMAGE (\b. ring_mat2 ((h:A->B) p) (h b) (ring_0 k) (ring_1 k)) c`;
      `\y:B^2^2. y`;
      `CARD(ring_carrier(quotient_ring (r:A ring) (ideal_generated r {p:A}))) +
       1`] h9bij) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GL2_LOCAL_HECKE_COSET_SYSTEM THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC h9canon THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[HAS_SIZE]]);;

let GL2_HECKE_COSET_SYSTEM_DIAG_PI_HAS_SIZE_NORM_ADD_ONE = prove
 (`!(r:A ring) (P:A->bool) (k:B ring) (h:(num->A->bool)->B)
   (p:num->A->bool) (s:C->bool) (reps:C->B^2^2).
    dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
    FINITE(ring_carrier(quotient_ring r P)) /\
    field_of_fractions(adic_completion_ring r P,k) h /\
    ring_irreducible (adic_completion_ring r P) p /\
    hecke_coset_system (general_linear_group k)
      (IMAGE (ring_matrix_map h)
             (group_carrier(general_linear_group (adic_completion_ring r P))))
      (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) s reps
    ==> s HAS_SIZE (CARD(ring_carrier(quotient_ring r P)) + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ideal_generated (adic_completion_ring r P) {p:num->A->bool} =
    ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map (r:A ring) P) P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
      `ideal_generated (adic_completion_ring (r:A ring) P) {p:num->A->bool}`]
      LOCAL_RING_SELECT_MAXIMAL_IDEAL) THEN
    MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`;
      `ideal_generated (adic_completion_ring (r:A ring) P)
        (IMAGE (adic_completion_ring_map (r:A ring) P) P)`]
      LOCAL_RING_SELECT_MAXIMAL_IDEAL) THEN
    SUBGOAL_THEN
     `local_ring(adic_completion_ring (r:A ring) P) /\
      maximal_ideal (adic_completion_ring r P)
        (ideal_generated (adic_completion_ring r P) {p:num->A->bool})`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR; RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`adic_completion_ring (r:A ring) P`; `k:B ring`;
    `h:(num->A->bool)->B`; `p:num->A->bool`; `s:C->bool`;
    `reps:C->B^2^2`] GL2_HECKE_COSET_SYSTEM_DIAG_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (adic_completion_ring r P)
      (ideal_generated (adic_completion_ring r P)
        (IMAGE (adic_completion_ring_map (r:A ring) P) P)))) /\
    CARD(ring_carrier(quotient_ring (adic_completion_ring r P)
      (ideal_generated (adic_completion_ring r P)
        (IMAGE (adic_completion_ring_map (r:A ring) P) P)))) =
    CARD(ring_carrier(quotient_ring r P))`
  (fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_RING_CARD_EQ) THEN
  ASM_SMT_TAC[CARD_EQ_CARD]);;
