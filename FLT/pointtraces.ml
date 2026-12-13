(* ========================================================================= *)
(* Traces in T. The file needs FLT/pointlevels.ml.                           *)
(*                                                                           *)
(*   COMPLETE_IMAGE_ADIC_CLOSED: the image of an injective homomorphism      *)
(*   from a complete ring with finite quotients into a separated ring is     *)
(*   closed.                                                                 *)
(*                                                                           *)
(*   GALOIS_REP_DET_FROBENIUS_SUBRING_DENSITY and                            *)
(*   GALOIS_REP_ADIC_TRACES_IN_CLOSED_SUBRING: the determinants and          *)
(*   traces of an adic representation lie in every closed subring that       *)
(*   contains the Frobenius traces and determinants outside a finite set.    *)
(*                                                                           *)
(*   POINTS_FIBRE_REP_TRACE_DET, RESIDUE_MAP_FINITE_QUOTIENT_IDEAL_POW,      *)
(*   POINTS_FIBRE_RING_IMAGE_CLOSED and POINTS_FIBRE_REP_TRACES_IN_IMAGE:    *)
(*   the image of T in the fibre ring is closed, so it contains the traces   *)
(*   and determinants of the product representation.                         *)
(* ========================================================================= *)

needs "FLT/pointlevels.ml";;

(* ------------------------------------------------------------------------- *)
(* Closed images. Let iota be an injective homomorphism from Tm, complete at *)
(* mT with finite quotients, into B, separated at mB, with iota(mT) inside   *)
(* mB. If x in B has x - iota(t_N) in mB^N for every N, then x = iota(t) for *)
(* some t in Tm. The ideals J_N of the t with iota(t) in mB^N meet in 0, so  *)
(* by ADICALLY_COMPLETE_CHEVALLEY the t_N along a subsequence form a Cauchy  *)
(* sequence of Tm, whose limit maps to x since B is separated:               *)
(* COMPLETE_IMAGE_ADIC_CLOSED.                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_IMAGE_ADIC_CLOSED = prove
 (`!(Tm:E ring) (B:F ring) (iota:E->F) mT mB.
        ring_homomorphism(Tm,B) iota /\
        (!x. x IN ring_carrier Tm /\ iota x = ring_0 B ==> x = ring_0 Tm) /\
        ring_ideal Tm mT /\ adically_complete Tm mT /\
        (!n. FINITE(ring_carrier(quotient_ring Tm (ideal_pow Tm mT n)))) /\
        ring_ideal B mB /\ (!x. x IN mT ==> iota x IN mB) /\
        (!a. a IN ring_carrier B /\ (!n. a IN ideal_pow B mB n)
             ==> a = ring_0 B)
        ==> !x. x IN ring_carrier B /\
                (!N. ?t. t IN ring_carrier Tm /\
                         ring_sub B x (iota t) IN ideal_pow B mB N)
                ==> ?t. t IN ring_carrier Tm /\ x = iota t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:F` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `tt:num->E` o
      REWRITE_RULE[SKOLEM_THM])) THEN
  SUBGOAL_THEN
   `mT SUBSET ring_carrier (Tm:E ring) /\ mB SUBSET ring_carrier (B:F ring)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n y. y IN ideal_pow Tm mT n ==> (iota:E->F) y IN ideal_pow B mB n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Tm:E ring`; `B:F ring`; `iota:E->F`; `mT:E->bool`; `n:num`]
      IDEAL_POW_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ideal_pow B (ideal_generated B (IMAGE (iota:E->F) mT)) n SUBSET
      ideal_pow B mB n`
    MP_TAC THENL
     [MATCH_MP_TAC IDEAL_POW_MONO THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC IDEAL_GENERATED_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`Tm:E ring`; `B:F ring`; `iota:E->F`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:E` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = \N. {t:E | t IN ring_carrier Tm /\
                  (iota:E->F) t IN ideal_pow B mB N}` THEN
  SUBGOAL_THEN
   `!k. ?N. (J:num->E->bool) N SUBSET ideal_pow Tm mT k`
  MP_TAC THENL
   [X_GEN_TAC `k:num` THEN
    MP_TAC(ISPECL [`Tm:E ring`; `mT:E->bool`; `J:num->E->bool`; `k:num`]
      ADICALLY_COMPLETE_CHEVALLEY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN EXPAND_TAC "J" THEN
      REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`Tm:E ring`; `B:F ring`; `iota:E->F`;
             `ideal_pow B mB q:F->bool`]
          RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `t:E` THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`B:F ring`; `mB:F->bool`; `q:num`; `SUC q`]
          IDEAL_POW_ANTIMONO) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ARITH_TAC; ASM SET_TAC[]];
        EXISTS_TAC `q:num` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `INTERS {(J:num->E->bool) i | i IN (:num)} = {ring_0 Tm}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_GSPEC; IN_UNIV; IN_SING] THEN
      X_GEN_TAC `t:E` THEN EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EQ_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `ring_0 (B:F ring)`)) (concl th) &&
            can (find_term ((=) `ideal_pow:(F)ring->(F->bool)->num->F->bool`))
            (concl th))) THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `q:num` THEN
        REWRITE_TAC[RING_0] THEN
        FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
        MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SETADD_LZERO; RING_IDEAL_IMP_SUBSET;
                 RING_IDEAL_IDEAL_POW];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `Nk:num->num`)] THEN
  SUBGOAL_THEN
   `!p q. p <= q ==> ideal_pow B mB q SUBSET ideal_pow B (mB:F->bool) p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Mk = \k. k + nsum(0..k) (Nk:num->num)` THEN
  SUBGOAL_THEN
   `!k. k <= Mk k /\ (Nk:num->num) k <= Mk k /\ Mk k <= Mk(SUC k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN EXPAND_TAC "Mk" THEN REWRITE_TAC[] THEN
    STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THEN
    REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_sub Tm ((tt:num->E) (Mk(SUC k))) (tt (Mk k)) IN ideal_pow Tm mT k`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o SPEC `k:num` o check
      (fun th -> is_forall(concl th) &&
        can (find_term ((=) `Nk:num->num`)) (concl th) &&
        can (find_term ((=) `J:num->E->bool`)) (concl th))) THEN
    SUBGOAL_THEN
     `(J:num->E->bool) (Mk k) SUBSET J ((Nk:num->num) k)` MP_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
         `ring_homomorphism(Tm:E ring,B:F ring) iota`)] THEN
    SUBGOAL_THEN
     `ring_sub B ((iota:E->F) ((tt:num->E) (Mk(SUC k)))) (iota (tt (Mk k))) =
      ring_sub B (ring_sub B x (iota (tt (Mk k))))
                 (ring_sub B x (iota (tt (Mk(SUC k)))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
         `ring_sub (r:F ring) a b =
          ring_sub r (ring_sub r x b) (ring_sub r x a)`) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tm:E ring`; `mT:E->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `\k:num. (tt:num->E) ((Mk:num->num) k)` o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:E` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:E` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(iota:E->F) a IN ring_carrier B` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub B x ((iota:E->F) a) = ring_0 B` MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[RING_SUB_EQ_0]] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_0 (B:F ring)`)) (concl th) &&
      not (can (find_term ((=) `ring_0 (Tm:E ring)`)) (concl th)))) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN
   `ring_sub B x ((iota:E->F) a) =
    ring_sub B (ring_sub B x (iota ((tt:num->E) ((Mk:num->num) k))))
               (iota (ring_sub Tm a (tt (Mk k))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
         `ring_homomorphism(Tm:E ring,B:F ring) iota`)] THEN
    MATCH_MP_TAC(RING_RULE
       `ring_sub (r:F ring) x a =
        ring_sub r (ring_sub r x b) (ring_sub r a b)`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUB THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  ASM_SMT_TAC[SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Determinants and traces in a closed subring.                              *)
(* GALOIS_REP_DET_FROBENIUS_SUBRING_DENSITY: for a representation of finite  *)
(* level, every determinant lies in the subring generated by the Frobenius   *)
(* determinants outside a finite set, since at a finite level every element  *)
(* agrees with a conjugate of a power of a Frobenius element                 *)
(* (FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ).                                *)
(* GALOIS_REP_ADIC_TRACES_IN_CLOSED_SUBRING: let rho be adic over b at mb    *)
(* and let Tp be a subring of b that is closed for mb and contains the       *)
(* Frobenius traces and determinants outside a finite set. Then every trace  *)
(* and determinant of rho lies in Tp: at each level N, the reduction of rho  *)
(* modulo mb^N has its determinants (by the first result) and then its       *)
(* traces (GALOIS_REP_TRACE_FROBENIUS_SUBRING_DENSITY) in the image of Tp.   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_DET_FROBENIUS_SUBRING_DENSITY = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        group_homomorphism
         (galois_group (subfield_generated k {},k) I,
          general_linear_group a) r /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r /\
        FINITE S
        ==> !g. g IN group_carrier
                      (galois_group (subfield_generated k {},k) I)
                ==> ring_matrix_det a (r g) IN
                    ring_carrier
                     (subring_generated a
                       ({ring_matrix_det a (r f) | f |
                         ?p v m. prime p /\ ~(p IN S) /\
                                 valuation_lies_over k (v,m) p /\
                                 is_frobenius_at
                                   (subfield_generated k {},k) I
                                   (v,m) p f}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [galois_rep_finite_level]) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`;
                 `subfield_generated (k:A ring) {}`;
                 `k:A ring`;
                 `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `e:A->bool`;
                 `g:A->A`;
                 `S:num->bool`]
    FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)))))) THEN
  ABBREV_TAC
   `G = galois_group (subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                      (f:A->A)` THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `c IN group_carrier G /\ (g:A->A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:(A->A)->R^2^2) g =
                r (group_conjugation G c (group_pow G f j))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_FIXED_SET_AGREE THEN
    MAP_EVERY EXISTS_TAC [`subfield_generated (k:A ring) {}`;
                          `k:A ring`;
                          `I:A->A`;
                          `general_linear_group(a:R ring):(R^2^2)group`;
                          `s:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN
    REPEAT STRIP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->A)group`;
                 `general_linear_group(a:R ring):(R^2^2)group`;
                 `r:(A->A)->R^2^2`; `c:A->A`; `group_pow G (f:A->A) j`]
    GROUP_HOMOMORPHISM_GROUP_CONJUGATION) THEN
  MP_TAC(SPECL [`f:A->A`; `j:num`] (MATCH_MP GROUP_HOMOMORPHISM_POW
   (ASSUME `group_homomorphism(G,general_linear_group a)
                              (r:(A->A)->R^2^2)`))) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[group_conjugation] THEN
  SUBGOAL_THEN
   `!x:A->A. x IN group_carrier G ==> (r:(A->A)->R^2^2) x IN
     group_carrier(general_linear_group a)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(G,general_linear_group a) (r:(A->A)->R^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix a ((r:(A->A)->R^2^2) c) /\
    ring_unit a (ring_matrix_det a (r c)) /\
    ring_matrix a (group_pow (general_linear_group a) (r f) j)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_pow (general_linear_group a) ((r:(A->A)->R^2^2) f) j IN
      group_carrier(general_linear_group a)`
    MP_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(r:(A->A)->R^2^2) c IN group_carrier(general_linear_group a)`
    MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_CONJUGATE] THEN
  SUBGOAL_THEN `(r:(A->A)->R^2^2) f IN group_carrier(general_linear_group a)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_DET_POW] THEN
  MATCH_MP_TAC RING_POW_IN_SUBRING_GENERATED THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; RING_MATRIX_DET];
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:A->A` THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let GALOIS_REP_ADIC_TRACES_IN_CLOSED_SUBRING = prove
 (`!(k:A ring) (b:R ring) mb (rho:(A->A)->R^2^2) Tp S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        ring_ideal b mb /\
        galois_rep_adic (subfield_generated k {},k) I b mb rho /\
        Tp subring_of b /\
        (!x. x IN ring_carrier b /\
             (!N. ?t. t IN Tp /\ ring_sub b x t IN ideal_pow b mb N)
             ==> x IN Tp) /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace b (rho f) IN Tp /\
                ring_matrix_det b (rho f) IN Tp)
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_trace b (rho g) IN Tp /\
                    ring_matrix_det b (rho g) IN Tp`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN
   `!N. group_homomorphism(G,general_linear_group
          (quotient_ring b (ideal_pow b mb N)))
          (\g. ring_matrix_map (ring_coset (b:R ring) (ideal_pow b mb N))
                 ((rho:(A->A)->R^2^2) g)) /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group (quotient_ring b (ideal_pow b mb N)))
          (\g. ring_matrix_map (ring_coset b (ideal_pow b mb N)) (rho g))`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN
    UNDISCH_TAC
     `galois_rep_adic (subfield_generated k {},k) I (b:R ring) mb
        (rho:(A->A)->R^2^2)` THEN
    ASM_REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\g. ring_matrix_map (ring_coset (b:R ring) (ideal_pow b mb N))
             ((rho:(A->A)->R^2^2) g)) =
      ring_matrix_map (ring_coset b (ideal_pow b mb N)) o rho`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(b:R ring):(R^2^2)group` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. ring_homomorphism(b,quotient_ring b (ideal_pow b mb N))
          (ring_coset (b:R ring) (ideal_pow b mb N))`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix b ((rho:(A->A)->R^2^2) g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated k {},k) I (b:R ring) mb
        (rho:(A->A)->R^2^2)` THEN
    ASM_REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. IMAGE (ring_coset (b:R ring) (ideal_pow b mb N)) Tp subring_of
        quotient_ring b (ideal_pow b mb N)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `b:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_det b ((rho:(A->A)->R^2^2) g) IN Tp`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ideal_pow:(R)ring->(R->bool)->num->R->bool`))
        (concl th) &&
      not (can (find_term ((=) `ring_coset:(R)ring->(R->bool)->R->R->bool`))
        (concl th)))) THEN
    REWRITE_TAC[RING_MATRIX_DET] THEN X_GEN_TAC `N:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `quotient_ring (b:R ring) (ideal_pow b mb N)`;
                   `\g. ring_matrix_map
                          (ring_coset (b:R ring) (ideal_pow b mb N))
                          ((rho:(A->A)->R^2^2) g)`;
                   `S:num->bool`]
      GALOIS_REP_DET_FROBENIUS_SUBRING_DENSITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `g:A->A`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`b:R ring`; `quotient_ring (b:R ring) (ideal_pow b mb N)`;
                   `ring_coset (b:R ring) (ideal_pow b mb N)`;
                   `(rho:(A->A)->R^2^2) g`] RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_coset (b:R ring) (ideal_pow b mb N)
        (ring_matrix_det b ((rho:(A->A)->R^2^2) g)) IN
      IMAGE (ring_coset b (ideal_pow b mb N)) Tp`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
        `x IN s ==> s SUBSET t ==> (x:R->bool) IN t`)) THEN
      MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `f:A->A` THEN
      DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
        (X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
       [UNDISCH_TAC
         `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                          (f:A->A)` THEN
        EXPAND_TAC "G" THEN
        SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`b:R ring`; `quotient_ring (b:R ring) (ideal_pow b mb N)`;
                     `ring_coset (b:R ring) (ideal_pow b mb N)`;
                     `(rho:(A->A)->R^2^2) f`] RING_MATRIX_DET_MAP) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:R` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `t:R` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`b:R ring`; `ideal_pow b mb N:R->bool`;
                     `ring_matrix_det b ((rho:(A->A)->R^2^2) g)`; `t:R`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MATRIX_DET] THEN
      ASM_SMT_TAC[subring_of; SUBSET]];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ideal_pow:(R)ring->(R->bool)->num->R->bool`))
      (concl th) &&
    not (can (find_term ((=) `ring_coset:(R)ring->(R->bool)->R->R->bool`))
      (concl th)))) THEN
  REWRITE_TAC[ring_matrix_trace; RING_SUM] THEN
  REWRITE_TAC[GSYM ring_matrix_trace] THEN X_GEN_TAC `N:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `quotient_ring (b:R ring) (ideal_pow b mb N)`;
                 `\g. ring_matrix_map
                        (ring_coset (b:R ring) (ideal_pow b mb N))
                        ((rho:(A->A)->R^2^2) g)`;
                 `IMAGE (ring_coset (b:R ring) (ideal_pow b mb N)) Tp`;
                 `S:num->bool`]
    GALOIS_REP_TRACE_FROBENIUS_SUBRING_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:R ring`; `quotient_ring (b:R ring) (ideal_pow b mb N)`;
                   `ring_coset (b:R ring) (ideal_pow b mb N)`;
                   `(rho:(A->A)->R^2^2) h`] RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`b:R ring`; `quotient_ring (b:R ring) (ideal_pow b mb N)`;
                 `ring_coset (b:R ring) (ideal_pow b mb N)`;
                 `(rho:(A->A)->R^2^2) g`] RING_MATRIX_TRACE_MAP) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_coset (b:R ring) (ideal_pow b mb N)
      (ring_matrix_trace b ((rho:(A->A)->R^2^2) g)) IN
    IMAGE (ring_coset b (ideal_pow b mb N)) Tp`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
      `x IN s ==> s SUBSET t ==> (x:R->bool) IN t`)) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET_REFL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:A->A` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
      (X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                        (f:A->A)` THEN
      EXPAND_TAC "G" THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`b:R ring`; `quotient_ring (b:R ring) (ideal_pow b mb N)`;
                   `ring_coset (b:R ring) (ideal_pow b mb N)`;
                   `(rho:(A->A)->R^2^2) f`] RING_MATRIX_TRACE_MAP) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SMT_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:R` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`b:R ring`; `ideal_pow b mb N:R->bool`;
                   `ring_matrix_trace b ((rho:(A->A)->R^2^2) g)`; `t:R`]
      RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[ring_matrix_trace; RING_SUM] THEN
    ASM_SMT_TAC[subring_of; SUBSET; ring_matrix_trace]]);;

(* ------------------------------------------------------------------------- *)
(* Traces of the product in T. POINTS_FIBRE_REP_TRACE_DET: the trace and the *)
(* determinant of points_fibre_rep rb n g are the tuples of the traces and   *)
(* the determinants of the matrices rb i g.                                  *)
(* RESIDUE_MAP_FINITE_QUOTIENT_IDEAL_POW: a Noetherian ring with a residue   *)
(* map onto a finite field has finite quotients by the powers of its kernel. *)
(* POINTS_FIBRE_RING_IMAGE_CLOSED: let Tr be complete and Noetherian, with a *)
(* residue map onto the residue field of O and jointly injective points      *)
(* chi i compatible with the h i (as from                                    *)
(* HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED). Then the image of  *)
(* Tr in the fibre ring (POINTS_FIBRE_RING_EMBEDDING) is closed              *)
(* (COMPLETE_IMAGE_ADIC_CLOSED). POINTS_FIBRE_REP_TRACES_IN_IMAGE: suppose   *)
(* the rb i are adic and, outside a finite set, the Frobenius traces and     *)
(* determinants of the rb i are chi i t and chi i d for elements t and d of  *)
(* Tr that do not depend on i. Then every trace and determinant of           *)
(* points_fibre_rep rb n is the tuple of the values at the chi i of an       *)
(* element of Tr.                                                            *)
(* ------------------------------------------------------------------------- *)

let POINTS_FIBRE_REP_TRACE_DET = prove
 (`!(O:B ring) (R:num->X ring) (h:num->B->X) n (rb:num->C->X^2^2) g.
        ring_matrix (points_fibre_ring O R h n) (points_fibre_rep rb n g)
        ==> ring_matrix_trace (points_fibre_ring O R h n)
              (points_fibre_rep rb n g) =
            RESTRICTION {i | i < n} (\i. ring_matrix_trace (R i) (rb i g)) /\
            ring_matrix_det (points_fibre_ring O R h n)
              (points_fibre_rep rb n g) =
            RESTRICTION {i | i < n} (\i. ring_matrix_det (R i) (rb i g))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = product_ring {i:num | i < n} (R:num->X ring)` THEN
  ABBREV_TAC `FB = points_fibre_ring O R (h:num->B->X) n` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(FB,P) (\x:num->X. x)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["FB"; "P"] THEN REWRITE_TAC[points_fibre_ring] THEN
    SMT_TAC[RING_MONOMORPHISM_INCLUSION; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> ring_homomorphism(P,(R:num->X ring) i) (\x:num->X. x i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_PRODUCT_PROJECTION THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_matrix_map (\x:num->X. x i)
              (points_fibre_rep (rb:num->C->X^2^2) n g) = rb i g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[points_fibre_rep; CART_EQ; DIMINDEX_2] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA; DIMINDEX_2] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FB:(num->X)ring`; `P:(num->X)ring`; `\x:num->X. x`;
                 `points_fibre_rep (rb:num->C->X^2^2) n g`]
    RING_MATRIX_MAP) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_ID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`FB:(num->X)ring`; `P:(num->X)ring`; `\x:num->X. x`;
                 `points_fibre_rep (rb:num->C->X^2^2) n g`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`FB:(num->X)ring`; `P:(num->X)ring`; `\x:num->X. x`;
                 `points_fibre_rep (rb:num->C->X^2^2) n g`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONJ_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`{i:num | i < n}`; `\i. ring_carrier((R:num->X ring) i)`] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "P" THEN
    REWRITE_TAC[GSYM PRODUCT_RING; ring_matrix_trace; RING_SUM];
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; ring_matrix_trace;
                RING_SUM];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`P:(num->X)ring`; `(R:num->X ring) i`; `\x:num->X. x i`;
         `points_fibre_rep (rb:num->C->X^2^2) n g`]
      RING_MATRIX_TRACE_MAP) THEN
    ASM_SIMP_TAC[];
    EXPAND_TAC "P" THEN REWRITE_TAC[GSYM PRODUCT_RING; RING_MATRIX_DET];
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RING_MATRIX_DET];
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`P:(num->X)ring`; `(R:num->X ring) i`; `\x:num->X. x i`;
         `points_fibre_rep (rb:num->C->X^2^2) n g`]
      RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[]]);;

let RESIDUE_MAP_FINITE_QUOTIENT_IDEAL_POW = prove
 (`!(r:A ring) (k:K ring) (p:A->K) n.
        residue_map (r,k) p /\ noetherian_ring r /\ FINITE(ring_carrier k)
        ==> FINITE(ring_carrier(quotient_ring r
                     (ideal_pow r (ring_kernel (r,k) p) n)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_MESON_TAC[ring_epimorphism];
    MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `p:A->K`]
      FIRST_RING_EPIMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_FINITENESS) THEN
    ASM_REWRITE_TAC[]]);;

let POINTS_FIBRE_RING_IMAGE_CLOSED = prove
 (`!(O:B ring) (kf:K ring) (pl:B->K) (Tr:E ring) (hT:B->E) (pT:E->K)
    (R:num->X ring) (h:num->B->X) (chi:num->E->X) n.
        residue_map (O,kf) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\
        residue_map (Tr,kf) pT /\ noetherian_ring Tr /\
        adically_complete Tr (ring_kernel (Tr,kf) pT) /\
        ring_homomorphism(O,Tr) hT /\
        (!c. c IN ring_carrier O ==> pT(hT c) = pl c) /\ ~(n = 0) /\
        (!i. i < n
             ==> local_ring (R i) /\ finite_algebra (O,R i) (h i) /\
                 (!c. c IN ring_carrier O /\ ring_unit (R i) (h i c)
                      ==> ring_unit O c) /\
                 ring_homomorphism(Tr,R i) (chi i) /\
                 (!c. c IN ring_carrier O ==> chi i (hT c) = h i c) /\
                 (!x. x IN ring_carrier Tr /\ ring_unit (R i) (chi i x)
                      ==> ring_unit Tr x)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr)
        ==> !y. y IN ring_carrier(points_fibre_ring O R h n) /\
                (!N. ?x. x IN ring_carrier Tr /\
                         ring_sub (points_fibre_ring O R h n) y
                           (RESTRICTION {i | i < n} (\i. chi i x)) IN
                         ideal_pow (points_fibre_ring O R h n)
                           (ring_kernel (points_fibre_ring O R h n,kf)
                                        (points_fibre_residue O pl R h n)) N)
                ==> ?x. x IN ring_carrier Tr /\
                        y = RESTRICTION {i | i < n} (\i. chi i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `R:num->X ring`;
       `h:num->B->X`; `n:num`] POINTS_FIBRE_RING_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:E ring`; `hT:B->E`;
       `pT:E->K`; `R:num->X ring`; `h:num->B->X`; `chi:num->E->X`; `n:num`]
    POINTS_FIBRE_RING_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[finite_algebra];
    STRIP_TAC] THEN
  ABBREV_TAC `FB = points_fibre_ring O R (h:num->B->X) n` THEN
  ABBREV_TAC `pF = points_fibre_residue O (pl:B->K) R (h:num->B->X) n` THEN
  SUBGOAL_THEN `ring_homomorphism(Tr,kf) (pT:E->K) /\
                ring_homomorphism(FB,kf) (pF:(num->X)->K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier Tr
        ==> RESTRICTION {i | i < n} (\i. (chi:num->E->X) i x) IN
            ring_carrier FB`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`Tr:E ring`; `FB:(num->X)ring`;
                   `\x:E. RESTRICTION {i | i < n} (\i. (chi:num->E->X) i x)`;
                   `x:E`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `FB:(num->X)ring`;
                 `\x:E. RESTRICTION {i | i < n} (\i. (chi:num->E->X) i x)`;
                 `ring_kernel (Tr,kf) (pT:E->K)`;
                 `ring_kernel (FB,kf) (pF:(num->X)->K)`]
    COMPLETE_IMAGE_ADIC_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL;
               RESIDUE_MAP_FINITE_QUOTIENT_IDEAL_POW] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`FB:(num->X)ring`; `ring_kernel (FB,kf) (pF:(num->X)->K)`]
      ADICALLY_COMPLETE) THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL]]);;

let POINTS_FIBRE_REP_TRACES_IN_IMAGE = prove
 (`!(k:A ring) (O:B ring) (kf:K ring) (pl:B->K) (Tr:E ring) (hT:B->E)
    (pT:E->K) (R:num->X ring) (h:num->B->X) (chi:num->E->X) M n
    (rb:num->(A->A)->X^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        residue_map (O,kf) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\
        residue_map (Tr,kf) pT /\ noetherian_ring Tr /\
        adically_complete Tr (ring_kernel (Tr,kf) pT) /\
        ring_homomorphism(O,Tr) hT /\
        (!c. c IN ring_carrier O ==> pT(hT c) = pl c) /\ ~(n = 0) /\
        (!i. i < n
             ==> local_ring (R i) /\ maximal_ideal (R i) (M i) /\
                 finite_algebra (O,R i) (h i) /\
                 (!c. c IN ring_carrier O /\ ring_unit (R i) (h i c)
                      ==> ring_unit O c) /\
                 ring_homomorphism(Tr,R i) (chi i) /\
                 (!c. c IN ring_carrier O ==> chi i (hT c) = h i c) /\
                 (!x. x IN ring_carrier Tr /\ ring_unit (R i) (chi i x)
                      ==> ring_unit Tr x) /\
                 galois_rep_adic (subfield_generated k {},k) I
                   (R i) (M i) (rb i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group (points_fibre_ring O R h n))
         (points_fibre_rep rb n) /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ?t d. t IN ring_carrier Tr /\ d IN ring_carrier Tr /\
                      !i. i < n
                          ==> ring_matrix_trace (R i) (rb i f) = chi i t /\
                              ring_matrix_det (R i) (rb i f) = chi i d)
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> (?t. t IN ring_carrier Tr /\
                         ring_matrix_trace (points_fibre_ring O R h n)
                           (points_fibre_rep rb n g) =
                         RESTRICTION {i | i < n} (\i. chi i t)) /\
                    (?d. d IN ring_carrier Tr /\
                         ring_matrix_det (points_fibre_ring O R h n)
                           (points_fibre_rep rb n g) =
                         RESTRICTION {i | i < n} (\i. chi i d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
       `I:A->A`; `O:B ring`; `kf:K ring`; `pl:B->K`; `R:num->X ring`;
       `h:num->B->X`; `M:num->X->bool`; `n:num`; `rb:num->(A->A)->X^2^2`]
    POINTS_FIBRE_REP_ADIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[finite_algebra];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:E ring`; `hT:B->E`;
       `pT:E->K`; `R:num->X ring`; `h:num->B->X`; `chi:num->E->X`; `n:num`]
    POINTS_FIBRE_RING_IMAGE_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[finite_algebra];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `R:num->X ring`;
       `h:num->B->X`; `n:num`] POINTS_FIBRE_RING_STRUCTURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[finite_algebra];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `Tr:E ring`; `hT:B->E`;
       `pT:E->K`; `R:num->X ring`; `h:num->B->X`; `chi:num->E->X`; `n:num`]
    POINTS_FIBRE_RING_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[finite_algebra];
    STRIP_TAC] THEN
  ABBREV_TAC `FB = points_fibre_ring O R (h:num->B->X) n` THEN
  ABBREV_TAC `pF = points_fibre_residue O (pl:B->K) R (h:num->B->X) n` THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN `ring_homomorphism(FB,kf) (pF:(num->X)->K)` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix FB (points_fibre_rep (rb:num->(A->A)->X^2^2) n g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(G,general_linear_group FB)
                        (points_fibre_rep (rb:num->(A->A)->X^2^2) n)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_trace FB (points_fibre_rep rb n g) =
            RESTRICTION {i | i < n}
              (\i. ring_matrix_trace ((R:num->X ring) i)
                     ((rb:num->(A->A)->X^2^2) i g)) /\
            ring_matrix_det FB (points_fibre_rep rb n g) =
            RESTRICTION {i | i < n}
              (\i. ring_matrix_det (R i) (rb i g))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`O:B ring`; `R:num->X ring`; `h:num->B->X`; `n:num`;
                   `rb:num->(A->A)->X^2^2`; `g:A->A`]
      POINTS_FIBRE_REP_TRACE_DET) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `FB:(num->X)ring`;
                 `ring_kernel (FB,kf) (pF:(num->X)->K)`;
                 `points_fibre_rep (rb:num->(A->A)->X^2^2) n`;
                 `IMAGE (\x:E. RESTRICTION {i | i < n}
                                 (\i. (chi:num->E->X) i x))
                        (ring_carrier Tr)`;
                 `S:num->bool`] GALOIS_REP_ADIC_TRACES_IN_CLOSED_SUBRING) THEN
  ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
      REWRITE_TAC[EXISTS_IN_IMAGE; IN_IMAGE] THEN ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
       [UNDISCH_TAC
         `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                          (f:A->A)` THEN
        EXPAND_TAC "G" THEN
        SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] o check (fun th ->
          can (find_term ((=) `ring_matrix_det:(X)ring->X^2^2->X`))
            (concl th) &&
          can (find_term ((=) `is_frobenius_at:(A)ring#(A)ring->(A->A)->
                (A->bool)#(A->bool)->num->(A->A)->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`t:E`; `d:E`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
       [EXISTS_TAC `t:E`; EXISTS_TAC `d:E`] THEN
      ASM_SIMP_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM]];
    REWRITE_TAC[IN_IMAGE] THEN SMT_TAC[]]);;
