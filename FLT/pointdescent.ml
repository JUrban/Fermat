(* ========================================================================= *)
(* Descent to T. Generic, without Hecke constants. The file needs            *)
(* FLT/pointtraces.ml.                                                       *)
(*                                                                           *)
(*   COMPLETE_INJECTIVE_PREIMAGE_IDEAL_POW: for an injective homomorphism    *)
(*   from a complete ring with finite quotients into a separated ring,       *)
(*   every power of the ideal contains the preimage of a power.              *)
(*                                                                           *)
(*   GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP_PREIMAGE,                       *)
(*   RING_MATRIX_MAP_RING_COSET_PREIMAGE, GALOIS_REP_ADIC_PREIMAGE and       *)
(*   GALOIS_REP_UNRAMIFIED_AT_PREIMAGE: a representation with entries in     *)
(*   the image of a ring monomorphism comes from one over the source, adic   *)
(*   and unramified when its image is.                                       *)
(*                                                                           *)
(*   GALOIS_REP_ADIC_EQ and GALOIS_REP_EQUIV_ADIC: equivalent                *)
(*   representations are adic together.                                      *)
(*                                                                           *)
(*   GALOIS_REP_ADIC_DESCENT: if a conjugate of an adic representation has   *)
(*   its entries in the image of T, it descends to an adic representation    *)
(*   over T with the same traces and determinants, unramified wherever the   *)
(*   original is.                                                            *)
(* ========================================================================= *)

needs "FLT/pointtraces.ml";;

(* ------------------------------------------------------------------------- *)
(* Preimage levels. In the setting of COMPLETE_IMAGE_ADIC_CLOSED (iota       *)
(* injective from Tm, complete at mT with finite quotients, into R,          *)
(* separated at mR, with iota(mT) inside mR), every power of mT contains the *)
(* preimage of some power of mR: the preimages J_N of the powers of mR meet  *)
(* in 0, so ADICALLY_COMPLETE_CHEVALLEY applies:                             *)
(* COMPLETE_INJECTIVE_PREIMAGE_IDEAL_POW.                                    *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_INJECTIVE_PREIMAGE_IDEAL_POW = prove
 (`!(Tm:E ring) (B:F ring) (iota:E->F) mT mB.
        ring_homomorphism(Tm,B) iota /\
        (!x. x IN ring_carrier Tm /\ iota x = ring_0 B ==> x = ring_0 Tm) /\
        ring_ideal Tm mT /\ adically_complete Tm mT /\
        (!n. FINITE(ring_carrier(quotient_ring Tm (ideal_pow Tm mT n)))) /\
        ring_ideal B mB /\ (!x. x IN mT ==> iota x IN mB) /\
        (!a. a IN ring_carrier B /\ (!n. a IN ideal_pow B mB n)
             ==> a = ring_0 B)
        ==> !k. ?N. !t. t IN ring_carrier Tm /\ iota t IN ideal_pow B mB N
                        ==> t IN ideal_pow Tm mT k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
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
  X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN `?N. (J:num->E->bool) N SUBSET ideal_pow Tm mT k` MP_TAC THENL
   [MP_TAC(ISPECL [`Tm:E ring`; `mT:E->bool`; `J:num->E->bool`; `k:num`]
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
    MATCH_MP_TAC MONO_EXISTS THEN EXPAND_TAC "J" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Matrix preimages.                                                         *)
(* GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP_PREIMAGE: if iota : Tm -> R is a  *)
(* ring monomorphism and the entries of a homomorphism M into GL_n(R) lie in *)
(* the image of iota, then M is ring_matrix_map iota of a homomorphism into  *)
(* GL_n(Tm); its values are invertible since rT(g) rT(g^-1) = rT(1) = 1, so  *)
(* iota need not be local.                                                   *)
(* GALOIS_REP_ADIC_PREIMAGE and GALOIS_REP_UNRAMIFIED_AT_PREIMAGE: such a    *)
(* preimage is adic at mT if its image is adic at mR (by the preimage levels *)
(* and RING_MATRIX_MAP_RING_COSET_PREIMAGE), and unramified wherever its     *)
(* image is.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP_PREIMAGE = prove
 (`!(G:C group) (Tm:E ring) (B:F ring) (iota:E->F) (M:C->F^N^N).
        ring_monomorphism(Tm,B) iota /\
        group_homomorphism(G,general_linear_group B) M /\
        (!g i j. g IN group_carrier G /\
                 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                 ==> ?t. t IN ring_carrier Tm /\ iota t = (M g)$i$j)
        ==> ?rT. group_homomorphism(G,general_linear_group Tm) rT /\
                 !g. g IN group_carrier G
                     ==> ring_matrix_map iota (rT g) = M g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `sel:C->num->num->E` o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ABBREV_TAC `pre = \g:C. (lambda i j. (sel:C->num->num->E) g i j):E^N^N` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix Tm ((pre:C->E^N^N) g) /\
            ring_matrix_map (iota:E->F) (pre g) = (M:C->F^N^N) g`
  ASSUME_TAC THENL
   [EXPAND_TAC "pre" THEN REWRITE_TAC[ring_matrix; CART_EQ] THEN
    SIMP_TAC[LAMBDA_BETA; RING_MATRIX_MAP_COMPONENT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (M:C->F^N^N) g IN group_carrier(general_linear_group B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(G,general_linear_group B) (M:C->F^N^N)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> (pre:C->E^N^N) (group_mul G x y) =
              ring_matrix_mul Tm (pre x) (pre y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`Tm:E ring`; `B:F ring`; `iota:E->F`]
      RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_SIMP_TAC[GROUP_MUL; RING_MATRIX_MUL;
                 ISPECL [`Tm:E ring`; `B:F ring`; `iota:E->F`]
                   RING_MATRIX_MAP_MUL] THEN
    UNDISCH_TAC
     `group_homomorphism(G,general_linear_group B) (M:C->F^N^N)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(pre:C->E^N^N) (group_id G) = ring_matrix_1 Tm`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`Tm:E ring`; `B:F ring`; `iota:E->F`]
      RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_SIMP_TAC[GROUP_ID; RING_MATRIX_1;
                 ISPECL [`Tm:E ring`; `B:F ring`; `iota:E->F`]
                   RING_MATRIX_MAP_1] THEN
    UNDISCH_TAC
     `group_homomorphism(G,general_linear_group B) (M:C->F^N^N)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `pre:C->E^N^N` THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
               GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  X_GEN_TAC `g:C` THEN DISCH_TAC THEN
  REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
  EXISTS_TAC `ring_matrix_det Tm ((pre:C->E^N^N) (group_inv G g))` THEN
  REWRITE_TAC[RING_MATRIX_DET] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_DET_MUL; GROUP_INV] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`g:C`; `group_inv G (g:C)`] o check (fun th ->
    can (find_term ((=) `ring_matrix_mul:(E)ring->E^N^N->E^N^N->E^N^N`))
      (concl th))) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV; RING_MATRIX_DET_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_MATRIX_DET_1]);;

let RING_MATRIX_MAP_RING_COSET_PREIMAGE = prove
 (`!(a:A ring) (b:B ring) (f:A->B) j j' (x:A^N^M) y.
        ring_homomorphism(a,b) f /\ ring_ideal a j /\ ring_ideal b j' /\
        (!t. t IN ring_carrier a /\ f t IN j' ==> t IN j) /\
        ring_matrix a x /\ ring_matrix a y /\
        ring_matrix_map (ring_coset b j') (ring_matrix_map f x) =
        ring_matrix_map (ring_coset b j') (ring_matrix_map f y)
        ==> ring_matrix_map (ring_coset a j) x =
            ring_matrix_map (ring_coset a j) y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  SUBGOAL_THEN `ring_matrix b (ring_matrix_map (f:A->B) (x:A^N^M)) /\
                ring_matrix b (ring_matrix_map f (y:A^N^M))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_RING_COSET_EQ; RING_MATRIX_MAP_COMPONENT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
  ASM_MESON_TAC[RING_SUB]);;

let GALOIS_REP_ADIC_PREIMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tm:E ring) (R:F ring) (iota:E->F) mT mR
    (rT:(B->B)->E^N^N).
        ring_monomorphism(Tm,R) iota /\
        ring_ideal Tm mT /\ adically_complete Tm mT /\
        (!n. FINITE(ring_carrier(quotient_ring Tm (ideal_pow Tm mT n)))) /\
        ring_ideal R mR /\ (!x. x IN mT ==> iota x IN mR) /\
        (!a. a IN ring_carrier R /\ (!n. a IN ideal_pow R mR n)
             ==> a = ring_0 R) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tm) rT /\
        galois_rep_adic (k,l) h R mR (\g. ring_matrix_map iota (rT g))
        ==> galois_rep_adic (k,l) h Tm mT rT`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT]) THEN
  ASM_REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`Tm:E ring`; `R:F ring`; `iota:E->F`; `mT:E->bool`;
                 `mR:F->bool`] COMPLETE_INJECTIVE_PREIMAGE_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num` o SPEC `n:num`) THEN
  UNDISCH_TAC
   `galois_rep_adic (k:A ring,l:B ring) (h:A->B) R mR
      (\g. ring_matrix_map (iota:E->F) ((rT:(B->B)->E^N^N) g))` THEN
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
  DISCH_THEN(MP_TAC o SPEC `N:num` o CONJUNCT2) THEN
  REWRITE_TAC[galois_rep_finite_level; GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:B->B` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix Tm ((rT:(B->B)->E^N^N) g)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(galois_group(k:A ring,l:B ring) (h:A->B),
                         general_linear_group Tm) (rT:(B->B)->E^N^N)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 (MATCH_MP
    RING_HOMOMORPHISM_RING_COSET (ISPECL [`Tm:E ring`; `mT:E->bool`; `n:num`]
      RING_IDEAL_IDEAL_POW)))] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 (MATCH_MP
    RING_HOMOMORPHISM_RING_COSET (ISPECL [`R:F ring`; `mR:F->bool`; `N:num`]
      RING_IDEAL_IDEAL_POW)))] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 (ASSUME
    `ring_homomorphism(Tm:E ring,R:F ring) iota`))] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`Tm:E ring`; `R:F ring`; `iota:E->F`;
                       `ideal_pow Tm mT n:E->bool`;
                       `ideal_pow R mR N:F->bool`]
    RING_MATRIX_MAP_RING_COSET_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; RING_MATRIX_1]);;

let GALOIS_REP_UNRAMIFIED_AT_PREIMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tm:E ring) (R:F ring) (iota:E->F)
    (rT:(B->B)->E^N^N) (M:(B->B)->F^N^N) q.
        ring_monomorphism(Tm,R) iota /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tm) rT /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_map iota (rT g) = M g) /\
        galois_rep_unramified_at (k,l) h (general_linear_group R) M q
        ==> galois_rep_unramified_at (k,l) h (general_linear_group Tm) rT q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:B->B) IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:B->B) IN group_carrier
        (inertia_group (k:A ring,l:B ring) (h:A->B)
                       (subring_generated l v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`Tm:E ring`; `R:F ring`; `iota:E->F`]
    RING_MATRIX_MAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[RING_MATRIX_1] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_SIMP_TAC[ISPECL [`Tm:E ring`; `R:F ring`; `iota:E->F`]
                 RING_MATRIX_MAP_1] THEN
  UNDISCH_TAC
   `group_homomorphism(galois_group(k:A ring,l:B ring) (h:A->B),
                       general_linear_group Tm) (rT:(B->B)->E^N^N)` THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Conjugates. GALOIS_REP_ADIC_EQ: being adic depends only on the values on  *)
(* the Galois group.                                                         *)
(* GALOIS_REP_EQUIV_ADIC: a representation equivalent (galois_rep_equiv,     *)
(* conjugate by an element of GL_n) to an adic one is adic.                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) r'.
        galois_rep_adic (k,l) h a j r /\
        (!g. g IN group_carrier(galois_group(k,l) h) ==> r' g = r g)
        ==> galois_rep_adic (k,l) h a j r'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous;
              galois_rep_finite_level] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `r:(B->B)->R^N^N` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let GALOIS_REP_EQUIV_ADIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r1:(B->B)->R^N^N) r2.
        ring_ideal a j /\ galois_rep_adic (k,l) h a j r1 /\
        galois_rep_equiv (k,l) h a r1 r2
        ==> galois_rep_adic (k,l) h a j r2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous;
              galois_rep_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
    (X_CHOOSE_THEN `c:R^N^N` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))
        ==> (r1:(B->B)->R^N^N) g IN group_carrier(general_linear_group a)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(galois_group(k:A ring,l:B ring) (h:A->B),
                         general_linear_group a) (r1:(B->B)->R^N^N)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))
        ==> (r2:(B->B)->R^N^N) g =
            group_conjugation (general_linear_group a) c (r1 g)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_conjugation; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term ((=) `ring_matrix_inv (a:R ring):R^N^N->R^N^N`))
      (concl th))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `group_conjugation (general_linear_group a) (c:R^N^N) o
                (r1:(B->B)->R^N^N)` THEN
    ASM_SIMP_TAC[o_THM; group_conjugation; GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `general_linear_group(a:R ring):(R^N^N)group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `galois_rep_finite_level:(A)ring#(B)ring->(A->B)->
          ((R->bool)^N^N)group->((B->B)->(R->bool)^N^N)->bool`))
      (concl th))) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group a,
      general_linear_group(quotient_ring a (ideal_pow a j n)))
     (ring_matrix_map (ring_coset (a:R ring) (ideal_pow a j n)):
        R^N^N->(R->bool)^N^N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:B->B` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_group(a:R ring):(R^N^N)group`;
    `general_linear_group(quotient_ring (a:R ring) (ideal_pow a j n)):
       ((R->bool)^N^N)group`;
    `ring_matrix_map (ring_coset (a:R ring) (ideal_pow a j n)):
       R^N^N->(R->bool)^N^N`;
    `c:R^N^N`; `(r1:(B->B)->R^N^N) g`]
   GROUP_HOMOMORPHISM_GROUP_CONJUGATION) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(MESON[GROUP_CONJUGATION_EQ_ID; GROUP_ID]
   `(x:Z) IN group_carrier G
    ==> group_conjugation G x (group_id G) = group_id G`) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o check (fun th ->
      can (find_term ((=) `ring_coset:(R)ring->(R->bool)->R->R->bool`))
        (concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Descent. Let M be adic over R at mR and C an element of GL_n(R) such that *)
(* the entries of C M(g) C^-1 lie in the image of iota. Then there is an     *)
(* adic representation rT over Tm at mT with iota(rT g) = C M(g) C^-1, whose *)
(* traces and determinants map to those of M, unramified wherever M is:      *)
(* GALOIS_REP_ADIC_DESCENT.                                                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_DESCENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tm:E ring) (R:F ring) (iota:E->F) mT mR
    (M:(B->B)->F^N^N) C.
        ring_monomorphism(Tm,R) iota /\
        ring_ideal Tm mT /\ adically_complete Tm mT /\
        (!n. FINITE(ring_carrier(quotient_ring Tm (ideal_pow Tm mT n)))) /\
        ring_ideal R mR /\ (!x. x IN mT ==> iota x IN mR) /\
        (!a. a IN ring_carrier R /\ (!n. a IN ideal_pow R mR n)
             ==> a = ring_0 R) /\
        galois_rep_adic (k,l) h R mR M /\
        C IN group_carrier(general_linear_group R) /\
        (!g i j. g IN group_carrier(galois_group(k,l) h) /\
                 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                 ==> ?t. t IN ring_carrier Tm /\
                         iota t = (ring_matrix_mul R C
                                    (ring_matrix_mul R (M g)
                                      (ring_matrix_inv R C)))$i$j)
        ==> ?rT. galois_rep_adic (k,l) h Tm mT rT /\
                 (!g. g IN group_carrier(galois_group(k,l) h)
                      ==> ring_matrix_map iota (rT g) =
                          ring_matrix_mul R C
                            (ring_matrix_mul R (M g) (ring_matrix_inv R C)) /\
                          iota(ring_matrix_trace Tm (rT g)) =
                          ring_matrix_trace R (M g) /\
                          iota(ring_matrix_det Tm (rT g)) =
                          ring_matrix_det R (M g)) /\
                 (!q. galois_rep_unramified_at (k,l) h
                        (general_linear_group R) M q
                      ==> galois_rep_unramified_at (k,l) h
                            (general_linear_group Tm) rT q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `M' = \g. ring_matrix_mul R C
               (ring_matrix_mul R ((M:(B->B)->F^N^N) g)
                 (ring_matrix_inv R C))` THEN
  SUBGOAL_THEN
   `galois_rep_equiv (k:A ring,l:B ring) (h:A->B) R (M:(B->B)->F^N^N) M'`
  ASSUME_TAC THENL
   [REWRITE_TAC[galois_rep_equiv] THEN EXISTS_TAC `C:F^N^N` THEN
    EXPAND_TAC "M'" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_adic (k:A ring,l:B ring) (h:A->B) R mR (M':(B->B)->F^N^N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_ADIC THEN
    EXISTS_TAC `M:(B->B)->F^N^N` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) (h:A->B)`; `Tm:E ring`;
                 `R:F ring`; `iota:E->F`; `M':(B->B)->F^N^N`]
    GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[galois_rep_adic];
      EXPAND_TAC "M'" THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rT:(B->B)->E^N^N` THEN
    STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Tm:E ring`;
                         `R:F ring`; `iota:E->F`; `mT:E->bool`; `mR:F->bool`;
                         `rT:(B->B)->E^N^N`] GALOIS_REP_ADIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GALOIS_REP_ADIC_EQ THEN
    EXISTS_TAC `M':(B->B)->F^N^N` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix Tm ((rT:(B->B)->E^N^N) g) /\
      ring_matrix R ((M:(B->B)->F^N^N) g)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC
         `group_homomorphism(galois_group(k:A ring,l:B ring) (h:A->B),
                             general_linear_group Tm) (rT:(B->B)->E^N^N)`;
        UNDISCH_TAC
         `galois_rep_adic (k:A ring,l:B ring) (h:A->B) R mR
                          (M:(B->B)->F^N^N)` THEN
        REWRITE_TAC[galois_rep_adic] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(C:F^N^N) IN group_carrier(general_linear_group R)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM(ISPECL [`Tm:E ring`; `R:F ring`; `iota:E->F`]
                        RING_MATRIX_TRACE_MAP);
                 GSYM(ISPECL [`Tm:E ring`; `R:F ring`; `iota:E->F`]
                        RING_MATRIX_DET_MAP)] THEN
    EXPAND_TAC "M'" THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE];
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Tm:E ring`;
                         `R:F ring`; `iota:E->F`; `rT:(B->B)->E^N^N`;
                         `M':(B->B)->F^N^N`; `q:num`]
      GALOIS_REP_UNRAMIFIED_AT_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_EQUIV THEN
    EXISTS_TAC `M:(B->B)->F^N^N` THEN ASM_REWRITE_TAC[]]);;
