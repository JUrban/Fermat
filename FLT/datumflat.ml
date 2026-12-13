(* ========================================================================= *)
(* Local conditions II: a Hecke-Galois datum over T_m is flat at lam when    *)
(* lam does not divide M. ES3 is a hypothesis at the points, in the form of  *)
(* ES0. The file needs FLT/pointtraces.ml, FLT/reduceddisc.ml and            *)
(* FLT/flatrep.ml.                                                           *)
(*                                                                           *)
(*   RING_IDEAL_JOINT_PREIMAGE and POINTS_IDEAL_POW_LEVELS: levels at        *)
(*   jointly injective points of a complete local ring.                      *)
(*                                                                           *)
(*   FLAT_GALOIS_MODULE_JOINT_PREIMAGE_QUOTIENT and                          *)
(*   GALOIS_REP_FLAT_AT_JOINTLY_INJECTIVE_LEVELS: flatness of a              *)
(*   representation from flatness of its base changes to the points.         *)
(*                                                                           *)
(*   GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE and              *)
(*   POINTS_ES3_FLAT_AT: ES3 at the points.                                  *)
(*                                                                           *)
(*   HECKE_LOCAL_ALGEBRA_DATUM_FLAT_AT: a datum over T_m is flat at lam.     *)
(* ========================================================================= *)

needs "FLT/pointtraces.ml";;
needs "FLT/reduceddisc.ml";;
needs "FLT/flatrep.ml";;

(* ------------------------------------------------------------------------- *)
(* Levels at the points. RING_IDEAL_JOINT_PREIMAGE: the elements of T that   *)
(* every chi i maps into an ideal I i form an ideal.                         *)
(* POINTS_IDEAL_POW_LEVELS: let T be complete for an ideal mT with finite    *)
(* quotients T/mT^j, and let chi i : T -> R i be jointly injective ring      *)
(* homomorphisms into Noetherian local rings with chi i(mT) inside the       *)
(* maximal ideals M i. Then for every j there is q such that chi i(t) IN     *)
(* M i^q for all i implies t IN mT^j. The ideals I q of those t decrease,    *)
(* contain mT^q and meet in {0} (KRULL_INTERSECTION_RING_LOCAL in each R i), *)
(* so ADICALLY_COMPLETE_CHEVALLEY applies, as in POINTS_FIBRE_RING_LEVELS.   *)
(* ------------------------------------------------------------------------- *)

let RING_IDEAL_JOINT_PREIMAGE = prove
 (`!(Tr:E ring) (R:num->X ring) (chi:num->E->X) (Iv:num->X->bool) n.
        (!i. i < n
             ==> ring_homomorphism(Tr,R i) (chi i) /\ ring_ideal (R i) (Iv i))
        ==> ring_ideal Tr
              {t | t IN ring_carrier Tr /\ !i. i < n ==> chi i t IN Iv i}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
  SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_homomorphism:(E)ring#(X)ring->(E->X)->bool`))
        (concl th))) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
    `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`);
    MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
    `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`);
    MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
    `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`);
    MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
    `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)] THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_0; IN_RING_IDEAL_NEG; IN_RING_IDEAL_ADD] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let POINTS_IDEAL_POW_LEVELS = prove
 (`!(Tr:E ring) mT (R:num->X ring) (Mx:num->X->bool) (chi:num->E->X) n.
        ring_ideal Tr mT /\ adically_complete Tr mT /\
        (!j. FINITE(ring_carrier(quotient_ring Tr (ideal_pow Tr mT j)))) /\
        (!i. i < n
             ==> ring_homomorphism(Tr,R i) (chi i) /\
                 local_ring (R i) /\ noetherian_ring (R i) /\
                 maximal_ideal (R i) (Mx i) /\
                 (!x. x IN mT ==> chi i x IN Mx i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr)
        ==> !j. ?q. !t. t IN ring_carrier Tr /\
                        (!i. i < n ==> chi i t IN ideal_pow (R i) (Mx i) q)
                        ==> t IN ideal_pow Tr mT j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN
  ABBREV_TAC
   `J = \q. {t:E | t IN ring_carrier Tr /\
                   !i. i < n
                       ==> (chi:num->E->X) i t IN
                           ideal_pow ((R:num->X ring) i)
                                     ((Mx:num->X->bool) i) q}` THEN
  MP_TAC(ISPECL [`Tr:E ring`; `mT:E->bool`; `J:num->E->bool`; `j:num`]
    ADICALLY_COMPLETE_CHEVALLEY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN EXPAND_TAC "J" THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`Tr:E ring`; `R:num->X ring`; `chi:num->E->X`;
           `\i. ideal_pow ((R:num->X ring) i) ((Mx:num->X->bool) i) q`;
           `n:num`] RING_IDEAL_JOINT_PREIMAGE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:E` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`(R:num->X ring) i`; `(Mx:num->X->bool) i`; `q:num`;
           `SUC q`] IDEAL_POW_ANTIMONO) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; MAXIMAL_IMP_RING_IDEAL];
          ARITH_TAC];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]];
      EXISTS_TAC `q:num` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:E` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
        ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `local_ring:(X)ring->bool`)) (concl th))) THEN
      SUBGOAL_THEN `(mT:E->bool) SUBSET ring_carrier Tr` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
           `mT:E->bool`; `q:num`] IDEAL_POW_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ideal_pow ((R:num->X ring) i)
          (ideal_generated (R i) (IMAGE ((chi:num->E->X) i) mT)) q SUBSET
        ideal_pow (R i) ((Mx:num->X->bool) i) q`
      MP_TAC THENL
       [MATCH_MP_TAC IDEAL_POW_MONO THEN
        MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
        ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; MAXIMAL_IMP_RING_IDEAL];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `ideal_generated:(X)ring->(X->bool)->X->bool`))
          (lhs(concl th)))) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `y:E` THEN DISCH_TAC THEN
        MATCH_MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`;
                             `(chi:num->E->X) i`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x:E` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `INTERS {(J:num->E->bool) q | q IN (:num)} = {ring_0 Tr}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_GSPEC; IN_UNIV; IN_SING] THEN
    X_GEN_TAC `x:E` THEN EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_0:(E)ring->E`)) (concl th) &&
        not(can (find_term ((=) `ideal_pow:(E)ring->(E->bool)->num->E->bool`))
              (concl th)))) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `local_ring:(X)ring->bool`)) (concl th))) THEN
      MP_TAC(ISPECL [`(R:num->X ring) i`; `(Mx:num->X->bool) i`]
        KRULL_INTERSECTION_RING_LOCAL) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN
      REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_GSPEC; IN_UNIV; IN_SING] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `q:num` THEN
      REWRITE_TAC[RING_0] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `local_ring:(X)ring->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
        `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)] THEN
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SETADD_LZERO; RING_IDEAL_IMP_SUBSET;
               RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(X_CHOOSE_TAC `q:num`) THEN EXISTS_TAC `q:num` THEN
  X_GEN_TAC `t:E` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  EXPAND_TAC "J" THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Flatness from the points (with levels in place of a finite index;         *)
(* GALOIS_REP_FLAT_AT_JOINT is the case of two maps into finite rings).      *)
(* FLAT_GALOIS_MODULE_JOINT_PREIMAGE_QUOTIENT: for n > 0 ring homomorphisms  *)
(* chi i : T -> R i and ideals I i, if every level module (R i/I i)^N with   *)
(* the action of chi i(rT) is flat, so is (T/I)^N for I the joint preimage   *)
(* of the I i: it embeds equivariantly in the product                        *)
(* (FLAT_GALOIS_MODULE_PRODUCT, FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE).    *)
(* GALOIS_REP_FLAT_AT_JOINTLY_INJECTIVE_LEVELS: let T be local and           *)
(* Noetherian with T/mT finite, the chi i with levels as above, and every    *)
(* R i/M i^q finite. If every base change chi i(rT) is flat at p, so is rT.  *)
(* An ideal J of finite index contains some mT^j                             *)
(* (IDEAL_POW_SUBSET_FINITE_QUOTIENT), hence the joint preimage I q of the   *)
(* M i^q, and (T/J)^N is pushed forward from (T/I q)^N                       *)
(* (FLAT_GALOIS_MODULE_FREE_PUSHFORWARD).                                    *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_JOINT_PREIMAGE_QUOTIENT = prove
 (`!(l:B ring) (Tr:E ring) (R:num->X ring) (Iv:num->X->bool) (chi:num->E->X)
    n (rT:(B->B)->E^N^N) p.
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        ~(n = 0) /\
        (!i. i < n
             ==> ring_homomorphism(Tr,R i) (chi i) /\
                 ring_ideal (R i) (Iv i) /\
                 flat_galois_module
                   (subring_generated l (rat_localized_at l p),l) (\x. x)
                   (FST(free_module (quotient_ring (R i) (Iv i))
                                    {j | j < dimindex(:N)}))
                   (matrix_action (quotient_ring (R i) (Iv i))
                      (\g. ring_matrix_map (ring_coset (R i) (Iv i))
                             (ring_matrix_map (chi i) (rT g))))) /\
        (!g. g IN group_carrier
                   (galois_group
                     (subring_generated l (rat_localized_at l p),l) (\x. x))
             ==> ring_matrix Tr (rT g))
        ==> flat_galois_module
              (subring_generated l (rat_localized_at l p),l) (\x. x)
              (FST(free_module
                    (quotient_ring Tr
                      {t | t IN ring_carrier Tr /\
                           !i. i < n ==> chi i t IN Iv i})
                    {j | j < dimindex(:N)}))
              (matrix_action
                 (quotient_ring Tr
                   {t | t IN ring_carrier Tr /\ !i. i < n ==> chi i t IN Iv i})
                 (\g. ring_matrix_map
                        (ring_coset Tr
                          {t | t IN ring_carrier Tr /\
                               !i. i < n ==> chi i t IN Iv i})
                        (rT g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Iq = {t:E | t IN ring_carrier Tr /\
                !i. i < n ==> (chi:num->E->X) i t IN (Iv:num->X->bool) i}` THEN
  SUBGOAL_THEN `ring_ideal Tr (Iq:E->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Iq" THEN
    MATCH_MP_TAC(ISPECL [`Tr:E ring`; `R:num->X ring`]
      RING_IDEAL_JOINT_PREIMAGE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_homomorphism(quotient_ring Tr Iq,
                              quotient_ring ((R:num->X ring) i)
                                            ((Iv:num->X->bool) i))
              (ring_quotient_lift Tr (Iq:E->bool)
                 (ring_coset (R i) (Iv i) o (chi:num->E->X) i)) /\
            (!x. x IN ring_carrier Tr
                 ==> ring_quotient_lift Tr Iq (ring_coset (R i) (Iv i) o chi i)
                       (ring_coset Tr Iq x) =
                     ring_coset (R i) (Iv i) (chi i x)) /\
            (!g v. ring_matrix Tr ((rT:(B->B)->E^N^N) g) /\
                   v IN group_carrier
                         (FST(free_module (quotient_ring Tr Iq)
                                          {i | i < dimindex(:N)}))
                   ==> residue_vector (dimindex(:N))
                         (ring_quotient_lift Tr Iq
                            (ring_coset (R i) (Iv i) o chi i))
                         (matrix_action (quotient_ring Tr Iq)
                           (\g. ring_matrix_map (ring_coset Tr Iq) (rT g))
                           g v) =
                       matrix_action (quotient_ring (R i) (Iv i))
                         (\g. ring_matrix_map (ring_coset (R i) (Iv i))
                                (ring_matrix_map (chi i) (rT g))) g
                         (residue_vector (dimindex(:N))
                           (ring_quotient_lift Tr Iq
                              (ring_coset (R i) (Iv i) o chi i)) v))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MATRIX_ACTION_QUOTIENT_MAP THEN ASM_SIMP_TAC[] THEN
    EXPAND_TAC "Iq" THEN SIMP_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
    `\x:B. x`;
    `product_group {i:num | i < n}
       (\i. FST(free_module (quotient_ring ((R:num->X ring) i)
                                          ((Iv:num->X->bool) i))
                            {j | j < dimindex(:N)}))`;
    `\g x. RESTRICTION {i:num | i < n}
             (\i. matrix_action (quotient_ring ((R:num->X ring) i)
                                               ((Iv:num->X->bool) i))
                    (\g. ring_matrix_map (ring_coset (R i) (Iv i))
                           (ring_matrix_map ((chi:num->E->X) i)
                              ((rT:(B->B)->E^N^N) g)))
                    g ((x:num->num->X->bool) i))`;
    `FST(free_module (quotient_ring Tr (Iq:E->bool)) {j | j < dimindex(:N)})`;
    `matrix_action (quotient_ring Tr (Iq:E->bool))
       (\g. ring_matrix_map (ring_coset Tr Iq) ((rT:(B->B)->E^N^N) g))`;
    `\v:num->E->bool.
       RESTRICTION {i:num | i < n}
         (\i. residue_vector (dimindex(:N))
                (ring_quotient_lift Tr (Iq:E->bool)
                   (ring_coset ((R:num->X ring) i) ((Iv:num->X->bool) i) o
                    (chi:num->E->X) i)) v)`]
   FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
      `\x:B. x`; `{i:num | i < n}`;
      `\i. FST(free_module (quotient_ring ((R:num->X ring) i)
                                         ((Iv:num->X->bool) i))
                           {j | j < dimindex(:N)})`;
      `\i. matrix_action (quotient_ring ((R:num->X ring) i)
                                        ((Iv:num->X->bool) i))
             (\g. ring_matrix_map (ring_coset (R i) (Iv i))
                    (ring_matrix_map ((chi:num->E->X) i)
                       ((rT:(B->B)->E^N^N) g)))`]
     FLAT_GALOIS_MODULE_PRODUCT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INCLUSION; FINITE_NUMSEG_LT;
                 IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `0` THEN ASM_ARITH_TAC;
    REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM_COMPONENTWISE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ETA_AX] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `i:num < n`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `residue_vector:num->((E->bool)->X->bool)->
                    (num->E->bool)->num->X->bool`)) (concl th))) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP
        (ISPEC `dimindex(:N)` RESIDUE_VECTOR_RING_HOMOMORPHISM)) THEN
      SIMP_TAC[MODULE_HOMOMORPHISM_GEN; FST];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:num->E->bool`; `w:num->E->bool`] THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; RESTRICTION_EXTENSION] THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `{j:num | j < dimindex(:N)}` THEN
    ASM_REWRITE_TAC[MESON[IN]
     `!s (f:num->E->bool). f IN EXTENSIONAL s <=> EXTENSIONAL s f`] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP (SPEC `j:num` (ASSUME
     `!i. i < dimindex(:N)
          ==> (w:num->E->bool) i IN
              ring_carrier(quotient_ring Tr (Iq:E->bool))`))
     (ASSUME `j < dimindex(:N)`)) THEN
    MP_TAC(MATCH_MP (SPEC `j:num` (ASSUME
     `!i. i < dimindex(:N)
          ==> (v:num->E->bool) i IN
              ring_carrier(quotient_ring Tr (Iq:E->bool))`))
     (ASSUME `j < dimindex(:N)`)) THEN
    REWRITE_TAC[MATCH_MP QUOTIENT_RING_CARRIER
      (ASSUME `ring_ideal Tr (Iq:E->bool)`); IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:E` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:E` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_COSET_EQ] THEN
    EXPAND_TAC "Iq" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_SUB] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "residue_vector"))
        (concl th) &&
      not(can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "matrix_action"))
        (concl th)))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; residue_vector; RESTRICTION_EXTENSION;
                    o_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "residue_vector"))
          (concl th))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "flat_galois_module"))
          (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(chi:num->E->X) i a IN ring_carrier ((R:num->X ring) i) /\
      chi i b IN ring_carrier (R i)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ;
                 MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
                  `ring_homomorphism(Tr,(R:num->X ring) i)
                                    ((chi:num->E->X) i)`)];
    MAP_EVERY X_GEN_TAC [`g:B->B`; `x:num->E->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^N^N) g)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`quotient_ring Tr (Iq:E->bool)`;
        `\g. ring_matrix_map (ring_coset Tr (Iq:E->bool))
               ((rT:(B->B)->E^N^N) g)`; `g:B->B`]
        MODULE_HOMOMORPHISM_MATRIX_ACTION) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
        EXISTS_TAC `Tr:E ring` THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN SET_TAC[];
        REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                                   fst(dest_const t) = "residue_vector"))
            (concl th))) THEN
      ASM_SIMP_TAC[]]]);;

let GALOIS_REP_FLAT_AT_JOINTLY_INJECTIVE_LEVELS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) mT (R:num->X ring)
    (Mx:num->X->bool) (chi:num->E->X) n (rT:(B->B)->E^N^N) p.
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        local_ring Tr /\ noetherian_ring Tr /\ proper_ideal Tr mT /\
        FINITE(ring_carrier(quotient_ring Tr mT)) /\
        (!i. i < n
             ==> ring_homomorphism(Tr,R i) (chi i) /\
                 ring_ideal (R i) (Mx i) /\
                 (!q. FINITE(ring_carrier
                        (quotient_ring (R i) (ideal_pow (R i) (Mx i) q)))) /\
                 galois_rep_flat_at (k,l) h (R i) (Mx i)
                   (\g. ring_matrix_map (chi i) (rT g)) p) /\
        (!j. ?q. !t. t IN ring_carrier Tr /\
                     (!i. i < n ==> chi i t IN ideal_pow (R i) (Mx i) q)
                     ==> t IN ideal_pow Tr mT j) /\
        (!g. g IN group_carrier
                   (galois_group
                     (subring_generated l (rat_localized_at l p),l) (\x. x))
             ==> ring_matrix Tr (rT g))
        ==> galois_rep_flat_at (k,l) h Tr mT rT p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_flat_at] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `J:E->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal Tr (mT:E->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:num` &&
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "ideal_pow"))
        (concl th))) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; LT] THEN STRIP_TAC THEN
    UNDISCH_TAC `proper_ideal Tr (mT:E->bool)` THEN
    REWRITE_TAC[proper_ideal; PSUBSET] THEN
    ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET_ANTISYM; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `mT:E->bool`; `J:E->bool`]
    IDEAL_POW_SUBSET_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k0:num`) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `q:num` o SPEC `k0:num` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:num` &&
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "ideal_pow"))
        (concl th))) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `Tr:E ring`; `R:num->X ring`;
                 `\i. ideal_pow ((R:num->X ring) i) ((Mx:num->X->bool) i) q`;
                 `chi:num->E->X`; `n:num`; `rT:(B->B)->E^N^N`; `p:num`]
    FLAT_GALOIS_MODULE_JOINT_PREIMAGE_QUOTIENT) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "flat_galois_module"))
          (concl th))) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  ABBREV_TAC
   `Iq = {t:E | t IN ring_carrier Tr /\
                !i. i < n ==> (chi:num->E->X) i t IN
                              ideal_pow ((R:num->X ring) i)
                                        ((Mx:num->X->bool) i) q}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_ideal Tr (Iq:E->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Iq" THEN
    MP_TAC(ISPECL [`Tr:E ring`; `R:num->X ring`; `chi:num->E->X`;
           `\i. ideal_pow ((R:num->X ring) i) ((Mx:num->X->bool) i) q`;
           `n:num`] RING_IDEAL_JOINT_PREIMAGE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Iq:E->bool) SUBSET J` ASSUME_TAC THENL
   [EXPAND_TAC "Iq" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `Tr:E ring`; `\x:E. x`; `Iq:E->bool`;
                 `J:E->bool`; `rT:(B->B)->E^N^N`]
    MATRIX_ACTION_QUOTIENT_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; RING_MATRIX_MAP_ID] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `fj = ring_quotient_lift Tr (Iq:E->bool) (ring_coset Tr J o (\x:E. x))` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
    `\x:B. x`; `dimindex(:N)`; `quotient_ring Tr (Iq:E->bool)`;
    `quotient_ring Tr (J:E->bool)`; `fj:(E->bool)->E->bool`;
    `matrix_action (quotient_ring Tr (Iq:E->bool))
       (\g. ring_matrix_map (ring_coset Tr Iq) ((rT:(B->B)->E^N^N) g))`;
    `matrix_action (quotient_ring Tr (J:E->bool))
       (\g. ring_matrix_map (ring_coset Tr J) ((rT:(B->B)->E^N^N) g))`]
   FLAT_GALOIS_MODULE_FREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  CONJ_TAC THEN X_GEN_TAC `g:B->B` THENL
   [DISCH_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `Tr:E ring` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN SET_TAC[];
    X_GEN_TAC `v:num->E->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ES3 at the points.                                                        *)
(* GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE: if chi(mT) SUBSET *)
(* M for maximal ideals mT and M, the residual of the base change of rT      *)
(* along chi is the base change of the residual of rT along the induced map  *)
(* T/mT -> R/M, so it is absolutely irreducible when the residual of rT is   *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE). POINTS_ES3_FLAT_AT: ES3  *)
(* at the points, in the form of ES0. Suppose that, for every coefficient    *)
(* ring a with the side conditions of ES0 and al = chi o Ttl, every adic rho *)
(* over a with absolutely irreducible residual and the ES0 Frobenius         *)
(* charpolys is flat at lam when lam does not divide M. Then it applies to   *)
(* the base changes of rT to jointly injective DVR points of T, and rT is    *)
(* flat at lam.                                                              *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) mT (R:X ring) Mx (chi:E->X)
    (rT:(B->B)->E^N^N).
        ring_homomorphism(Tr,R) chi /\ maximal_ideal Tr mT /\
        maximal_ideal R Mx /\ (!x. x IN mT ==> chi x IN Mx) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        galois_rep_absolutely_irreducible (k,l) h (quotient_ring Tr mT)
          (\g. ring_matrix_map (ring_coset Tr mT) (rT g))
        ==> galois_rep_absolutely_irreducible (k,l) h (quotient_ring R Mx)
              (\g. ring_matrix_map (ring_coset R Mx)
                     (ring_matrix_map chi (rT g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal Tr (mT:E->bool) /\ ring_ideal R (Mx:X->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(quotient_ring Tr (mT:E->bool)) /\
    field(quotient_ring R (Mx:X->bool))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `R:X ring`; `chi:E->X`; `mT:E->bool`;
                 `Mx:X->bool`; `rT:(B->B)->E^N^N`]
    MATRIX_ACTION_QUOTIENT_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = ring_quotient_lift Tr (mT:E->bool) (ring_coset R (Mx:X->bool) o
                                            (chi:E->X))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(k,l) (h:A->B),
                       general_linear_group(quotient_ring Tr (mT:E->bool)))
      (\g. ring_matrix_map (ring_coset Tr mT) ((rT:(B->B)->E^N^N) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `Tr:E ring`;
                         `quotient_ring Tr (mT:E->bool)`;
                         `ring_coset Tr (mT:E->bool)`; `rT:(B->B)->E^N^N`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `quotient_ring R (Mx:X->bool)`;
    `\g. ring_matrix_map (f:(E->bool)->X->bool)
           (ring_matrix_map (ring_coset Tr (mT:E->bool))
              ((rT:(B->B)->E^N^N) g))`]
    GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_CHARPOLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`;
                         `quotient_ring Tr (mT:E->bool)`;
                         `quotient_ring R (Mx:X->bool)`;
                         `f:(E->bool)->X->bool`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `R:X ring`;
                         `quotient_ring R (Mx:X->bool)`;
                         `ring_coset R (Mx:X->bool)`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    MATCH_MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `Tr:E ring`;
                         `R:X ring`; `chi:E->X`]
      GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `quotient_ring Tr (mT:E->bool)`;
      `quotient_ring R (Mx:X->bool)`; `f:(E->bool)->X->bool`]
      GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^N^N) g)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(galois_group(k,l) (h:A->B),general_linear_group Tr)
          (rT:(B->B)->E^N^N)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `ring_coset R (Mx:X->bool) o (chi:E->X)`;
                   `f:(E->bool)->X->bool`; `ring_coset Tr (mT:E->bool)`;
                   `(rT:(B->B)->E^N^N) g`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `ring_coset R (Mx:X->bool) o (chi:E->X)`;
                   `ring_coset R (Mx:X->bool)`; `chi:E->X`;
                   `(rT:(B->B)->E^N^N) g`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    ASM_SIMP_TAC[o_THM]]);;

let POINTS_ES3_FLAT_AT = prove
 (`!(k:Q ring) (O:B ring) (kf:K ring) (pl:B->K) (HA:A ring) (Tr:E ring)
    (pT:E->K) (pr:A->E) (Ttl:num->A) (rT:(Q->Q)->E^2^2) M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        residue_map (O,kf) pl /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        residue_map (Tr,kf) pT /\ noetherian_ring Tr /\
        adically_complete Tr (ring_kernel (Tr,kf) pT) /\
        FINITE(ring_carrier kf) /\
        ring_homomorphism(HA,Tr) pr /\
        (!p. Ttl p IN ring_carrier HA) /\
        galois_rep_adic (subfield_generated k {},k) I
          Tr (ring_kernel (Tr,kf) pT) rT /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring Tr (ring_kernel (Tr,kf) pT))
          (\g. ring_matrix_map (ring_coset Tr (ring_kernel (Tr,kf) pT))
                 (rT g)) /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace Tr (rT f) = pr (Ttl p) /\
                ring_matrix_det Tr (rT f) = ring_of_num Tr p) /\
        (?n (A:num->P ring) hA chi.
            (!i. i < n
                 ==> DVR(A i) /\
                     (?Mi. maximal_ideal (A i) Mi /\
                           adically_complete (A i) Mi /\
                           FINITE(ring_carrier(quotient_ring (A i) Mi))) /\
                     ring_char(A i) = 0 /\
                     ring_homomorphism(O,A i) (hA i) /\
                     (!c. c IN ring_carrier O /\ ring_unit (A i) (hA i c)
                          ==> ring_unit O c) /\
                     ring_homomorphism(Tr,A i) (chi i) /\
                     (!x. x IN ring_carrier Tr /\ ring_unit (A i) (chi i x)
                          ==> ring_unit Tr x)) /\
            (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (A i))
                 ==> x = ring_0 Tr)) /\
        (!(a:P ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->P^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  galois_rep_absolutely_irreducible
                    (subfield_generated k {},k) I
                    (quotient_ring a j)
                    (\g. ring_matrix_map (ring_coset a j) (rho g)) /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p)
                  ==> ~(lam divides M)
                      ==> galois_rep_flat_at
                            (subfield_generated k {},k) I a j rho
                            lam) /\
        prime lam /\ ~(lam divides M)
        ==> galois_rep_flat_at (subfield_generated k {},k) I
              Tr (ring_kernel (Tr,kf) pT) rT lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Mx:num->P->bool` STRIP_ASSUME_TAC o
    REWRITE_RULE[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM;
                 RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
      can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
  SUBGOAL_THEN `field(k:Q ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(Tr:E ring,kf:K ring) pT` ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_MAXIMAL_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal Tr (ring_kernel (Tr:E ring,kf:K ring) pT)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. FINITE(ring_carrier(quotient_ring Tr
           (ideal_pow Tr (ring_kernel (Tr:E ring,kf:K ring) pT) j)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RESIDUE_MAP_FINITE_QUOTIENT_IDEAL_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_homomorphism(Tr,(A:num->P ring) i) ((chi:num->E->P) i) /\
            local_ring (A i) /\ noetherian_ring (A i) /\
            maximal_ideal (A i) ((Mx:num->P->bool) i) /\
            (!x. x IN ring_kernel (Tr:E ring,kf:K ring) pT
                 ==> chi i x IN Mx i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
        can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `local_ring((A:num->P ring) i) /\ noetherian_ring (A i)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`(A:num->P ring) i`; `(Mx:num->P->bool) i`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; ring_kernel] THEN
    X_GEN_TAC `x:E` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `kf:K ring`; `pT:E->K`; `x:E`]
      RESIDUE_MAP_UNIT) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`;
                 `A:num->P ring`; `Mx:num->P->bool`; `chi:num->E->P`;
                 `n:num`] POINTS_IDEAL_POW_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
    `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) pT`;
    `A:num->P ring`; `Mx:num->P->bool`; `chi:num->E->P`; `n:num`;
    `rT:(Q->Q)->E^2^2`; `lam:num`]
   GALOIS_REP_FLAT_AT_JOINTLY_INJECTIVE_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RESIDUE_MAP_IMP_LOCAL_RING];
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL];
    FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "FINITE"))
        (concl th))) THEN
    ASM_SIMP_TAC[IDEAL_POW_1];
    ALL_TAC;
    MP_TAC(ISPECL [`k:Q ring`; `lam:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `g:Q->Q` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `galois_rep_adic (subfield_generated k {},k) I
        (Tr:E ring) (ring_kernel (Tr,kf:K ring) (pT:E->K))
        (rT:(Q->Q)->E^2^2)` THEN
    REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
      FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
      can (find_term ((=) `hA:num->B->P`)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `local_ring:(P)ring->bool`)) (concl th) &&
      not(can (find_term ((=) `hA:num->B->P`)) (concl th)))) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num ((A:num->P ring) i) lam IN (Mx:num->P->bool) i`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(A:num->P ring) i`; `(Mx:num->P->bool) i`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    SUBGOAL_THEN
     `ring_of_num ((A:num->P ring) i) lam =
      (hA:num->B->P) i (ring_of_num O lam)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num O lam:B` o check (fun th ->
        can (find_term ((=) `hA:num->B->P`)) (concl th) &&
        can (find_term ((=) `ring_unit (O:B ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `ring_of_num O lam:B`]
      RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[RING_OF_NUM] THEN
    UNDISCH_TAC
     `ring_of_num (O:B ring) lam IN ring_kernel (O,kf) (pl:B->K)` THEN
    SIMP_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
     [`(A:num->P ring) i`; `(Mx:num->P->bool) i`;
       `\p. (chi:num->E->P) i ((pr:A->E) ((Ttl:num->A) p))`;
       `(chi:num->E->P) i o (pr:A->E)`] o
    check (fun th ->
      can (find_term ((=) `DVR:(P)ring->bool`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "galois_rep_flat_at"))
        (concl th))) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC
       `\g. ring_matrix_map ((chi:num->E->P) i) ((rT:(Q->Q)->E^2^2) g)`)] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
       [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
         `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
         `(A:num->P ring) i`; `(Mx:num->P->bool) i`; `(chi:num->E->P) i`;
         `rT:(Q->Q)->E^2^2`] GALOIS_REP_ADIC_BASE_CHANGE) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    MATCH_MP_TAC(ISPECL
       [`subfield_generated (k:Q ring) {}`; `k:Q ring`; `I:Q->Q`;
        `Tr:E ring`; `ring_kernel (Tr:E ring,kf:K ring) (pT:E->K)`;
        `(A:num->P ring) i`; `(Mx:num->P->bool) i`; `(chi:num->E->P) i`;
        `rT:(Q->Q)->E^2^2`]
       GALOIS_REP_RESIDUAL_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[galois_rep_adic];
    MAP_EVERY X_GEN_TAC [`p:num`; `v:Q->bool`; `m:Q->bool`; `f:Q->Q`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix (Tr:E ring) ((rT:(Q->Q)->E^2^2) f)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(f:Q->Q) IN group_carrier
          (galois_group(subfield_generated (k:Q ring) {},k) I)`
      MP_TAC THENL
       [UNDISCH_TAC
         `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                          (f:Q->Q)` THEN
        SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      UNDISCH_TAC
       `galois_rep_adic (subfield_generated k {},k) I
          (Tr:E ring) (ring_kernel (Tr,kf:K ring) (pT:E->K))
          (rT:(Q->Q)->E^2^2)` THEN
      REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ISPECL
       [`Tr:E ring`; `(A:num->P ring) i`; `(chi:num->E->P) i`]
      RING_MATRIX_TRACE_MAP;
      ISPECL
       [`Tr:E ring`; `(A:num->P ring) i`; `(chi:num->E->P) i`]
      RING_MATRIX_DET_MAP] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:Q->bool`; `m:Q->bool`;
         `f:Q->Q`] o check (fun th ->
        can (find_term ((=) `rT:(Q->Q)->E^2^2`)) (concl th) &&
        can (find_term ((=) `Ttl:num->A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* A datum over T_m is flat at lam when lam is prime and does not divide M   *)
(* (with ES3 as a hypothesis at the points of                                *)
(* HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED):                    *)
(* HECKE_LOCAL_ALGEBRA_DATUM_FLAT_AT. A datum is here any rT adic over T_m   *)
(* with absolutely irreducible residual and Frobenius traces                 *)
(* hecke_local_projection(Ttl p) and determinants p outside S. T is T_m, so  *)
(* ES3 applies to the given datum directly, without ES0, H2 or lam <> 2.     *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_ALGEBRA_DATUM_FLAT_AT = prove
 (`!(k:Q ring) (O:B ring) (HA:A ring) (kf:K ring) (pl:B->K) (theta:A->K)
    mb (w:num->A) (Ttl:num->A)
    (rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2) M S lam.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        residue_map (O,kf) pl /\ DVR O /\
        adically_complete O (ring_kernel (O,kf) pl) /\
        FINITE(ring_carrier kf) /\ ring_char O = 0 /\
        ring_of_num O lam IN ring_kernel (O,kf) pl /\
        ring_homomorphism(HA,kf) theta /\
        free_basis (integer_ring,HA) (ring_of_int HA) mb w /\
        (!x. ring_nilpotent HA x ==> x = ring_0 HA) /\
        (!p. Ttl p IN ring_carrier HA) /\
        galois_rep_adic (subfield_generated k {},k) I
          (hecke_local_algebra O HA kf pl theta)
          (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                       (hecke_local_residue O HA kf pl theta)) rT /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring (hecke_local_algebra O HA kf pl theta)
             (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                          (hecke_local_residue O HA kf pl theta)))
          (\g. ring_matrix_map
                 (ring_coset (hecke_local_algebra O HA kf pl theta)
                    (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                                 (hecke_local_residue O HA kf pl theta)))
                 (rT g)) /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                hecke_local_projection O HA kf pl theta (Ttl p) /\
                ring_matrix_det (hecke_local_algebra O HA kf pl theta)
                  (rT f) =
                ring_of_num (hecke_local_algebra O HA kf pl theta) p) /\
        (!(a:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)
             ring) j al chi.
            DVR a /\ maximal_ideal a j /\ adically_complete a j /\
            FINITE(ring_carrier(quotient_ring a j)) /\ ring_char a = 0 /\
            ring_of_num a lam IN j /\
            ring_homomorphism(HA,a) chi /\ (!p. al p = chi(Ttl p))
            ==> !(rho:(Q->Q)->
                       (((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
                        ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)
                        ->bool)^2^2).
                  galois_rep_adic (subfield_generated k {},k) I
                    a j rho /\
                  galois_rep_absolutely_irreducible
                    (subfield_generated k {},k) I
                    (quotient_ring a j)
                    (\g. ring_matrix_map (ring_coset a j) (rho g)) /\
                  (!p v m f.
                      prime p /\ ~(p divides M) /\ ~(p IN S) /\
                      valuation_lies_over k (v,m) p /\
                      is_frobenius_at (subfield_generated k {},k) I
                        (v,m) p f
                      ==> ring_matrix_trace a (rho f) = al p /\
                          ring_matrix_det a (rho f) = ring_of_num a p)
                  ==> ~(lam divides M)
                      ==> galois_rep_flat_at
                            (subfield_generated k {},k) I a j rho
                            lam) /\
        prime lam /\ ~(lam divides M)
        ==> galois_rep_flat_at (subfield_generated k {},k) I
              (hecke_local_algebra O HA kf pl theta)
              (ring_kernel (hecke_local_algebra O HA kf pl theta,kf)
                           (hecke_local_residue O HA kf pl theta)) rT lam`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (O:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID_IMP_NOETHERIAN_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`] HECKE_LOCAL_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `IMAGE (w:num->A) {i | i < mb}` THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC FREE_BASIS_IMP_MODULE_BASIS THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:Q ring`; `O:B ring`; `kf:K ring`; `pl:B->K`; `HA:A ring`;
    `hecke_local_algebra (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `hecke_local_residue (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `hecke_local_projection (O:B ring) (HA:A ring) (kf:K ring) pl theta`;
    `Ttl:num->A`;
    `rT:(Q->Q)->(((B#A->int)->bool)#((B#A->int)->bool)->bool)^2^2`;
    `M:num`; `S:num->bool`; `lam:num`]
   (INST_TYPE [`:(((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)#
              ((((B#A->int)->bool)#((B#A->int)->bool)->bool)->bool)->bool)`,
               `:P`]
     POINTS_ES3_FLAT_AT)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:B ring`; `HA:A ring`; `kf:K ring`; `pl:B->K`;
                 `theta:A->K`; `mb:num`; `w:num->A`]
    HECKE_LOCAL_ALGEBRA_POINTS_JOINTLY_INJECTIVE_REDUCED) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  SIMP_TAC[] THEN MESON_TAC[]);;
