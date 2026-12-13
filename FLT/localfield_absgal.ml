(* ========================================================================= *)
(* Local fields, the absolute Galois group of Q_p through the decomposition  *)
(* group D_V of an algebraic closure (FLT/qbar.ml): D_V is isomorphic to     *)
(* the inverse limit, over the finite Galois subfields e, of the Galois      *)
(* groups of the completed fields L_{Q_e} over K_p                           *)
(* (QBAR_DECOMPOSITION_GROUP_INVERSE_LIMIT), and with the Krull topology on  *)
(* D_V and the profinite topology on the limit the isomorphism is a          *)
(* homeomorphism (QBAR_DECOMPOSITION_GROUP_INVERSE_LIMIT_HOMEOMORPHIC).      *)
(* Section 1 makes the completed fields functorial in the Dedekind           *)
(* extension: completion of a monomorphism is a monomorphism                 *)
(* (DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM), it induces a            *)
(* monomorphism of the completed fields                                      *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP), these maps compose in towers        *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE), they commute with the       *)
(* embeddings of the fraction fields                                         *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING) and with compatible        *)
(* automorphisms (ADIC_COMPLETION_FIELD_AUTOMORPHISM_TOWER). Section 2       *)
(* places this in the setting of FLT/qbar.ml: for each finite Galois         *)
(* subfield e, restriction to e followed by the isomorphism of               *)
(* FLT/localfield_galois.ml is an epimorphism from D_V onto the local        *)
(* Galois group (QBAR_DECOMPOSITION_LOCAL_GALOIS), and for e SUBSET e' these *)
(* epimorphisms commute with the embedding L_{Q_e} -> L_{Q_e'}               *)
(* (QBAR_LOCAL_GALOIS_TOWER). Section 3 defines the transition maps of the   *)
(* local Galois groups by restriction through these embeddings               *)
(* (QBAR_LOCAL_GALOIS_RESTRICTION) and proves the isomorphism. Section 4     *)
(* shows that K_p is a copy of Q_p: padic_number_field p is isomorphic to    *)
(* it, compatibly with the embeddings of the integers                        *)
(* (QBAR_PRIME_FIELD_COMPLETION_PADIC).                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 14 theorems of this file are kept.   *)

needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "FLT/localfield_galois.ml";;
needs "FLT/infgalois.ml";;
needs "FLT/qbar.ml";;

(* ------------------------------------------------------------------------- *)
(* Towers of completions. For a monomorphism g : r -> s of Dedekind domains, *)
(* a nonzero prime Q of s with nonzero contraction P,                        *)
(* adic_completion_ring_hom s Q g is a monomorphism O_P -> O_Q, since every  *)
(* nonzero element of O_P is the image of a power of a uniformizer times a   *)
(* unit. So the induced map of fraction fields K_P -> L_Q is a monomorphism  *)
(* extending it, with K_P and L_Q fraction fields of O_P and O_Q             *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP). For r -> s -> t these maps compose  *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE), and for fraction fields k0  *)
(* of r and k1 of s with a homomorphism k0 -> k1 extending g, the embeddings *)
(* k0 -> K_P and k1 -> L_Q commute with it and the induced map               *)
(* (DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING). Finally, automorphisms f  *)
(* of s and f' of s' with f' o g = g o f on s, preserving Q and Q', induce   *)
(* automorphisms of L_Q and L_Q' that commute with the embedding L_Q -> L_Q' *)
(* (ADIC_COMPLETION_FIELD_AUTOMORPHISM_TOWER).                               *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM = prove
 (`!r s (g:A->B) Q P.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r})
        ==> ring_monomorphism
             (adic_completion_ring r P,adic_completion_ring s Q)
             (adic_completion_ring_hom s Q g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT DISCH_TAC THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(r,s) (g:A->B)`)) THEN
  SUBGOAL_THEN
   `prime_ideal r (P:A->bool) /\ ring_ideal r P /\ ring_ideal s (Q:B->bool) /\
    IMAGE (g:A->B) P SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN EXPAND_TAC "P" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Gi")) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_EXISTS_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `p:A`]
    DEDEKIND_UNIFORMIZER_CRITERION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `p:A`]
    ADIC_COMPLETION_UNIFORMIZER_ORDER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN; DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL]
    THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "ord" o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `(p:A) IN ring_carrier r /\ ~(p = ring_0 r) /\
    (g:A->B) p IN ring_carrier s /\ ~(g p = ring_0 s)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `(p:A) IN P` THEN EXPAND_TAC "P" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(ring_0 r IN ideal_pow r (P:A->bool) 2)` THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
                  (ASSUME `ring_homomorphism(r,s) (g:A->B)`);
                 MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)
                  (ASSUME `ring_monomorphism(r,s) (g:A->B)`)];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `x:num->A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `x = ring_0(adic_completion_ring r (P:A->bool))` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ord" (MP_TAC o C MATCH_MP (CONJ
   (ASSUME `(x:num->A->bool) IN ring_carrier(adic_completion_ring r P)`)
   (ASSUME `~((x:num->A->bool) = ring_0(adic_completion_ring r P))`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:num->A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `integral_domain(adic_completion_ring s (Q:B->bool)) /\
    integral_domain(s:B ring) /\
    ring_unit (adic_completion_ring s (Q:B->bool))
              (adic_completion_ring_hom s Q (g:A->B) u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adic_completion_ring r (P:A->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(adic_completion_ring_hom s Q (g:A->B) u =
      ring_0(adic_completion_ring s (Q:B->bool)))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_unit (adic_completion_ring s (Q:B->bool))
                (adic_completion_ring_hom s Q (g:A->B) u)` THEN
    ASM_REWRITE_TAC[RING_UNIT_0] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME t))))
   [`ring_monomorphism(r,adic_completion_ring r P)
                      (adic_completion_ring_map r (P:A->bool))`;
    `ring_monomorphism(s,adic_completion_ring s Q)
                      (adic_completion_ring_map s (Q:B->bool))`] THEN
  UNDISCH_TAC
   `adic_completion_ring_hom s Q (g:A->B) x =
    ring_0(adic_completion_ring s (Q:B->bool))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
    `ring_homomorphism(adic_completion_ring r (P:A->bool),
                       adic_completion_ring s (Q:B->bool))
                      (adic_completion_ring_hom s Q (g:A->B))`);
               RING_POW; RING_UNIT_IN_CARRIER] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(r,s) (g:A->B)`);
               MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)
                (ASSUME `ring_monomorphism(s,adic_completion_ring s Q)
                          (adic_completion_ring_map s (Q:B->bool))`);
               RING_POW; INTEGRAL_DOMAIN_POW_EQ_0; INTEGRAL_DOMAIN_MUL_EQ_0;
               RING_UNIT_IN_CARRIER]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_MAP = prove
 (`!r s (g:A->B) Q P k l h.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {x | x IN ring_carrier r /\ g x IN Q} /\ ~(P = {ring_0 r}) /\
        k = fraction_ring(adic_completion_ring r P) /\
        l = fraction_ring(adic_completion_ring s Q) /\
        h = fraction_field_map (adic_completion_ring r P,k)
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}) l
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a} o
              adic_completion_ring_hom s Q g)
        ==> field_of_fractions (adic_completion_ring r P,k)
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a}) /\
            field_of_fractions (adic_completion_ring s Q,l)
             (ring_fractionate (adic_completion_ring s Q)
               {a | ring_regular (adic_completion_ring s Q) a}) /\
            ring_monomorphism(k,l) h /\
            !x. x IN ring_carrier(adic_completion_ring r P)
                ==> h(ring_fractionate (adic_completion_ring r P)
                       {a | ring_regular (adic_completion_ring r P) a} x) =
                    ring_fractionate (adic_completion_ring s Q)
                     {a | ring_regular (adic_completion_ring s Q) a}
                     (adic_completion_ring_hom s Q g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) && not(name_of(lhs(concl th)) = "P")))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `prime_ideal r (P:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r (P:A->bool))
      {a | ring_regular (adic_completion_ring r P) a}`;
    `fraction_ring(adic_completion_ring s (Q:B->bool))`;
    `ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a} o
     adic_completion_ring_hom s Q (g:A->B)`] FRACTION_FIELD_MAP) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
               DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
  EXISTS_TAC `adic_completion_ring s (Q:B->bool)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_RING_HOM_MONOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE = prove
 (`!r s t (g:A->B) (f:B->C) P Q R kp lq mr jp jq jr.
        dedekind_domain r /\ dedekind_domain s /\ dedekind_domain t /\
        ring_monomorphism(r,s) g /\ ring_monomorphism(s,t) f /\
        prime_ideal t R /\ ~(R = {ring_0 t}) /\
        Q = {y | y IN ring_carrier s /\ f y IN R} /\ ~(Q = {ring_0 s}) /\
        P = {y | y IN ring_carrier r /\ g y IN Q} /\ ~(P = {ring_0 r}) /\
        kp = fraction_ring(adic_completion_ring r P) /\
        lq = fraction_ring(adic_completion_ring s Q) /\
        mr = fraction_ring(adic_completion_ring t R) /\
        jp = ring_fractionate (adic_completion_ring r P)
              {a | ring_regular (adic_completion_ring r P) a} /\
        jq = ring_fractionate (adic_completion_ring s Q)
              {a | ring_regular (adic_completion_ring s Q) a} /\
        jr = ring_fractionate (adic_completion_ring t R)
              {a | ring_regular (adic_completion_ring t R) a}
        ==> !x. x IN ring_carrier kp
                ==> fraction_field_map (adic_completion_ring r P,kp) jp mr
                     (jr o adic_completion_ring_hom t R (f o g)) x =
                    fraction_field_map (adic_completion_ring s Q,lq) jq mr
                     (jr o adic_completion_ring_hom t R f)
                     (fraction_field_map (adic_completion_ring r P,kp) jp lq
                       (jq o adic_completion_ring_hom s Q g) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) &&
    not(mem (name_of(lhs(concl th))) ["P"; "Q"])))) THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,t) ((f:B->C) o (g:A->B)) /\
    {y | y IN ring_carrier r /\ (f o g) y IN R} = P`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fgP")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
       (ASSUME `ring_monomorphism(r,s) (g:A->B)`))) THEN
    EXPAND_TAC "P" THEN EXPAND_TAC "Q" THEN REWRITE_TAC[o_THM] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal s (Q:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `t:C ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(REWRITE_RULE
     [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] th) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD_MAP;
    ISPECL [`s:B ring`; `t:C ring`; `f:B->C`; `R:C->bool`; `Q:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD_MAP;
    ISPECL [`r:A ring`; `t:C ring`; `(f:B->C) o (g:A->B)`; `R:C->bool`;
            `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD_MAP] THEN
  REMOVE_THEN "fgP" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_ideal r (P:A->bool) /\ ring_ideal s (Q:B->bool) /\
    ring_ideal t (R:C->bool) /\
    IMAGE (g:A->B) P SUBSET Q /\ IMAGE (f:B->C) Q SUBSET R /\
    ring_homomorphism(r,s) g /\ ring_homomorphism(s,t) f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL] THEN
    SUBGOAL_THEN `ring_ideal s (Q:B->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "Q" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `t:C ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      EXPAND_TAC "P" THEN SET_TAC[];
      EXPAND_TAC "Q" THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o CONJUNCT1) THEN
  CONV_TAC(BINDER_CONV(RAND_CONV(RAND_CONV(REWR_CONV(GSYM o_THM))))) THEN
  MATCH_MP_TAC(ISPEC `adic_completion_ring r (P:A->bool)`
    FRACTION_FIELD_HOMOMORPHISM_EQ) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_fractionate (adic_completion_ring r (P:A->bool))
      {a | ring_regular (adic_completion_ring r P) a}`;
    `fraction_ring(adic_completion_ring t (R:C->bool))`] THEN
  REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[o_THM; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring s (Q:B->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `a:num->A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let DEDEKIND_ADIC_COMPLETION_FIELD_MAP_EMBEDDING = prove
 (`!r s (g:A->B) Q P k0 (i0:A->C) k1 (i1:B->D) gt.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        P = {y | y IN ring_carrier r /\ g y IN Q} /\ ~(P = {ring_0 r}) /\
        field_of_fractions (r,k0) i0 /\ field_of_fractions (s,k1) i1 /\
        ring_homomorphism(k0,k1) gt /\
        (!a. a IN ring_carrier r ==> gt(i0 a) = i1(g a))
        ==> !x. x IN ring_carrier k0
                ==> fraction_field_map (s,k1) i1
                     (fraction_ring(adic_completion_ring s Q))
                     (ring_fractionate (adic_completion_ring s Q)
                       {a | ring_regular (adic_completion_ring s Q) a} o
                      adic_completion_ring_map s Q) (gt x) =
                    fraction_field_map
                     (adic_completion_ring r P,
                      fraction_ring(adic_completion_ring r P))
                     (ring_fractionate (adic_completion_ring r P)
                       {a | ring_regular (adic_completion_ring r P) a})
                     (fraction_ring(adic_completion_ring s Q))
                     (ring_fractionate (adic_completion_ring s Q)
                       {a | ring_regular (adic_completion_ring s Q) a} o
                      adic_completion_ring_hom s Q g)
                     (fraction_field_map (r,k0) i0
                       (fraction_ring(adic_completion_ring r P))
                       (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a} o
                        adic_completion_ring_map r P) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(r,s) (g:A->B)`)) THEN
  SUBGOAL_THEN
   `prime_ideal r (P:A->bool) /\ ring_ideal r P /\ ring_ideal s (Q:B->bool) /\
    IMAGE (g:A->B) P SUBSET Q`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN EXPAND_TAC "P" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k0:C ring`; `i0:A->C`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  MP_TAC(ISPECL [`s:B ring`; `k1:D ring`; `i1:B->D`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`; `P:A->bool`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
   (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (ASSUME
     `ring_monomorphism(r,adic_completion_ring r P)
                       (adic_completion_ring_map r (P:A->bool))`))) THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
   (ASSUME `ring_homomorphism(r,s) (g:A->B)`)) THEN
  CONV_TAC(BINDER_CONV(RAND_CONV(BINOP_CONV(REWR_CONV(GSYM o_THM))))) THEN
  MATCH_MP_TAC(ISPEC `r:A ring` FRACTION_FIELD_HOMOMORPHISM_EQ) THEN
  MAP_EVERY EXISTS_TAC
   [`i0:A->C`; `fraction_ring(adic_completion_ring s (Q:B->bool))`] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k1:D ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring r (P:A->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

let ADIC_COMPLETION_FIELD_AUTOMORPHISM_TOWER = prove
 (`!s s' (g:B->C) Q Q' f f' lq lq' jq jq'.
        dedekind_domain s /\ dedekind_domain s' /\ ring_monomorphism(s,s') g /\
        prime_ideal s' Q' /\ ~(Q' = {ring_0 s'}) /\
        Q = {y | y IN ring_carrier s /\ g y IN Q'} /\ ~(Q = {ring_0 s}) /\
        ring_automorphism s f /\ IMAGE f Q = Q /\
        ring_automorphism s' f' /\ IMAGE f' Q' = Q' /\
        (!y. y IN ring_carrier s ==> f'(g y) = g(f y)) /\
        lq = fraction_ring(adic_completion_ring s Q) /\
        lq' = fraction_ring(adic_completion_ring s' Q') /\
        jq = ring_fractionate (adic_completion_ring s Q)
              {a | ring_regular (adic_completion_ring s Q) a} /\
        jq' = ring_fractionate (adic_completion_ring s' Q')
               {a | ring_regular (adic_completion_ring s' Q') a}
        ==> !x. x IN ring_carrier lq
                ==> fraction_field_map (adic_completion_ring s' Q',lq') jq' lq'
                     (jq' o adic_completion_ring_hom s' Q' f')
                     (fraction_field_map (adic_completion_ring s Q,lq) jq lq'
                       (jq' o adic_completion_ring_hom s' Q' g) x) =
                    fraction_field_map (adic_completion_ring s Q,lq) jq lq'
                     (jq' o adic_completion_ring_hom s' Q' g)
                     (fraction_field_map (adic_completion_ring s Q,lq) jq lq
                       (jq o adic_completion_ring_hom s Q f) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) && not(name_of(lhs(concl th)) = "Q")))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `prime_ideal s (Q:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `s':C ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal s (Q:B->bool) /\ ring_ideal s' (Q':C->bool) /\
    IMAGE (g:B->C) Q SUBSET Q' /\ ring_homomorphism(s,s') g /\
    ring_homomorphism(s,s) (f:B->B) /\ ring_homomorphism(s',s') (f':C->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "Q" THEN SET_TAC[];
      ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(REWRITE_RULE
     [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] th) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
       ASSUME_TAC(MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
         (REWRITE_RULE[ring_automorphism] (CONJUNCT1 th)))))
   [ISPECL [`s:B ring`; `Q:B->bool`; `f:B->B`]
      ADIC_COMPLETION_FIELD_AUTOMORPHISM;
    ISPECL [`s':C ring`; `Q':C->bool`; `f':C->C`]
      ADIC_COMPLETION_FIELD_AUTOMORPHISM] THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`s:B ring`; `s':C ring`; `g:B->C`; `Q':C->bool`; `Q:B->bool`]
     DEDEKIND_ADIC_COMPLETION_FIELD_MAP)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
     DISCH_THEN(ASSUME_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o CONJUNCT1))
   [ISPECL [`s:B ring`; `s':C ring`; `g:B->C`; `Q:B->bool`; `Q':C->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM;
    ISPECL [`s:B ring`; `s:B ring`; `f:B->B`; `Q:B->bool`; `Q:B->bool`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM] THEN
  CONV_TAC(BINDER_CONV(RAND_CONV(BINOP_CONV(REWR_CONV(GSYM o_THM))))) THEN
  MATCH_MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FRACTION_FIELD_HOMOMORPHISM_EQ) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a}`;
    `fraction_ring(adic_completion_ring s' (Q':C->bool))`] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[o_THM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring s' (Q':C->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring s (Q:B->bool))` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `z:num->B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `adic_completion_ring_hom s' Q' ((f':C->C) o (g:B->C))
        (z:num->B->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `Q:B->bool`] THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `adic_completion_ring_hom s' Q' ((g:B->C) o (f:B->B))
        (z:num->B->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_EQ THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `Q:B->bool`] THEN
      ASM_SIMP_TAC[o_THM];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `Q:B->bool`] THEN
      ASM_REWRITE_TAC[SUBSET_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* K_p is Q_p. Two general lemmas: the induced map between two fields of     *)
(* fractions of the same domain is an isomorphism                            *)
(* (FRACTION_FIELD_MAP_ISOMORPHISM), and a ring isomorphism carrying the     *)
(* ideals into each other induces mutually inverse isomorphisms of the adic  *)
(* completions (ADIC_COMPLETION_RING_HOM_ISOMORPHISMS). For a field k of     *)
(* characteristic 0, ring_of_int k is an isomorphism of integer_ring onto    *)
(* the ring of integers of the prime field, carrying (p) onto p0 =           *)
(* {ring_of_int k n | &p divides n}. So the completed field K_p of the prime *)
(* field at p0 is isomorphic to padic_number_field p, compatibly with the    *)
(* embeddings of the integers                                                *)
(* (PADIC_NUMBER_FIELD_PRIME_SUBFIELD_COMPLETION). In the setting of section *)
(* 2, p0 = m INTER O_{k0} (QBAR_PRIME_FIELD_COMPLETION_PADIC), so the local  *)
(* Galois groups of section 3 are Galois groups over a copy of Q_p.          *)
(* ------------------------------------------------------------------------- *)

let PADIC_NUMBER_FIELD_PRIME_SUBFIELD_COMPLETION = prove
 (`!(k:A ring) p p0 kp h.
        field k /\ ring_char k = 0 /\ prime p /\
        p0 = {ring_of_int k n | &p divides n} /\
        kp = fraction_ring(adic_completion_ring
              (ring_of_integers(subfield_generated k {})) p0) /\
        h = fraction_field_map
             (padic_integer_ring p,padic_number_field p)
             (padic_integer_inclusion p) kp
             (ring_fractionate
               (adic_completion_ring
                 (ring_of_integers(subfield_generated k {})) p0)
               {a | ring_regular
                     (adic_completion_ring
                       (ring_of_integers(subfield_generated k {})) p0)
                     a} o
              adic_completion_ring_hom
               (ring_of_integers(subfield_generated k {})) p0
               (ring_of_int k))
        ==> ring_isomorphism(padic_number_field p,kp) h /\
            !n. h(padic_integer_inclusion p (padic_integer_map p n)) =
                ring_fractionate
                 (adic_completion_ring
                   (ring_of_integers(subfield_generated k {})) p0)
                 {a | ring_regular
                       (adic_completion_ring
                         (ring_of_integers(subfield_generated k {}))
                         p0) a}
                 (adic_completion_ring_map
                   (ring_of_integers(subfield_generated k {})) p0
                   (ring_of_int k n))`,
  REWRITE_TAC[padic_number_field; padic_integer_ring; padic_integer_inclusion;
              padic_integer_map] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (integer_ring,ring_of_integers(subfield_generated (k:A ring) {}))
     (ring_of_int k)`
  MP_TAC THENL
   [REWRITE_TAC[RING_ISOMORPHISM] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC
       `ring_of_integers(subfield_generated (k:A ring) {})`
       RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
      REWRITE_TAC[RING_OF_INTEGERS; RING_OF_INT_SUBFIELD_GENERATED];
      ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; INTEGER_RING] THEN
      SET_TAC[];
      ASM_SIMP_TAC[RING_OF_INT_EQ;
                   INTEGER_RULE `!x y:int. (x == y) (mod &0) <=> x = y`]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:A->int` o REWRITE_RULE[ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_isomorphisms]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INTEGER_RING; IN_UNIV]) THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers(subfield_generated (k:A ring) {}))
               {ring_of_int k n | &p divides n} /\
    IMAGE (ring_of_int k) (ideal_generated integer_ring {&p}) SUBSET
    {ring_of_int k n | &p divides n} /\
    IMAGE (t:A->int) {ring_of_int k n | &p divides n} SUBSET
    ideal_generated integer_ring {&p}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_RING_IDEAL_GENERATED_SING] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `{ring_of_int (k:A ring) n | &p divides n} =
        {y | y IN ring_carrier(ring_of_integers(subfield_generated k {})) /\
             (t:A->int) y IN {x | &p divides x}}`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:A` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC) THEN
          ASM_SIMP_TAC[RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; IN_ELIM_THM;
                       IN_UNIV] THEN
          MESON_TAC[];
          STRIP_TAC THEN EXISTS_TAC `(t:A->int) y` THEN ASM_SIMP_TAC[]];
        MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `integer_ring` THEN
        ASM_REWRITE_TAC[GSYM INTEGER_RING_IDEAL_GENERATED_SING;
                        RING_IDEAL_IDEAL_GENERATED]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `ring_of_integers(subfield_generated (k:A ring) {})`;
    `ring_of_int (k:A ring)`; `t:A->int`;
    `ideal_generated integer_ring {&p}`;
    `{ring_of_int (k:A ring) n | &p divides n}`]
   ADIC_COMPLETION_RING_HOM_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[padic_number_field; padic_integer_ring;
                  padic_integer_inclusion] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_of_fractions
     (adic_completion_ring integer_ring (ideal_generated integer_ring {&p}),
      fraction_ring
       (adic_completion_ring
         (ring_of_integers(subfield_generated (k:A ring) {}))
         {ring_of_int k n | &p divides n}))
     (ring_fractionate
       (adic_completion_ring
         (ring_of_integers(subfield_generated k {}))
         {ring_of_int k n | &p divides n})
       {a | ring_regular
             (adic_completion_ring
               (ring_of_integers(subfield_generated k {}))
               {ring_of_int k n | &p divides n}) a} o
      adic_completion_ring_hom
       (ring_of_integers(subfield_generated k {}))
       {ring_of_int k n | &p divides n} (ring_of_int k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_OF_FRACTIONS_ISOMORPHISM_LEFT THEN
    EXISTS_TAC
     `adic_completion_ring
       (ring_of_integers(subfield_generated (k:A ring) {}))
       {ring_of_int k n | &p divides n}` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM]; ALL_TAC] THEN
    REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    MATCH_MP_TAC(ISPECL
     [`adic_completion_ring
        (ring_of_integers(subfield_generated (k:A ring) {}))
        {ring_of_int k n | &p divides n}`;
      `adic_completion_ring integer_ring (ideal_generated integer_ring {&p})`]
     INTEGRAL_DOMAIN_MONOMORPHIC_PREIMAGE) THEN
    EXISTS_TAC
     `adic_completion_ring_hom integer_ring (ideal_generated integer_ring {&p})
        (t:A->int)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM; RING_ISOMORPHISMS_IMP_ISOMORPHISM;
                    RING_ISOMORPHISM_IMP_MONOMORPHISM];
      ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FRACTION_FIELD_MAP_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:int`] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring integer_ring (ideal_generated integer_ring {&p})`;
    `fraction_ring(adic_completion_ring integer_ring
                    (ideal_generated integer_ring {&p}))`;
    `ring_fractionate
      (adic_completion_ring integer_ring (ideal_generated integer_ring {&p}))
      {u | ring_regular
            (adic_completion_ring integer_ring
              (ideal_generated integer_ring {&p})) u}`;
    `fraction_ring
      (adic_completion_ring
        (ring_of_integers(subfield_generated (k:A ring) {}))
        {ring_of_int k n | &p divides n})`;
    `ring_fractionate
       (adic_completion_ring
         (ring_of_integers(subfield_generated (k:A ring) {}))
         {ring_of_int k n | &p divides n})
       {a | ring_regular
             (adic_completion_ring
               (ring_of_integers(subfield_generated k {}))
               {ring_of_int k n | &p divides n}) a} o
      adic_completion_ring_hom
       (ring_of_integers(subfield_generated k {}))
       {ring_of_int k n | &p divides n} (ring_of_int k)`]
   FRACTION_FIELD_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[field_of_fractions]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `adic_completion_ring_map integer_ring (ideal_generated integer_ring {&p})
      n` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
             RING_IDEAL_IDEAL_GENERATED; INTEGER_RING; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `ring_of_integers(subfield_generated (k:A ring) {})`;
    `ring_of_int (k:A ring)`; `ideal_generated integer_ring {&p}`;
    `{ring_of_int (k:A ring) n | &p divides n}`]
   RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; INTEGER_RING; IN_UNIV] THEN
  SIMP_TAC[]);;
