(* ========================================================================= *)
(* Local fields, Galois groups. For a Galois extension of number fields l/k, *)
(* a nonzero prime p of O_k and a prime Q of O_l above p, the goal of this   *)
(* file is that the decomposition group D_Q is isomorphic to the Galois      *)
(* group of the completed fields L_Q/K_p. Section 1 makes                    *)
(* adic_completion_ring_hom functorial (composites, maps equal on the        *)
(* carrier, the identity), so an automorphism of s mapping Q onto Q          *)
(* completes to an automorphism of O_Q (ADIC_COMPLETION_RING_AUTOMORPHISM).  *)
(* Section 2 extends automorphisms to fraction fields: two homomorphisms     *)
(* from a fraction field that agree on the ring agree                        *)
(* (FRACTION_FIELD_HOMOMORPHISM_EQ), an automorphism of r extends to one of  *)
(* its fraction field (FRACTION_FIELD_MAP_AUTOMORPHISM), and so an           *)
(* automorphism of a Dedekind domain s mapping Q onto Q induces an           *)
(* automorphism of L_Q (ADIC_COMPLETION_FIELD_AUTOMORPHISM), compatibly with *)
(* composition (ADIC_COMPLETION_FIELD_AUTOMORPHISM_COMPOSE). Section 3       *)
(* applies this to the elements of D_Q: the induced automorphisms of L_Q fix *)
(* K_p and extend the action on l, and by counting they give a group         *)
(* isomorphism D_Q -> Gal(L_Q/K_p)                                           *)
(* (NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP).                          *)
(* ========================================================================= *)

needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "FLT/localfield_ext.ml";;
needs "Library/floor.ml";;

(* ------------------------------------------------------------------------- *)
(* Functoriality of completions. adic_completion_ring_hom t R g o            *)
(* adic_completion_ring_hom s Q f is adic_completion_ring_hom t R (g o f) on *)
(* the completion (ADIC_COMPLETION_RING_HOM_COMPOSE), it depends only on the *)
(* values on the carrier (ADIC_COMPLETION_RING_HOM_EQ), and I completes to   *)
(* the identity (ADIC_COMPLETION_RING_HOM_I). So a ring automorphism f of s  *)
(* with IMAGE f Q = Q completes to a ring automorphism of                    *)
(* adic_completion_ring s Q (ADIC_COMPLETION_RING_AUTOMORPHISM).             *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_RING_HOM_COMPOSE = prove
 (`!r s t (f:A->B) (g:B->C) P Q R x.
        ring_homomorphism(r,s) f /\ ring_homomorphism(s,t) g /\
        ring_ideal r P /\ ring_ideal s Q /\ ring_ideal t R /\
        IMAGE f P SUBSET Q /\ IMAGE g Q SUBSET R /\
        x IN ring_carrier(adic_completion_ring r P)
        ==> adic_completion_ring_hom t R g (adic_completion_ring_hom s Q f x) =
            adic_completion_ring_hom t R (g o f) x`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `x:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o SPEC `n:num` o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `adic_completion_ring_hom s Q (f:A->B) x n =
    ring_coset s (ideal_pow s Q n) (f a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPONENT THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `P:A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_coset t (ideal_pow t R n) ((g:B->C)(f(a:A)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPONENT THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `Q:B->bool`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `(g:B->C) o (f:A->B)`;
                   `P:A->bool`; `R:C->bool`; `x:num->A->bool`; `n:num`; `a:A`]
      ADIC_COMPLETION_RING_HOM_COMPONENT) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IMAGE_o] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ASM SET_TAC[]]]);;

let ADIC_COMPLETION_RING_HOM_EQ = prove
 (`!r s (f:A->B) g P Q x.
        ring_ideal r P /\ (!a. a IN ring_carrier r ==> g a = f a) /\
        x IN ring_carrier(adic_completion_ring r P)
        ==> adic_completion_ring_hom s Q g x =
            adic_completion_ring_hom s Q f x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adic_completion_ring_hom] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `x:num->A->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o SPEC `n:num` o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (P:A->bool) n`; `a:A`]
    RING_COSET) THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW] THEN
  ASM SET_TAC[]);;

let ADIC_COMPLETION_RING_HOM_I = prove
 (`!s (Q:B->bool) x.
        ring_ideal s Q /\ x IN ring_carrier(adic_completion_ring s Q)
        ==> adic_completion_ring_hom s Q I x = x`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `x:num->B->bool`]
    ADIC_COMPLETION_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC o SPEC `n:num` o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `I:B->B`; `Q:B->bool`; `Q:B->bool`;
                 `x:num->B->bool`; `n:num`; `a:B`]
    ADIC_COMPLETION_RING_HOM_COMPONENT) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; IMAGE_I; SUBSET_REFL; I_THM]);;

let ADIC_COMPLETION_RING_AUTOMORPHISM = prove
 (`!s (Q:B->bool) f.
        ring_automorphism s f /\ ring_ideal s Q /\ IMAGE f Q = Q
        ==> ring_automorphism (adic_completion_ring s Q)
                              (adic_completion_ring_hom s Q f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `g:B->B`) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `adic_completion_ring_hom s (Q:B->bool) (g:B->B)` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN `IMAGE (g:B->B) Q = Q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `f:B->B`; `Q:B->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `g:B->B`; `Q:B->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[ring_isomorphisms] THEN
  SUBGOAL_THEN
   `!f' g':B->B.
        ring_homomorphism(s,s) f' /\ ring_homomorphism(s,s) g' /\
        IMAGE f' Q SUBSET Q /\ IMAGE g' Q SUBSET Q /\
        (!x. x IN ring_carrier s ==> g'(f' x) = x)
        ==> !x. x IN ring_carrier(adic_completion_ring s Q)
                ==> adic_completion_ring_hom s Q g'
                     (adic_completion_ring_hom s Q f' x) = x`
  (LABEL_TAC "inv") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `x:num->B->bool` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `adic_completion_ring_hom s Q ((g':B->B) o f') (x:num->B->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `Q:B->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `adic_completion_ring_hom s Q (I:B->B) (x:num->B->bool)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_EQ THEN
      MAP_EVERY EXISTS_TAC [`s:B ring`; `Q:B->bool`] THEN
      ASM_SIMP_TAC[o_THM; I_THM];
      ASM_SIMP_TAC[ADIC_COMPLETION_RING_HOM_I]];
    CONJ_TAC THEN USE_THEN "inv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Automorphisms of fraction fields. If k is a fraction field of r by u,     *)
(* homomorphisms from k that agree on the image of r agree                   *)
(* (FRACTION_FIELD_HOMOMORPHISM_EQ), and fraction_field_map (r,k) u k (u o   *)
(* s) is an automorphism of k for an automorphism s of r                     *)
(* (FRACTION_FIELD_MAP_AUTOMORPHISM). The restriction of an automorphism to  *)
(* the carrier, the identity outside, is a permutation and an automorphism   *)
(* (RING_AUTOMORPHISM_RESTRICT), as galois_group requires. For a Dedekind    *)
(* domain s with a nonzero prime Q and an automorphism f mapping Q onto Q,   *)
(* the completion of f extends to an automorphism of L_Q =                   *)
(* fraction_ring(adic_completion_ring s Q)                                   *)
(* (ADIC_COMPLETION_FIELD_AUTOMORPHISM), and these extensions compose        *)
(* (ADIC_COMPLETION_FIELD_AUTOMORPHISM_COMPOSE).                             *)
(* ------------------------------------------------------------------------- *)

let FRACTION_FIELD_MAP_AUTOMORPHISM = prove
 (`!r k (u:A->C) s.
        field_of_fractions (r,k) u /\
        ring_automorphism r s
        ==> ring_automorphism k (fraction_field_map (r,k) u k (u o s)) /\
            !a. a IN ring_carrier r
                ==> fraction_field_map (r,k) u k (u o s) (u a) = u(s a)`,
  REWRITE_TAC[field_of_fractions; GSYM CONJ_ASSOC] THEN REPEAT GEN_TAC THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "frac") MP_TAC) THEN
  REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_TAC `s':A->A`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,k) ((u:A->C) o (s:A->A)) /\
    ring_monomorphism(r,k) (u o (s':A->A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `u:A->C`; `k:C ring`;
                 `(u:A->C) o (s:A->A)`] FRACTION_FIELD_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `u:A->C`; `k:C ring`;
                 `(u:A->C) o (s':A->A)`] FRACTION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[field_of_fractions; o_THM] THEN
  ABBREV_TAC `F1 = fraction_field_map (r,k) (u:A->C) k (u o (s:A->A))` THEN
  ABBREV_TAC `F2 = fraction_field_map (r,k) (u:A->C) k (u o (s':A->A))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "F2u")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "F1u")) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `F2:C->C` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `F1:C->C`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> rand(concl th) = `F2:C->C`)) THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
   [`ring_homomorphism(r,r) (s:A->A)`; `ring_homomorphism(r,r) (s':A->A)`] THEN
  ASM_REWRITE_TAC[ring_isomorphisms] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `u:A->C`; `k:C ring`;
                   `(F2:C->C) o (F1:C->C)`; `I:C->C`]
      FRACTION_FIELD_HOMOMORPHISM_EQ);
    MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `u:A->C`; `k:C ring`;
                   `(F1:C->C) o (F2:C->C)`; `I:C->C`]
      FRACTION_FIELD_HOMOMORPHISM_EQ)] THEN
  REWRITE_TAC[o_THM; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[field_of_fractions; RING_HOMOMORPHISM_I] THEN
  (CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC]) THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let RING_AUTOMORPHISM_RESTRICT = prove
 (`!r (f:A->A).
        ring_automorphism r f
        ==> (\x. if x IN ring_carrier r then f x else x) permutes
            ring_carrier r /\
            ring_automorphism r (\x. if x IN ring_carrier r then f x else x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN EXISTS_TAC `f:A->A` THEN
    ASM_SIMP_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
  EXISTS_TAC `\x. if x IN ring_carrier r then (g:A->A) x else x` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
   [`ring_homomorphism(r,r) (f:A->A)`; `ring_homomorphism(r,r) (g:A->A)`] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_SIMP_TAC[]) THEN ASM_MESON_TAC[]);;

let ADIC_COMPLETION_FIELD_AUTOMORPHISM = prove
 (`!s (Q:B->bool) f l j w.
        dedekind_domain s /\ prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        ring_automorphism s f /\ IMAGE f Q = Q /\
        l = fraction_ring(adic_completion_ring s Q) /\
        j = ring_fractionate (adic_completion_ring s Q)
             {a | ring_regular (adic_completion_ring s Q) a} /\
        w = fraction_field_map (adic_completion_ring s Q,l) j l
             (j o adic_completion_ring_hom s Q f)
        ==> ring_automorphism l w /\
            !y. y IN ring_carrier(adic_completion_ring s Q)
                ==> w(j y) = j(adic_completion_ring_hom s Q f y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  STRIP_TAC THEN MATCH_MP_TAC FRACTION_FIELD_MAP_AUTOMORPHISM THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ADIC_COMPLETION_RING_AUTOMORPHISM THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;

let ADIC_COMPLETION_FIELD_AUTOMORPHISM_COMPOSE = prove
 (`!s (Q:B->bool) f g l j.
        dedekind_domain s /\ prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        ring_automorphism s f /\ IMAGE f Q = Q /\
        ring_automorphism s g /\ IMAGE g Q = Q /\
        l = fraction_ring(adic_completion_ring s Q) /\
        j = ring_fractionate (adic_completion_ring s Q)
             {a | ring_regular (adic_completion_ring s Q) a}
        ==> !x. x IN ring_carrier l
                ==> fraction_field_map (adic_completion_ring s Q,l) j l
                     (j o adic_completion_ring_hom s Q (f o g)) x =
                    fraction_field_map (adic_completion_ring s Q,l) j l
                     (j o adic_completion_ring_hom s Q f)
                     (fraction_field_map (adic_completion_ring s Q,l) j l
                       (j o adic_completion_ring_hom s Q g) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN
   `ring_automorphism s ((f:B->B) o g) /\ IMAGE (f o g) Q = Q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_AUTOMORPHISM_COMPOSE; IMAGE_o]; ALL_TAC] THEN
  MAP_EVERY (fun t ->
    MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
     (ISPECL [`s:B ring`; `Q:B->bool`; t]
       ADIC_COMPLETION_FIELD_AUTOMORPHISM)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
      ASSUME_TAC(MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
        (REWRITE_RULE[ring_automorphism] (CONJUNCT1 th)))))
   [`f:B->B`; `g:B->B`; `(f:B->B) o (g:B->B)`] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
     (REWRITE_RULE[ring_automorphism] (ASSUME t))))
   [`ring_automorphism s (f:B->B)`; `ring_automorphism s (g:B->B)`] THEN
  MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `s:B ring`; `g:B->B`; `Q:B->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_SIMP_TAC[SUBSET_REFL; PRIME_IMP_RING_IDEAL] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) o CONJUNCT1) THEN
  CONV_TAC(BINDER_CONV(RAND_CONV(RAND_CONV(REWR_CONV(GSYM o_THM))))) THEN
  MATCH_MP_TAC(ISPEC `adic_completion_ring s (Q:B->bool)`
    FRACTION_FIELD_HOMOMORPHISM_EQ) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_fractionate (adic_completion_ring s (Q:B->bool))
      {a | ring_regular (adic_completion_ring s Q) a}`;
    `fraction_ring(adic_completion_ring s (Q:B->bool))`] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring s (Q:B->bool))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:num->B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `Q:B->bool`] THEN
    ASM_SIMP_TAC[SUBSET_REFL; PRIME_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* The local Galois group. Let l be a Galois extension of k by h, a number   *)
(* field, p a nonzero prime of O_k and Q a prime of O_l above p, with K_p =  *)
(* kp, L_Q = lq, the map hq : K_p -> L_Q of                                  *)
(* DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE and the embedding j : l -> L_Q  *)
(* of DEDEKIND_ADIC_COMPLETION_FIELD. An element f of the Galois group       *)
(* restricts to an automorphism of O_l                                       *)
(* (GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM). For f in D_Q, the map  *)
(* d f, the automorphism of L_Q induced by the completion of f (the identity *)
(* outside the carrier), lies in Gal(L_Q/K_p) and d f (j x) = j(f x);        *)
(* moreover d (f o g) = d f o d g                                            *)
(* (NUMBER_FIELD_DECOMPOSITION_LOCAL_AUTOMORPHISM). So d is a group          *)
(* monomorphism, hence an isomorphism, since |D_Q| = e f                     *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP) and |Gal(L_Q/K_p)| <= [L_Q:K_p] = e f  *)
(* (CARD_GALOIS_GROUP_LE; GROUP_ISOMORPHISM_MONOMORPHISM_CARD_LE):           *)
(* NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP.                            *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM = prove
 (`!(h:A->B) k l f.
        f IN group_carrier(galois_group(k,l) h)
        ==> ring_automorphism (ring_of_integers l) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
  EXISTS_TAC `inverse(f:B->B)` THEN REWRITE_TAC[ring_isomorphisms] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES o
    MATCH_MP GALOIS_GROUP_PERMUTES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
    MATCH_MP GALOIS_GROUP_INVERSE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS]);;

let NUMBER_FIELD_DECOMPOSITION_LOCAL_AUTOMORPHISM = prove
 (`!k:A ring l:B ring h p Q kp lq jq hq j d.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) p) /\
        lq = fraction_ring(adic_completion_ring (ring_of_integers l) Q) /\
        jq = ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
              {a | ring_regular
                    (adic_completion_ring (ring_of_integers l) Q) a} /\
        hq = fraction_field_map
              (adic_completion_ring (ring_of_integers k) p,kp)
              (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                      (adic_completion_ring (ring_of_integers k) p) a})
              lq (jq o adic_completion_ring_hom (ring_of_integers l) Q h) /\
        j = fraction_field_map (ring_of_integers l,l) I lq
             (jq o adic_completion_ring_map (ring_of_integers l) Q) /\
        d = (\f x. if x IN ring_carrier lq
                   then fraction_field_map
                         (adic_completion_ring (ring_of_integers l) Q,lq) jq lq
                         (jq o adic_completion_ring_hom (ring_of_integers l) Q
                                 f) x
                   else x)
        ==> field_extension(kp,lq) hq /\
            extension_degree(kp,lq) hq =
            ramification_index (ring_of_integers k,ring_of_integers l) h Q *
            residue_degree (ring_of_integers k,ring_of_integers l) h Q /\
            ring_monomorphism(l,lq) j /\
            (!f. f IN group_carrier(decomposition_group(k,l) h Q)
                 ==> d f IN group_carrier(galois_group(kp,lq) hq) /\
                     !x. x IN ring_carrier l ==> d f (j x) = j(f x)) /\
            (!f g. f IN group_carrier(decomposition_group(k,l) h Q) /\
                   g IN group_carrier(decomposition_group(k,l) h Q)
                   ==> d (f o g) = d f o d g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_HOMOMORPHIC_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    RING_OF_INTEGERS_IDEAL_EXTENSION_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\X. (Q:B->bool) IN X` o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
   (ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
            `h:A->B`; `Q:B->bool`; `p:A->bool`;
            `ramification_index (ring_of_integers k,ring_of_integers l)
                                (h:A->B) Q`;
            `residue_degree (ring_of_integers k,ring_of_integers l)
                            (h:A->B) Q`]
    DEDEKIND_ADIC_COMPLETION_EXTENSION_DEGREE)) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_MONOMORPHISM_RING_OF_INTEGERS;
               RING_OF_INTEGERS; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[field_of_fractions; RING_OF_INTEGERS; I_THM]
   (ISPEC `l:B ring` RING_OF_INTEGERS_FRACTION_FIELD)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
                 `Q:B->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[field_of_fractions; I_THM; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`]
    DEDEKIND_ADIC_COMPLETION) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `adic_completion_ring (ring_of_integers k) (p:A->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  MP_TAC(ISPEC `adic_completion_ring (ring_of_integers l) (Q:B->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  REPEAT(DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[field_of_fractions] th))) THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
                                   (ASSUME t)))
   [`ring_monomorphism
      (adic_completion_ring (ring_of_integers k) p,
       adic_completion_ring (ring_of_integers l) Q)
      (adic_completion_ring_hom (ring_of_integers l) Q (h:A->B))`;
    `ring_monomorphism(ring_of_integers l,
                       adic_completion_ring (ring_of_integers l) Q)
                      (adic_completion_ring_map (ring_of_integers l)
                        (Q:B->bool))`] THEN
  MAP_EVERY (fun v -> FIRST_ASSUM(ASSUME_TAC o
     MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
     check (fun th -> is_var(rand(concl th)) &&
                      name_of(rand(concl th)) = v)))
   ["hq"; "j"] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP
     (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) (ASSUME t)))
   [`ring_homomorphism
      (adic_completion_ring (ring_of_integers k) p,
       adic_completion_ring (ring_of_integers l) Q)
      (adic_completion_ring_hom (ring_of_integers l) Q (h:A->B))`;
    `ring_homomorphism(ring_of_integers l,
                       adic_completion_ring (ring_of_integers l) Q)
                      (adic_completion_ring_map (ring_of_integers l)
                        (Q:B->bool))`] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(decomposition_group(k,l) h Q)
        ==> ring_homomorphism(l,l) f /\
            ring_automorphism (ring_of_integers l) f /\
            ring_homomorphism(ring_of_integers l,ring_of_integers l) f /\
            IMAGE f Q = Q /\
            (!x. x IN ring_carrier k ==> f((h:A->B) x) = h x) /\
            ring_automorphism
             (lq:((num->B->bool)#(num->B->bool)->bool)ring)
             (fraction_field_map
               (adic_completion_ring (ring_of_integers l) Q,lq)
               (jq:(num->B->bool)->((num->B->bool)#(num->B->bool)->bool)) lq
               (jq o adic_completion_ring_hom (ring_of_integers l) Q f)) /\
            (!y. y IN ring_carrier(adic_completion_ring (ring_of_integers l) Q)
                 ==> fraction_field_map
                      (adic_completion_ring (ring_of_integers l) Q,lq) jq lq
                      (jq o adic_completion_ring_hom (ring_of_integers l) Q f)
                      (jq y) =
                     jq(adic_completion_ring_hom (ring_of_integers l) Q f y))`
  (LABEL_TAC "D") THENL
   [X_GEN_TAC `f:B->B` THEN REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS] THEN
    MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
     (ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `f:B->B`]
       ADIC_COMPLETION_FIELD_AUTOMORPHISM)) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  REWRITE_TAC[field_extension] THEN ASM_REWRITE_TAC[] THEN
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    try ASSUME_TAC(MATCH_MP
          (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)
    with Failure _ -> ALL_TAC) ths) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    USE_THEN "D" (MP_TAC o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)`)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "aut") (LABEL_TAC "Fj"))))))) THEN
    USE_THEN "aut" (STRIP_ASSUME_TAC o MATCH_MP RING_AUTOMORPHISM_RESTRICT) THEN
    USE_THEN "aut" (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
      REWRITE_RULE[ring_automorphism]) THEN
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      try ASSUME_TAC(MATCH_MP
            (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)
      with Failure _ -> ALL_TAC) (fst(chop_list 1 ths))) THEN
    ASSUME_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
     (ASSUME `ring_homomorphism(ring_of_integers l,ring_of_integers l)
                               (f:B->B)`)) THEN
    EXPAND_TAC "d" THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN ASM_SIMP_TAC[] THEN
      CONV_TAC(BINDER_CONV(RAND_CONV(LAND_CONV(REWR_CONV(GSYM o_THM))))) THEN
      MATCH_MP_TAC(ISPEC `adic_completion_ring (ring_of_integers k) (p:A->bool)`
        FRACTION_FIELD_HOMOMORPHISM_EQ) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_fractionate
          (adic_completion_ring (ring_of_integers k) (p:A->bool))
          {a | ring_regular (adic_completion_ring (ring_of_integers k) p) a}`;
        `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`]
      THEN REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`
        THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `a:num->A->bool` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
        TRANS_TAC EQ_TRANS
         `adic_completion_ring_hom (ring_of_integers l) (Q:B->bool)
            ((f:B->B) o (h:A->B)) (a:num->A->bool)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_COMPOSE THEN
          MAP_EVERY EXISTS_TAC [`ring_of_integers k:A ring`; `p:A->bool`] THEN
          ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SUBSET_REFL;
                       RING_HOMOMORPHISM_RING_OF_INTEGERS];
          MATCH_MP_TAC ADIC_COMPLETION_RING_HOM_EQ THEN
          MAP_EVERY EXISTS_TAC [`ring_of_integers k:A ring`; `p:A->bool`] THEN
          ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; o_THM] THEN
          MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
          ASM_SMT_TAC[]]];
      ASM_SIMP_TAC[] THEN
      CONV_TAC(BINDER_CONV(RAND_CONV(BINOP_CONV(REWR_CONV(GSYM o_THM))))) THEN
      MATCH_MP_TAC(ISPEC `ring_of_integers l:B ring`
        FRACTION_FIELD_HOMOMORPHISM_EQ) THEN
      MAP_EVERY EXISTS_TAC
       [`I:B->B`;
        `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`]
      THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[field_of_fractions; I_THM; RING_OF_INTEGERS] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `fraction_ring(adic_completion_ring (ring_of_integers l) (Q:B->bool))`
        THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
        ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers l:B ring`;
                       `ring_of_integers l:B ring`;
                       `f:B->B`; `Q:B->bool`; `Q:B->bool`]
          RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; SUBSET_REFL]]];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    USE_THEN "D" (MP_TAC o C MATCH_MP (ASSUME
     `(f:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)`)) THEN
    USE_THEN "D" (MP_TAC o C MATCH_MP (ASSUME
     `(g:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)`)) THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      try ASSUME_TAC(MATCH_MP
            (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
            (MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM
              (REWRITE_RULE[ring_automorphism] th)))
      with Failure _ -> ALL_TAC) ths) THEN
    MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2]
     (ISPECL [`ring_of_integers l:B ring`; `Q:B->bool`; `f:B->B`; `g:B->B`]
       ADIC_COMPLETION_FIELD_AUTOMORPHISM_COMPOSE)) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    DISCH_TAC THEN EXPAND_TAC "d" THEN REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[o_THM] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let GROUP_ISOMORPHISM_MONOMORPHISM_CARD_LE = prove
 (`!G H (f:A->B).
        FINITE(group_carrier G) /\ FINITE(group_carrier H) /\
        CARD(group_carrier H) <= CARD(group_carrier G) /\
        group_monomorphism(G,H) f
        ==> group_isomorphism(G,H) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(group_carrier(G:A group)) = CARD(group_carrier(H:B group))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `CARD(IMAGE (f:A->B) (group_carrier G))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SMT_TAC[group_monomorphism];
      MATCH_MP_TAC CARD_SUBSET THEN
      ASM_SMT_TAC[group_monomorphism; group_homomorphism]];
    ASM_MESON_TAC[GROUP_ISOMORPHISM_EQ_MONOMORPHISM_FINITE]]);;

let NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP = prove
 (`!k:A ring l:B ring h p Q kp lq jq hq j d.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) p) /\
        lq = fraction_ring(adic_completion_ring (ring_of_integers l) Q) /\
        jq = ring_fractionate (adic_completion_ring (ring_of_integers l) Q)
              {a | ring_regular
                    (adic_completion_ring (ring_of_integers l) Q) a} /\
        hq = fraction_field_map
              (adic_completion_ring (ring_of_integers k) p,kp)
              (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                {a | ring_regular
                      (adic_completion_ring (ring_of_integers k) p) a})
              lq (jq o adic_completion_ring_hom (ring_of_integers l) Q h) /\
        j = fraction_field_map (ring_of_integers l,l) I lq
             (jq o adic_completion_ring_map (ring_of_integers l) Q) /\
        d = (\f x. if x IN ring_carrier lq
                   then fraction_field_map
                         (adic_completion_ring (ring_of_integers l) Q,lq) jq lq
                         (jq o adic_completion_ring_hom (ring_of_integers l) Q
                                 f) x
                   else x)
        ==> group_isomorphism
             (decomposition_group(k,l) h Q,galois_group(kp,lq) hq) d /\
            !f x. f IN group_carrier(decomposition_group(k,l) h Q) /\
                  x IN ring_carrier l
                  ==> d f (j x) = j(f x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_DECOMPOSITION_LOCAL_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "jm")
    (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "mul"))))) THEN
  CONJ_TAC THENL [ALL_TAC; REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `p:A->bool`; `Q:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EXTENSION_DEGREE_EQ_0) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CARD_GALOIS_GROUP_LE) THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_MONOMORPHISM_CARD_LE THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group(k,l) (h:A->B))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        NUMBER_FIELD_TOWER_LAW) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[DECOMPOSITION_GROUP] THEN SET_TAC[]];
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 DECOMPOSITION_GROUP));
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
    (g:B->B) IN group_carrier(galois_group(k,l) h)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)` THEN
    UNDISCH_TAC
     `(g:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
   [USE_THEN "jm" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM (ASSUME
       `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN
      ASM_SIMP_TAC[MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM (ASSUME
       `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)];
      USE_THEN "in" (MP_TAC o CONJUNCT2 o C MATCH_MP (ASSUME
       `(f:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)`)) THEN
      USE_THEN "in" (MP_TAC o CONJUNCT2 o C MATCH_MP (ASSUME
       `(g:B->B) IN group_carrier(decomposition_group(k,l) (h:A->B) Q)`)) THEN
      UNDISCH_TAC `(x:B) IN ring_carrier l` THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        (try name_of(rator(lhs(concl th))) = "d" with Failure _ -> false)))
      THEN MESON_TAC[]];
    MP_TAC(MATCH_MP GALOIS_GROUP_PERMUTES (ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    MP_TAC(MATCH_MP GALOIS_GROUP_PERMUTES (ASSUME
     `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`)) THEN
    REWRITE_TAC[permutes] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Fixed fields of subgroups. For l/k Galois of number fields and S a        *)
(* subgroup of Gal(l/k), the fixed field l^S is a number field and l is      *)
(* Galois over it with group S (NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD);   *)
(* its decomposition group at a prime W of l is S INTER D_W                  *)
(* (DECOMPOSITION_GROUP_FIXED_FIELD).                                        *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD = prove
 (`!k:A ring l:B ring h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ S subgroup_of galois_group(k,l) h
        ==> number_field(subfield_generated l (fixed_field l S)) /\
            ring_homomorphism(subfield_generated l (fixed_field l S),l) I /\
            galois_extension(subfield_generated l (fixed_field l S),l) I /\
            galois_group(subfield_generated l (fixed_field l S),l) I =
            subgroup_generated (galois_group(k,l) h) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] NUMBER_FIELD_TOWER_LAW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:(B->B)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated l (fixed_field l S),l) (I:B->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated l (fixed_field l S):B ring`;
                   `l:B ring`; `I:B->B`] NUMBER_FIELD_HOMOMORPHIC_PREIMAGE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; FIELD_SUBFIELD_GENERATED];
    MATCH_MP_TAC GALOIS_EXTENSION_INTERMEDIATE THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
    ASM_REWRITE_TAC[I_O_ID] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[finite_extension];
    REWRITE_TAC[GROUPS_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; GALOIS_GROUP]]);;

let DECOMPOSITION_GROUP_FIXED_FIELD = prove
 (`!k:A ring l:B ring h S W.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ S subgroup_of galois_group(k,l) h
        ==> decomposition_group(subfield_generated l (fixed_field l S),l) I W =
            subgroup_generated (decomposition_group(k,l) h W)
             (S INTER group_carrier(decomposition_group(k,l) h W)) /\
            decomposition_group(subfield_generated l (fixed_field l S),l) I W =
            subgroup_generated (galois_group(k,l) h)
             (S INTER group_carrier(decomposition_group(k,l) h W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(B->B)->bool`]
    NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[] `(a:(B->B)group) = c /\ b = c ==> a = b /\ a = c`) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [decomposition_group] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUBGROUP_GENERATED_IDEMPOT o
      lhand o snd) THEN
    ANTS_TAC THENL [SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[DECOMPOSITION_GROUP] THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `S:(B->B)->bool`]
      SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT THEN
    REWRITE_TAC[GSYM decomposition_group; DECOMPOSITION_GROUP] THEN
        SET_TAC[]]);;
