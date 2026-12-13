(* ========================================================================= *)
(* Algebras over a commutative ring and tensor products of algebras.         *)
(*                                                                           *)
(* An r-algebra is a ring homomorphism h: r -> s, with no new type; its      *)
(* r-module is algebra_module (r,s) h. Algebra homomorphisms, finite and     *)
(* finite-type algebras, and the tensor product of two r-algebras as a ring, *)
(* built on the carrier of the tensor product of their modules, with the     *)
(* lifts out of it, tensor products of algebra maps and the triple tensor    *)
(* product; flat algebras, base change, and presentations by generators and  *)
(* relations.                                                                *)
(* ========================================================================= *)

needs "Algebra/localization.ml";;

(* ------------------------------------------------------------------------- *)
(* An r-algebra is a ring homomorphism h: r -> s; there is no new type. Its  *)
(* r-module is algebra_module (r,s) h. An algebra homomorphism from          *)
(* h: r -> s to k: r -> t is a ring homomorphism f: s -> t with f o h = k    *)
(* on the carrier of r. For an algebra map f from h: r -> s to k: r -> t, k  *)
(* is a ring homomorphism when h is; and an algebra map may be changed off   *)
(* the carrier of s, so its RESTRICTION to the carrier is again one. A       *)
(* functional on the algebra module of t that vanishes on an ideal j factors *)
(* through t/j (DUAL_MODULE_QUOTIENT_FACTOR), and the functionals vanishing  *)
(* on j are exactly the transposes of those of t/j                           *)
(* (DUAL_MODULE_QUOTIENT_IMAGE).                                             *)
(* ------------------------------------------------------------------------- *)

let algebra_homomorphism = new_definition
 `algebra_homomorphism (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) (f:B->C) <=>
        ring_homomorphism(s,t) f /\ !a. a IN ring_carrier r ==> f(h a) = k a`;;

let algebra_isomorphism = new_definition
 `algebra_isomorphism (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) (f:B->C) <=>
        ring_isomorphism(s,t) f /\ !a. a IN ring_carrier r ==> f(h a) = k a`;;

let isomorphic_algebra = new_definition
 `isomorphic_algebra (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) <=>
        ?f. algebra_isomorphism (r,s,t) (h,k) f`;;

let ALGEBRA_HOMOMORPHISM_ID = prove
 (`!r s (h:A->B). algebra_homomorphism (r,s,s) (h,h) (\x. x)`,
  REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_ID]);;

let ALGEBRA_HOMOMORPHISM_COMPOSE = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D) f g.
        algebra_homomorphism (r,s,t) (h,k) f /\
        algebra_homomorphism (r,t,u) (k,m) g
        ==> algebra_homomorphism (r,s,u) (h,m) (g o f)`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ASM_SIMP_TAC[o_THM]]);;

let ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> algebra_homomorphism (r,r,s) ((\x. x),h) h`,
  SIMP_TAC[algebra_homomorphism]);;

let ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        ring_homomorphism(r,s) h /\ algebra_homomorphism (r,s,t) (h,k) f
        ==> module_homomorphism r
             (algebra_module (r,s) h,algebra_module (r,t) k) f`,
  REWRITE_TAC[algebra_homomorphism; ring_homomorphism; algebra_module;
              module_homomorphism; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
              SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let DUAL_MODULE_QUOTIENT_FACTOR = prove
 (`!k t (g:A->C) j l.
        ring_homomorphism(k,t) g /\ ring_ideal t j /\
        l IN group_carrier(FST(dual_module k (algebra_module (k,t) g))) /\
        (!y. y IN j ==> l y = ring_0 k)
        ==> ?l'. l' IN group_carrier(FST(dual_module k
                         (algebra_module (k,quotient_ring t j)
                                         (ring_coset t j o g)))) /\
                 dual_module_map (algebra_module (k,t) g) (ring_coset t j) l' =
                 l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,quotient_ring t j)
                (ring_coset t j o (g:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:C ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `module k (algebra_module (k,t) (g:A->C)) /\
                module k (algebra_module (k,quotient_ring t j)
                                         (ring_coset t j o (g:A->C))) /\
                module k (ring_module k:A group#(A->A->A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_RING_MODULE]; ALL_TAC] THEN
  UNDISCH_TAC `(l:C->A) IN group_carrier(FST(dual_module k
                 (algebra_module (k,t) (g:A->C))))` THEN
  ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,t) (g:A->C)`;
                 `algebra_module (k,quotient_ring t j)
                                 (ring_coset t j o (g:A->C))`;
                 `ring_module k:A group#(A->A->A)`;
                 `ring_coset t (j:C->bool)`; `l:C->A`]
    MODULE_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
CONJ_TAC THENL
   [REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
      SIMP_TAC[ring_epimorphism]];
    REWRITE_TAC[group_kernel; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                ring_module; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_KERNEL_RING_COSET) THEN
    REWRITE_TAC[EXTENSION; ring_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[]];
DISCH_THEN(X_CHOOSE_THEN `l0:(C->bool)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `RESTRICTION (ring_carrier(quotient_ring t j))
              (l0:(C->bool)->A)` THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                  RESTRICTION_IN_EXTENSIONAL];
      MP_TAC(ISPECL [`k:A ring`;
        `FST(algebra_module (k,quotient_ring t j) (ring_coset t j o (g:A->C)))`;
        `SND(algebra_module (k,quotient_ring t j) (ring_coset t j o (g:A->C)))`;
        `FST(ring_module k:A group#(A->A->A))`;
        `SND(ring_module k:A group#(A->A->A))`;
        `l0:(C->bool)->A`;
        `RESTRICTION (ring_carrier(quotient_ring t j)) (l0:(C->bool)->A)`]
        MODULE_HOMOMORPHISM_EQ) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RESTRICTION]];
    REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(l:C->A) IN EXTENSIONAL
        (group_carrier(FST(algebra_module (k,t) (g:A->C))))` THEN
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; IN];
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_coset t j (x:C) IN ring_carrier(quotient_ring t j)`
       (fun th -> REWRITE_TAC[th; RESTRICTION]) THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]]]]]);;

let DUAL_MODULE_QUOTIENT_IMAGE = prove
 (`!k t (g:A->C) j l.
        ring_homomorphism(k,t) g /\ ring_ideal t j /\
        l IN group_carrier(FST(dual_module k (algebra_module (k,t) g)))
        ==> (l IN IMAGE (dual_module_map (algebra_module (k,t) g)
                         (ring_coset t j))
                    (group_carrier(FST(dual_module k
                       (algebra_module (k,quotient_ring t j)
                                       (ring_coset t j o g))))) <=>
             !y. y IN j ==> l y = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,quotient_ring t j)
                (ring_coset t j o (g:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:C ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `l':(C->bool)->A`
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier t` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_ideal]) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[dual_module_map; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                RESTRICTION] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_coset t j (y:C) = ring_0(quotient_ring t j)`
      SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
    UNDISCH_TAC `(l':(C->bool)->A) IN group_carrier(FST(dual_module k
      (algebra_module (k,quotient_ring t j) (ring_coset t j o (g:A->C)))))` THEN
    ASM_SIMP_TAC[DUAL_MODULE; MODULE_ALGEBRA_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; ALGEBRA_MODULE;
                RING_ADDITIVE_GROUP; ring_module] THEN
    SIMP_TAC[];
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    MP_TAC(ISPECL [`k:A ring`; `t:C ring`; `g:A->C`; `j:C->bool`; `l:C->A`]
      DUAL_MODULE_QUOTIENT_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        algebra_isomorphism (r,s,t) (h,k) f
        ==> algebra_homomorphism (r,s,t) (h,k) f`,
  SIMP_TAC[algebra_isomorphism; algebra_homomorphism;
           RING_ISOMORPHISM_IMP_HOMOMORPHISM]);;

let ISOMORPHIC_ALGEBRA_REFL = prove
 (`!r s (h:A->B). isomorphic_algebra (r,s,s) (h,h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
  EXISTS_TAC `\x:B. x` THEN REWRITE_TAC[RING_ISOMORPHISM_ID]);;

let ISOMORPHIC_ALGEBRA_SYM = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ isomorphic_algebra (r,s,t) (h,k)
        ==> isomorphic_algebra (r,t,s) (k,h)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[isomorphic_algebra; algebra_isomorphism; ring_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:B->C`
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `g:C->B`) ASSUME_TAC))) THEN
  EXISTS_TAC `g:C->B` THEN CONJ_TAC THENL
   [EXISTS_TAC `f:B->C` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_isomorphisms]) THEN
    ASM_REWRITE_TAC[ring_isomorphisms];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_isomorphisms; ring_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_MESON_TAC[]]);;

let ISOMORPHIC_ALGEBRA_TRANS = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D).
        isomorphic_algebra (r,s,t) (h,k) /\ isomorphic_algebra (r,t,u) (k,m)
        ==> isomorphic_algebra (r,s,u) (h,m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `f:B->C`) (X_CHOOSE_TAC `g:C->D`)) THEN
  EXISTS_TAC `(g:C->D) o (f:B->C)` THEN
  ASM_SMT_TAC[RING_ISOMORPHISM_COMPOSE; o_THM]);;

let RING_HOMOMORPHISM_ALGEBRA_STRUCTURE = prove
 (`!r s t (h:A->B) (k:A->C) f.
        ring_homomorphism(r,s) h /\ algebra_homomorphism (r,s,t) (h,k) f
        ==> ring_homomorphism(r,t) k`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `(f:B->C) o (h:A->B)` THEN
  ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]);;

let ALGEBRA_HOMOMORPHISM_EQ = prove
 (`!r s t (h:A->B) (k:A->C) f f'.
        ring_homomorphism(r,s) h /\ algebra_homomorphism (r,s,t) (h,k) f /\
        (!x. x IN ring_carrier s ==> f' x = f x)
        ==> algebra_homomorphism (r,s,t) (h,k) f'`,
  REWRITE_TAC[algebra_homomorphism] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `f:B->C` THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let ALGEBRA_HOMOMORPHISM_RESTRICTION = prove
 (`!r s t (h:A->B) (k:A->C) f.
        ring_homomorphism(r,s) h /\ algebra_homomorphism (r,s,t) (h,k) f
        ==> algebra_homomorphism (r,s,t) (h,k)
          (RESTRICTION (ring_carrier s) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `f:B->C` THEN ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Finite algebras (finitely generated as modules) and algebras of finite    *)
(* type (generated as rings by the image of r and a finite set). If t is     *)
(* finite over r through s, it is finite over s                              *)
(* (FINITE_ALGEBRA_RIGHT_FACTOR).                                            *)
(* ------------------------------------------------------------------------- *)

let finite_algebra = new_definition
 `finite_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism(r,s) h /\
        finitely_generated_module r (algebra_module (r,s) h)`;;

let finite_type_algebra = new_definition
 `finite_type_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism(r,s) h /\
        ?b. FINITE b /\ b SUBSET ring_carrier s /\
            subring_generated s (IMAGE h (ring_carrier r) UNION b) = s`;;

let FINITE_IMP_FINITE_TYPE_ALGEBRA = prove
 (`!r s (h:A->B). finite_algebra (r,s) h ==> finite_type_algebra (r,s) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_algebra; finite_type_algebra; finitely_generated_module;
              algebra_module; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_IMP_SUBGROUP_ADDITIVE THEN
      REWRITE_TAC[SUBRING_SUBRING_GENERATED];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      RULE_ASSUM_TAC(REWRITE_RULE
       [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_UNION;
                  IN_IMAGE] THEN
      ASM_SMT_TAC[SUBSET]];
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC(SET_RULE
     `(b:B->bool) SUBSET t ==> (s:B->bool) INTER b SUBSET t`) THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (h:A->B) (ring_carrier r) UNION b` THEN
    REWRITE_TAC[SUBSET_UNION] THEN
    MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN
    ASM_REWRITE_TAC[UNION_SUBSET]]);;

let FINITE_ALGEBRA_TRANS = prove
 (`!r s t (h:A->B) (k:B->C).
        finite_algebra (r,s) h /\ finite_algebra (s,t) k
        ==> finite_algebra (r,t) (k o h)`,
  REWRITE_TAC[finite_algebra] THEN REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `algebra_module (s:B ring,t:C ring) (k:B->C)`]
                FINITELY_GENERATED_MODULE_RESTRICT_SCALARS) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[algebra_module; o_THM]);;

let FINITE_ALGEBRA_RIGHT_FACTOR = prove
 (`!r s t (h:A->B) (k:B->C) (u:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) k /\
        (!a. a IN ring_carrier r ==> k(h a) = u a) /\ finite_algebra (r,t) u
        ==> finite_algebra (s,t) k`,
  REWRITE_TAC[finite_algebra; algebra_module; finitely_generated_module] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `s':C->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN
    MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `k:B->C`] MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `algebra_module (s:B ring,t:C ring) k`;
                   `s':C->bool`] SUBMODULE_MODULE_SPAN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
    REWRITE_TAC[algebra_module; submodule] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(h:A->B) a`; `x:C`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC(SET_RULE
                 `(s:C->bool) SUBSET t ==> (g:C->bool) INTER s SUBSET t`) THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]]);;

let FINITE_TYPE_ALGEBRA_TRANS = prove
 (`!r s t (h:A->B) (k:B->C).
        finite_type_algebra (r,s) h /\ finite_type_algebra (s,t) k
        ==> finite_type_algebra (r,t) (k o h)`,
  REWRITE_TAC[finite_type_algebra] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (k:B->C) b UNION c` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; UNION_SUBSET] THEN
  SUBGOAL_THEN `IMAGE (k:B->C) b SUBSET ring_carrier t` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
    check (fun th -> is_eq(concl th) && rand(concl th) = `t:C ring`)) THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  REWRITE_TAC[SUBRING_SUBRING_GENERATED; UNION_SUBSET] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `s:B ring`)) THEN
    MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `k:B->C`;
                   `IMAGE (h:A->B) (ring_carrier r) UNION b`]
                  SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[UNION_SUBSET] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBRING_GENERATED_MONO THEN
    REWRITE_TAC[IMAGE_UNION; IMAGE_o] THEN SET_TAC[];
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE ((k:B->C) o (h:A->B)) (ring_carrier r) UNION
                IMAGE k b UNION c` THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:B->C`]
                  RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[ring_homomorphism]]);;

let FINITE_ALGEBRA_EPIMORPHIC_IMAGE = prove
 (`!r s t (h:A->B) (k:A->C) f.
        finite_algebra (r,s) h /\
        algebra_homomorphism (r,s,t) (h,k) f /\ ring_epimorphism(s,t) f
        ==> finite_algebra (r,t) k`,
  REWRITE_TAC[finite_algebra] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `(f:B->C) o (h:A->B)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism; ring_epimorphism]) THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`algebra_module (r:A ring,s:B ring) h`; `f:B->C`] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_EPIMORPHISM_GEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `(f:B->C) o (h:A->B)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism; ring_epimorphism]) THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[ring_epimorphism]) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]]);;

let FINITE_TYPE_ALGEBRA_EPIMORPHIC_IMAGE = prove
 (`!r s t (h:A->B) (k:A->C) f.
        finite_type_algebra (r,s) h /\
        algebra_homomorphism (r,s,t) (h,k) f /\ ring_epimorphism(s,t) f
        ==> finite_type_algebra (r,t) k`,
  REWRITE_TAC[finite_type_algebra; algebra_homomorphism; ring_epimorphism] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `(f:B->C) o (h:A->B)` THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (f:B->C) b` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  SUBGOAL_THEN
   `IMAGE (k:A->C) (ring_carrier r) UNION IMAGE (f:B->C) b =
    IMAGE f (IMAGE (h:A->B) (ring_carrier r) UNION b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[IMAGE_UNION; GSYM IMAGE_o] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `f:B->C`;
                 `IMAGE (h:A->B) (ring_carrier r) UNION b`]
                SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism]) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let FINITE_ALGEBRA_QUOTIENT_RING = prove
 (`!r s (h:A->B) j.
        finite_algebra (r,s) h /\ ring_ideal s j
        ==> finite_algebra (r,quotient_ring s j) (ring_coset s j o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ALGEBRA_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `ring_coset s (j:B->bool)`] THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; algebra_homomorphism; o_THM;
               RING_HOMOMORPHISM_RING_COSET]);;

let FINITE_TYPE_ALGEBRA_QUOTIENT_RING = prove
 (`!r s (h:A->B) j.
        finite_type_algebra (r,s) h /\ ring_ideal s j
        ==> finite_type_algebra (r,quotient_ring s j) (ring_coset s j o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_TYPE_ALGEBRA_EPIMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`s:B ring`; `h:A->B`; `ring_coset s (j:B->bool)`] THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; algebra_homomorphism; o_THM;
               RING_HOMOMORPHISM_RING_COSET]);;

let FINITE_ALGEBRA_EPIMORPHISM = prove
 (`!r s (h:A->B). ring_epimorphism(r,s) h ==> finite_algebra (r,s) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  ASM_REWRITE_TAC[finite_algebra; finitely_generated_module; algebra_module;
                  RING_ADDITIVE_GROUP] THEN
  EXISTS_TAC `{ring_1 s:B}` THEN
  REWRITE_TAC[FINITE_SING; SING_SUBSET; RING_1] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group s:B group`;
                 `\a x. ring_mul s ((h:A->B) a) x`; `ring_1 s:B`]
                MODULE_SPAN_SING) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  ASM_MESON_TAC[RING_MUL_RID]);;

let FINITE_TYPE_ALGEBRA_EPIMORPHISM = prove
 (`!r s (h:A->B). ring_epimorphism(r,s) h ==> finite_type_algebra (r,s) h`,
  SIMP_TAC[FINITE_ALGEBRA_EPIMORPHISM; FINITE_IMP_FINITE_TYPE_ALGEBRA]);;

(* ------------------------------------------------------------------------- *)
(* The tensor product of two r-algebras h: r -> s and k: r -> t as a ring.   *)
(* Its carrier and additive structure are those of the tensor product of     *)
(* the algebra modules. For w in the tensor product, (a,b) |-> w multiplied  *)
(* by a on the left and by b on the right is bilinear, and linear in w, so   *)
(* MODULE_BILINEAR_TENSOR_LIFT_PARAM lifts it to a bilinear product z w      *)
(* with (a (x) b) (a' (x) b') = (a a') (x) (b b').                           *)
(* ------------------------------------------------------------------------- *)

let tensor_ring_mul = new_definition
 `tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) =
    \z w. tensor_lift r (algebra_module (r,s) h,algebra_module (r,t) k)
           (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
           (\a b. tensor_module_map r
                   (algebra_module (r,s) h,algebra_module (r,t) k)
                   (algebra_module (r,s) h,algebra_module (r,t) k)
                   (ring_mul s a) (ring_mul t b) w) z`;;

let MODULE_TENSOR_IN_CARRIER_ALGEBRA_MODULE = prove
 (`!r s t (h:A->B) (k:A->C) x y.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        x IN ring_carrier s /\ y IN ring_carrier t
        ==> module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k) x y
            IN group_carrier(FST(tensor_module r
                 (algebra_module (r,s) h,algebra_module (r,t) k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP]);;

let TENSOR_MODULE_MAP_RING_MUL = prove
 (`!r s t (h:A->B) (k:A->C) a b.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        a IN ring_carrier s /\ b IN ring_carrier t
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
             (tensor_module_map r
               (algebra_module (r,s) h,algebra_module (r,t) k)
               (algebra_module (r,s) h,algebra_module (r,t) k)
               (ring_mul s a) (ring_mul t b)) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                   ==> tensor_module_map r
                        (algebra_module (r,s) h,algebra_module (r,t) k)
                        (algebra_module (r,s) h,algebra_module (r,t) k)
                        (ring_mul s a) (ring_mul t b)
                        (module_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k) x y) =
                       module_tensor r
                        (algebra_module (r,s) h,algebra_module (r,t) k)
                        (ring_mul s a x) (ring_mul t b y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `ring_mul s (a:B)`; `ring_mul t (b:C)`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
               MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]);;

let MODULE_BILINEAR_TENSOR_RING_MUL = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> module_bilinear r
             (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
             (tensor_ring_mul (r,s,t) (h,k)) /\
            (!a b w. a IN ring_carrier s /\ b IN ring_carrier t /\
                     w IN group_carrier(FST(tensor_module r
                            (algebra_module (r,s) h,algebra_module (r,t) k)))
                     ==> tensor_ring_mul (r,s,t) (h,k)
                          (module_tensor r
                            (algebra_module (r,s) h,algebra_module (r,t) k)
                            a b) w =
                         tensor_module_map r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          (ring_mul s a) (ring_mul t b) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tensor_ring_mul] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                TENSOR_MODULE_MAP_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s) /\
    (!c. c IN ring_carrier r ==> (k:A->C) c IN ring_carrier t)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module r
              (algebra_module (r:A ring,s:B ring) (h:A->B),
               algebra_module (r:A ring,t:C ring) (k:A->C))))
        ==> module_bilinear r
             (algebra_module (r,s) h,algebra_module (r,t) k,
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
             (\a b. tensor_module_map r
                     (algebra_module (r,s) h,algebra_module (r,t) k)
                     (algebra_module (r,s) h,algebra_module (r,t) k)
                     (ring_mul s a) (ring_mul t b) w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BILINEAR_TENSOR_MODULE_PARAM THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE; ALGEBRA_MODULE;
                 RING_ADDITIVE_GROUP; ETA_AX] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULE_BILINEAR_GEN; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; GSYM RING_MUL_ASSOC; RING_MUL; RING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`;
    `\w a b. tensor_module_map r
              (algebra_module (r:A ring,s:B ring) (h:A->B),
               algebra_module (r:A ring,t:C ring) (k:A->C))
              (algebra_module (r,s) h,algebra_module (r,t) k)
              (ring_mul s a) (ring_mul t b) w`]
   MODULE_BILINEAR_TENSOR_LIFT_PARAM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE; ETA_AX;
                 ALGEBRA_MODULE; RING_ADDITIVE_GROUP];
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`;
    `\a b. tensor_module_map r
            (algebra_module (r:A ring,s:B ring) (h:A->B),
             algebra_module (r:A ring,t:C ring) (k:A->C))
            (algebra_module (r,s) h,algebra_module (r,t) k)
            (ring_mul s a) (ring_mul t b) (w:(B#C->A)->bool)`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE; ALGEBRA_MODULE;
               RING_ADDITIVE_GROUP]);;

let TENSOR_RING_MUL_TENSOR = prove
 (`!r s t (h:A->B) (k:A->C) x y x' y'.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        x IN ring_carrier s /\ y IN ring_carrier t /\
        x' IN ring_carrier s /\ y' IN ring_carrier t
        ==> tensor_ring_mul (r,s,t) (h,k)
             (module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                            x y)
             (module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                            x' y') =
            module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                          (ring_mul s x x') (ring_mul t y y')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `x:B`; `y:C`] TENSOR_MODULE_MAP_RING_MUL) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_IN_CARRIER_ALGEBRA_MODULE]);;

let TENSOR_RING_MUL_SYM = prove
 (`!r s t (h:A->B) (k:A->C) z w.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k))) /\
        w IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k)))
        ==> tensor_ring_mul (r,s,t) (h,k) z w =
            tensor_ring_mul (r,s,t) (h,k) w z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`;
    `tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k)`;
    `\z w. tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k) w z`]
   MODULE_BILINEAR_TENSOR_MODULE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_TENSOR_MODULE] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BILINEAR_SWAP) THEN REWRITE_TAC[];
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR] THEN
      BINOP_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TENSOR_RING_MUL_LID = prove
 (`!r s t (h:A->B) (k:A->C) w.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        w IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k)))
        ==> tensor_ring_mul (r,s,t) (h,k)
             (module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                            (ring_1 s) (ring_1 t)) w = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  ASM_REWRITE_TAC[MODULE_BILINEAR_ALT] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(w:(B#C->A)->bool) IN group_carrier(FST(tensor_module r
      (algebra_module (r:A ring,s:B ring) (h:A->B),
       algebra_module (r:A ring,t:C ring) (k:A->C))))` THEN
  SPEC_TAC(`w:(B#C->A)->bool`,`w:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
  EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                               algebra_module (r:A ring,t:C ring) k)` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID; RING_1;
               MODULE_TENSOR_IN_CARRIER_ALGEBRA_MODULE; ETA_AX] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_1; RING_MUL_LID]);;

let TENSOR_RING_MUL_ASSOC = prove
 (`!r s t (h:A->B) (k:A->C) z w v.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k))) /\
        w IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k))) /\
        v IN group_carrier(FST(tensor_module r
               (algebra_module (r,s) h,algebra_module (r,t) k)))
        ==> tensor_ring_mul (r,s,t) (h,k) z
             (tensor_ring_mul (r,s,t) (h,k) w v) =
            tensor_ring_mul (r,s,t) (h,k)
             (tensor_ring_mul (r,s,t) (h,k) z w) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k)`]
   MODULE_BILINEAR_TENSOR_MODULE_ASSOC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_BILINEAR_TENSOR_RING_MUL] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_MUL; RING_MUL_ASSOC];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let tensor_ring = new_definition
 `tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) =
    ring(group_carrier(FST(tensor_module r
                            (algebra_module (r,s) h,algebra_module (r,t) k))),
         group_id(FST(tensor_module r
                       (algebra_module (r,s) h,algebra_module (r,t) k))),
         module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                       (ring_1 s) (ring_1 t),
         group_inv(FST(tensor_module r
                        (algebra_module (r,s) h,algebra_module (r,t) k))),
         group_mul(FST(tensor_module r
                        (algebra_module (r,s) h,algebra_module (r,t) k))),
         tensor_ring_mul (r,s,t) (h,k))`;;

let TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_carrier(tensor_ring (r,s,t) (h,k)) =
            group_carrier(FST(tensor_module r
                           (algebra_module (r,s) h,algebra_module (r,t) k))) /\
            ring_0(tensor_ring (r,s,t) (h,k)) =
            group_id(FST(tensor_module r
                          (algebra_module (r,s) h,algebra_module (r,t) k))) /\
            ring_1(tensor_ring (r,s,t) (h,k)) =
            module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                          (ring_1 s) (ring_1 t) /\
            ring_neg(tensor_ring (r,s,t) (h,k)) =
            group_inv(FST(tensor_module r
                           (algebra_module (r,s) h,algebra_module (r,t) k))) /\
            ring_add(tensor_ring (r,s,t) (h,k)) =
            group_mul(FST(tensor_module r
                           (algebra_module (r,s) h,algebra_module (r,t) k))) /\
            ring_mul(tensor_ring (r,s,t) (h,k)) =
            tensor_ring_mul (r,s,t) (h,k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl tensor_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM tensor_ring] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `abelian_group(FST(tensor_module r
        (algebra_module (r:A ring,s:B ring) (h:A->B),
         algebra_module (r:A ring,t:C ring) (k:A->C))))`
    ASSUME_TAC THENL
     [MESON_TAC[MODULE_TENSOR_MODULE; MODULE_IMP_ABELIAN_GROUP; PAIR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                  MODULE_BILINEAR_TENSOR_RING_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_BILINEAR_GEN] o
               CONJUNCT1) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID];
      ASM_SIMP_TAC[RING_1; MODULE_TENSOR_IN_CARRIER_ALGEBRA_MODULE];
      SIMP_TAC[GROUP_INV];
      SIMP_TAC[GROUP_MUL];
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[GSYM abelian_group];
      SIMP_TAC[GROUP_MUL_ASSOC];
      SIMP_TAC[GROUP_MUL_LID];
      SIMP_TAC[GROUP_MUL_LINV];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_MUL_SYM THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_MUL_ASSOC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_MUL_LID THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN
    ASM_REWRITE_TAC[ring_carrier; ring_0; ring_1; ring_neg;
                    ring_add; ring_mul]]);;

(* ------------------------------------------------------------------------- *)
(* The structure maps s -> s (x) t <- t, x |-> x (x) 1 and y |-> 1 (x) y,    *)
(* the r-algebra structure of s (x) t, and its universal property as the     *)
(* coproduct of r-algebras. In s (x) t, (x (x) y) (x' (x) y') =              *)
(* x x' (x) y y' (TENSOR_RING_MUL_INL_INR_MUL), so (x (x) y)^n = x^n (x) y^n *)
(* (MODULE_TENSOR_RING_POW), and inl is also an algebra map over the         *)
(* structure map inr o k (ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL_ALT). The     *)
(* composite inl o h is a structure map of s (x) t                           *)
(* (RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE), inr y * inl x = x (x) y        *)
(* (TENSOR_RING_MUL_INR_INL), the algebra module of s (x) t is the tensor    *)
(* module of the algebra modules (TENSOR_RING_ALGEBRA_MODULE), with the same *)
(* linear maps out of it (MODULE_HOMOMORPHISM_TENSOR_RING_ALGEBRA_MODULE),   *)
(* and linear maps on it are determined by their values on pure tensors      *)
(* (TENSOR_RING_LINEAR_EQ), as are the functionals P o L for a linear map L  *)
(* into another algebra (TENSOR_RING_DUAL_PULLBACK_EQ). If p is a prime with *)
(* p = 0 in k, the p-th power of an element of s (x) s lies in the span of   *)
(* the x^p (x) y^p (TENSOR_RING_FROBENIUS_SPAN); that of an element of the   *)
(* span of the a (x) b with a in X and b in Y lies in the span of the a^p    *)
(* (x) b^p (TENSOR_RING_FROBENIUS_SPAN_GEN); and the p^n-th powers lie in    *)
(* the span of the x^(p^n) (x) y^(p^n) (TENSOR_RING_FROBENIUS_SPAN_POW).     *)
(* ------------------------------------------------------------------------- *)

let tensor_ring_inl = new_definition
 `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) x =
    module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                  x (ring_1 t)`;;

let tensor_ring_inr = new_definition
 `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) y =
    module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                  (ring_1 s) y`;;

let RING_ADDITIVE_GROUP_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_additive_group(tensor_ring (r,s,t) (h,k)) =
            FST(tensor_module r
                 (algebra_module (r,s) h,algebra_module (r,t) k))`,
  SIMP_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; TENSOR_RING]);;

let TENSOR_RING_MODULE_TENSOR = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                   ==> module_tensor r
                        (algebra_module (r,s) h,algebra_module (r,t) k) x y IN
                       ring_carrier(tensor_ring (r,s,t) (h,k))) /\
            (!x x' y. x IN ring_carrier s /\ x' IN ring_carrier s /\
                      y IN ring_carrier t
                      ==> module_tensor r
                           (algebra_module (r,s) h,algebra_module (r,t) k)
                           (ring_add s x x') y =
                          ring_add (tensor_ring (r,s,t) (h,k))
                           (module_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y)
                           (module_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x' y)) /\
            (!x y y'. x IN ring_carrier s /\ y IN ring_carrier t /\
                      y' IN ring_carrier t
                      ==> module_tensor r
                           (algebra_module (r,s) h,algebra_module (r,t) k)
                           x (ring_add t y y') =
                          ring_add (tensor_ring (r,s,t) (h,k))
                           (module_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y)
                           (module_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y')) /\
            (!c x y. c IN ring_carrier r /\ x IN ring_carrier s /\
                     y IN ring_carrier t
                     ==> module_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          (ring_mul s (h c) x) y =
                         module_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          x (ring_mul t (k c) y)) /\
            (!x y x' y'. x IN ring_carrier s /\ y IN ring_carrier t /\
                         x' IN ring_carrier s /\ y' IN ring_carrier t
                         ==> ring_mul (tensor_ring (r,s,t) (h,k))
                              (module_tensor r
                                (algebra_module (r,s) h,algebra_module (r,t) k)
                                x y)
                              (module_tensor r
                                (algebra_module (r,s) h,algebra_module (r,t) k)
                                x' y') =
                             module_tensor r
                              (algebra_module (r,s) h,algebra_module (r,t) k)
                              (ring_mul s x x') (ring_mul t y y'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  ASM_SIMP_TAC[TENSOR_RING; TENSOR_RING_MUL_TENSOR]);;

let MODULE_TENSOR_RING_POW = prove
 (`!k (s:B ring) (t:C ring) (h:A->B) (g:A->C) x y n.
     ring_homomorphism(k,s) h /\ ring_homomorphism(k,t) g /\ x IN ring_carrier
         s /\ y IN ring_carrier t
     ==> ring_pow (tensor_ring (k,s,t) (h:A->B,g:A->C)) (module_tensor k
         (algebra_module (k,s) (h:A->B),algebra_module (k,t) (g:A->C)) x y) n =
         module_tensor k (algebra_module (k,s) (h:A->B),algebra_module (k,t)
         (g:A->C)) (ring_pow s x n) (ring_pow t y n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:A->C`]
      TENSOR_RING_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `g:A->C`]
         TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow] THEN
  ASM_SIMP_TAC[RING_POW]);;

let RING_HOMOMORPHISM_TENSOR_RING_INL = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_homomorphism(s,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; tensor_ring_inl] THEN
  ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_1; RING_MUL_LID] THEN
  ASM_SIMP_TAC[TENSOR_RING]);;

let RING_HOMOMORPHISM_TENSOR_RING_INR = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_homomorphism(t,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inr (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; tensor_ring_inr] THEN
  ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_1; RING_MUL_LID] THEN
  ASM_SIMP_TAC[TENSOR_RING]);;

let RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ring_homomorphism(r,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k) o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL]);;

let TENSOR_RING_INL_INR = prove
 (`!r s t (h:A->B) (k:A->C) c.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        c IN ring_carrier r
        ==> tensor_ring_inl (r,s,t) (h,k) (h c) =
            tensor_ring_inr (r,s,t) (h,k) (k c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_ring_inl; tensor_ring_inr] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                TENSOR_RING_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `ring_1 s:B`; `ring_1 t:C`] o
             CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier s /\ (k:A->C) c IN ring_carrier t`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID]);;

let TENSOR_RING_MUL_INL_INR = prove
 (`!r s t (h:A->B) (k:A->C) x y.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        x IN ring_carrier s /\ y IN ring_carrier t
        ==> ring_mul (tensor_ring (r,s,t) (h,k))
             (tensor_ring_inl (r,s,t) (h,k) x)
             (tensor_ring_inr (r,s,t) (h,k) y) =
            module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                          x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_ring_inl; tensor_ring_inr] THEN
  ASM_SIMP_TAC[TENSOR_RING_MODULE_TENSOR; RING_1; RING_MUL_LID;
               RING_MUL_RID]);;

let TENSOR_RING_MUL_INL_INR_MUL = prove
 (`!r s t (h:A->B) (k:A->C) x x' y y'.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        x IN ring_carrier s /\ x' IN ring_carrier s /\
        y IN ring_carrier t /\ y' IN ring_carrier t
        ==> ring_mul (tensor_ring (r,s,t) (h,k))
             (ring_mul (tensor_ring (r,s,t) (h,k))
                (tensor_ring_inl (r,s,t) (h,k) x)
                (tensor_ring_inr (r,s,t) (h,k) y))
             (ring_mul (tensor_ring (r,s,t) (h,k))
                (tensor_ring_inl (r,s,t) (h,k) x')
                (tensor_ring_inr (r,s,t) (h,k) y')) =
            ring_mul (tensor_ring (r,s,t) (h,k))
             (tensor_ring_inl (r,s,t) (h,k) (ring_mul s x x'))
             (tensor_ring_inr (r,s,t) (h,k) (ring_mul t y y'))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inl (r,s,t) (h:A->B,k:A->C)) /\
    ring_homomorphism(t,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inr (r,s,t) (h:A->B,k:A->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  ASSUM_LIST(fun thl ->
    ASM_SIMP_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_MUL) thl)) THEN
  MATCH_MP_TAC(GEN_ALL(RING_RULE
   `ring_mul (r:D ring) (ring_mul r a b) (ring_mul r c d) =
    ring_mul r (ring_mul r a c) (ring_mul r b d)`)) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
   [EXISTS_TAC `s:B ring`; EXISTS_TAC `t:C ring`;
    EXISTS_TAC `s:B ring`; EXISTS_TAC `t:C ring`] THEN
  ASM_REWRITE_TAC[]);;

let TENSOR_RING_MUL_INR_INL = prove
 (`!r s t (h:A->B) (k:A->C) x y.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        x IN ring_carrier s /\ y IN ring_carrier t
        ==> ring_mul (tensor_ring (r,s,t) (h,k))
             (tensor_ring_inr (r,s,t) (h,k) y)
             (tensor_ring_inl (r,s,t) (h,k) x) =
            module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                          x y`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (tensor_ring (r,s,t) (h,k))
      (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) x)
      (tensor_ring_inr (r,s,t) (h,k) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `t:C ring`; EXISTS_TAC `s:B ring`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    MATCH_MP_TAC TENSOR_RING_MUL_INL_INR THEN ASM_REWRITE_TAC[]]);;

let TENSOR_RING_SMUL = prove
 (`!r s t (h:A->B) (k:A->C) c z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        c IN ring_carrier r /\ z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> ring_mul (tensor_ring (r,s,t) (h,k))
             (tensor_ring_inl (r,s,t) (h,k) (h c)) z =
            SND(tensor_module r
                 (algebra_module (r,s) h,algebra_module (r,t) k)) c z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_BILINEAR_ALT] o
             CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  UNDISCH_TAC
   `(z:(B#C->A)->bool) IN ring_carrier(tensor_ring (r,s,t) (h,k))` THEN
  ASM_SIMP_TAC[TENSOR_RING; tensor_ring_inl] THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
  EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                               algebra_module (r:A ring,t:C ring) k)` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_SCALAR_GEN; RING_1;
               ETA_AX; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_1; RING_MUL_LID]);;

let TENSOR_RING_FROBENIUS_SPAN = prove
 (`!k s (h:A->B) p z.
     ring_homomorphism(k,s) h /\ prime p /\ ring_of_num k p = ring_0 k /\
     z IN ring_carrier(tensor_ring (k,s,s) (h,h))
     ==> ring_pow (tensor_ring (k,s,s) (h,h)) z p IN
         module_span k (tensor_module k
                        (algebra_module (k,s) h,algebra_module (k,s) h))
           {module_tensor k
            (algebra_module (k,s) h,algebra_module (k,s) h) a b | a,b |
            a IN {ring_pow s x p | x | x IN ring_carrier s} /\
            b IN {ring_pow s x p | x | x IN ring_carrier s}}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
  [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
         TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
    [c0;z0;_;n0;a0;_] -> MAP_EVERY ASSUME_TAC [c0;z0;n0;a0]
  | _ -> failwith "TENSOR_RING conjuncts") THEN
  SUBGOAL_THEN `ring_homomorphism(k,tensor_ring (k,s,s) (h:A->B,h))
      (tensor_ring_inl (k,s,s) (h,h) o h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (tensor_ring (k,s,s) (h:A->B,h)) p = ring_0
                (tensor_ring (k,s,s) (h,h))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
                REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                                 th)]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  ABBREV_TAC `SP = module_span k
              (tensor_module k (algebra_module (k,s) h,algebra_module (k,s) h))
           {module_tensor k
            (algebra_module (k,s) (h:A->B),algebra_module (k,s) h) a b | a,b |
            a IN {ring_pow s x p | x | x IN ring_carrier s} /\
            b IN {ring_pow s x p | x | x IN ring_carrier s}}` THEN
  SUBGOAL_THEN
   `SP SUBSET ring_carrier(tensor_ring (k,s,s) (h:A->B,h)) /\
    ring_0 (tensor_ring (k,s,s) (h,h)) IN SP /\
    (!x y. x IN SP /\ y IN SP ==> ring_add (tensor_ring (k,s,s) (h,h))
     x y IN SP) /\
    (!x. x IN SP ==> ring_neg (tensor_ring (k,s,s) (h,h)) x IN SP) /\
    (!c x. c IN ring_carrier k /\ x IN SP
           ==> ring_mul (tensor_ring (k,s,s) (h,h)) (tensor_ring_inl (k,s,s)
               (h,h) (h c)) x IN SP) /\
    (!a b. a IN ring_carrier s /\ b IN ring_carrier s
           ==> module_tensor k (algebra_module (k,s) h,algebra_module (k,s) h)
                 (ring_pow s a p) (ring_pow s b p) IN SP)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `tensor_module k
                    (algebra_module (k,s) (h:A->B),algebra_module (k,s) h)`;
                   `{module_tensor k (algebra_module (k,s)
                       (h:A->B),algebra_module (k,s) h) a b | a,b |
                     a IN {ring_pow s x p | x | x IN ring_carrier s} /\
                     b IN {ring_pow s x p | x | x IN ring_carrier s}}`]
                       SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; SUBMODULE_GEN; subgroup_of] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                     `h:A->B`; `c:A`;
                     `x:(B#B->A)->bool`] TENSOR_RING_SMUL) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN EXPAND_TAC "SP" THEN
      MP_TAC(ISPECL [`k:A ring`;
        `FST(tensor_module k
             (algebra_module (k,s) (h:A->B),algebra_module (k,s) h))`;
        `SND(tensor_module k
             (algebra_module (k,s) (h:A->B),algebra_module (k,s) h))`;
        `{module_tensor k
          (algebra_module (k,s) (h:A->B),algebra_module (k,s) h) a b | a,b |
          a IN {ring_pow s x p | x | x IN ring_carrier s} /\
          b IN {ring_pow s x p | x | x IN ring_carrier s}}`;
        `module_tensor k (algebra_module (k,s) (h:A->B),algebra_module (k,s) h)
           (ring_pow s a p) (ring_pow s b p)`] IN_MODULE_SPAN_SUPERSET) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN REPEAT
        STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `ring_carrier(tensor_ring (k,s,s) (h:A->B,h))`)) THEN
        MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
          TENSOR_RING_MODULE_TENSOR) THEN
        ASM_SIMP_TAC[RING_POW];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(tensor_ring (k,s,s) (h:A->B,h)) SUBSET
    {z | z IN ring_carrier(tensor_ring (k,s,s) (h,h)) /\
         ring_pow (tensor_ring (k,s,s) (h,h)) z p IN SP}`
  MP_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(algebra_module (k,s) (h:A->B))`;
      `SND(algebra_module (k,s) (h:A->B))`;
                 `FST(algebra_module (k,s) (h:A->B))`;
                 `SND(algebra_module (k,s) (h:A->B))`]
    MODULE_SPAN_MODULE_TENSOR) THEN
  REWRITE_TAC[PAIR] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check
              (fun th -> is_eq(concl th) &&
    lhs(concl th) = `ring_carrier(tensor_ring (k,s,s) (h:A->B,h))`)) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `FST(tensor_module k
                      (algebra_module (k,s) (h:A->B),algebra_module (k,s) h))`;
                 `SND(tensor_module k
                      (algebra_module (k,s) (h:A->B),algebra_module (k,s) h))`;
                 `{module_tensor k (algebra_module (k,s)
                     (h:A->B),algebra_module (k,s) h) x y | x,y |
                   x IN group_carrier(FST(algebra_module (k,s) h)) /\
                   y IN group_carrier(FST(algebra_module (k,s) h))}`;
                 `{z | z IN ring_carrier(tensor_ring (k,s,s) (h:A->B,h)) /\
                       ring_pow (tensor_ring (k,s,s) (h,h)) z p IN SP}`]
    MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
  [REWRITE_TAC[SUBMODULE_GEN; subgroup_of] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) &&
    (let l = lhs(concl th) in is_comb l && rand l =
     `tensor_ring (k,s,s) (h:A->B,h)` &&
     mem (fst(dest_const(rator l)))
       ["ring_carrier";"ring_0";"ring_neg";"ring_add"])))) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k
                    ==> tensor_ring_inl (k,s,s) (h:A->B,h) (h a) IN
                        ring_carrier(tensor_ring (k,s,s) (h,h))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `tensor_ring (k,s,s) (h:A->B,h)`;
        `tensor_ring_inl (k,s,s) (h:A->B,h) o h`;
                   `a:A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_0];
    ASM_SIMP_TAC[RING_0; RING_POW_ZERO];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_POW_NEG] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_FRESHMAN_PRIME];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:(B#B->A)->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                   `h:A->B`; `a:A`;
                   `x:(B#B->A)->bool`] TENSOR_RING_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `tensor_ring (k,s,s) (h:A->B,h)`;
        `tensor_ring_inl (k,s,s) (h:A->B,h) o h`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP
        th (ASSUME `(a:A) IN ring_carrier (k:A ring)`))]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW]];
   REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; ALGEBRA_MODULE;
               RING_ADDITIVE_GROUP] THEN
  X_GEN_TAC `w:(B#B->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
             (X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
      TENSOR_RING_MODULE_TENSOR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `x:B`; `y:B`]
    TENSOR_RING_MUL_INL_INR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `tensor_ring_inl (k,s,s) (h:A->B,h) x IN
                ring_carrier(tensor_ring (k,s,s) (h,h)) /\
                tensor_ring_inr (k,s,s) (h:A->B,h) y IN
                  ring_carrier(tensor_ring (k,s,s) (h,h))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC
    `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  MP_TAC(ISPECL [`s:B ring`; `tensor_ring (k,s,s) (h:A->B,h)`;
                 `tensor_ring_inl (k,s,s) (h:A->B,h)`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  DISCH_THEN(fun th ->
             REWRITE_TAC[GSYM(MATCH_MP th
                              (ASSUME `(x:B) IN ring_carrier s`))]) THEN
  MP_TAC(ISPECL [`s:B ring`; `tensor_ring (k,s,s) (h:A->B,h)`;
                 `tensor_ring_inr (k,s,s) (h:A->B,h)`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
  DISCH_THEN(fun th ->
             REWRITE_TAC[GSYM(MATCH_MP th
                              (ASSUME `(y:B) IN ring_carrier s`))]) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `ring_pow s x p:B`; `ring_pow s y p:B`]
                   TENSOR_RING_MUL_INL_INR) THEN
  ASM_SIMP_TAC[RING_POW]]);;

let TENSOR_RING_FROBENIUS_SPAN_GEN = prove
 (`!k (s:B ring) (h:A->B) p X Y z.
     ring_homomorphism(k,s) h /\ prime p /\ ring_of_num k p = ring_0 k /\
     X SUBSET ring_carrier s /\ Y SUBSET ring_carrier s /\
     z IN module_span k (tensor_module k (algebra_module (k,s)
         (h:A->B),algebra_module (k,s) (h:A->B))) {module_tensor k
         (algebra_module (k,s) (h:A->B),algebra_module (k,s) (h:A->B)) a b |
         a IN (X:B->bool) /\ b IN (Y:B->bool)}
     ==> ring_pow (tensor_ring (k,s,s) (h:A->B,h)) z p IN module_span k
         (tensor_module k (algebra_module (k,s) (h:A->B),algebra_module (k,s)
         (h:A->B))) {module_tensor k (algebra_module (k,s)
         (h:A->B),algebra_module (k,s) (h:A->B)) (ring_pow s a p) (ring_pow s b
         p) | a IN (X:B->bool) /\ b IN (Y:B->bool)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module k (algebra_module (k,s) (h:A->B))` ASSUME_TAC THENL
      [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,tensor_ring (k,s,s) (h:A->B,h))
      (tensor_ring_inl (k,s,s) (h:A->B,h) o h)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (tensor_ring (k,s,s) (h:A->B,h)) p = ring_0
      (tensor_ring (k,s,s) (h:A->B,h))` ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ASSUME `ring_homomorphism(k,tensor_ring (k,s,s) (h:A->B,h))
          (tensor_ring_inl (k,s,s) (h:A->B,h) o h)`))) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
        `ring_homomorphism(k,tensor_ring (k,s,s) (h:A->B,h)) (tensor_ring_inl
        (k,s,s) (h:A->B,h) o h)`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
         TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> match CONJUNCTS th with
    [c0;z0;_;n0;a0;_] -> MAP_EVERY ASSUME_TAC [c0;z0;n0;a0]
  | _ -> failwith "TENSOR_RING conjuncts") THEN
  SUBGOAL_THEN `submodule k (tensor_module k (algebra_module (k,s)
      (h:A->B),algebra_module (k,s) (h:A->B))) (module_span k (tensor_module k
      (algebra_module (k,s) (h:A->B),algebra_module (k,s) (h:A->B)))
      {module_tensor k (algebra_module (k,s) (h:A->B),algebra_module (k,s)
      (h:A->B)) (ring_pow s a p) (ring_pow s b p) | a IN (X:B->bool) /\ b IN
      (Y:B->bool)})` MP_TAC THENL
   [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN REWRITE_TAC[MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) &&
    (let l = lhs(concl th) in is_comb l && rand l =
     `tensor_ring (k,s,s) (h:A->B,h)` &&
     mem (fst(dest_const(rator l)))
       ["ring_carrier";"ring_0";"ring_neg";"ring_add"])))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module_span k (tensor_module k (algebra_module (k,s)
      (h:A->B),algebra_module (k,s) (h:A->B))) {module_tensor k (algebra_module
      (k,s) (h:A->B),algebra_module (k,s) (h:A->B)) a b | a IN (X:B->bool) /\
      b IN (Y:B->bool)} SUBSET {w | w IN ring_carrier(tensor_ring (k,s,s)
      (h:A->B,h)) /\ ring_pow (tensor_ring (k,s,s) (h:A->B,h)) w p IN
      module_span k (tensor_module k (algebra_module (k,s)
      (h:A->B),algebra_module (k,s) (h:A->B))) {module_tensor k (algebra_module
      (k,s) (h:A->B),algebra_module (k,s) (h:A->B)) (ring_pow s a p) (ring_pow
      s b p) | a IN (X:B->bool) /\ b IN (Y:B->bool)}}` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o SPEC
        `z:(B#B->A)->bool`) THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(tensor_module k (algebra_module (k,s)
      (h:A->B),algebra_module (k,s) (h:A->B)))`; `SND(tensor_module k
      (algebra_module (k,s) (h:A->B),algebra_module (k,s) (h:A->B)))`;
      `{module_tensor k (algebra_module (k,s) (h:A->B),algebra_module (k,s)
      (h:A->B)) a b | a IN (X:B->bool) /\ b IN (Y:B->bool)}`; `{w | w IN
      ring_carrier(tensor_ring (k,s,s) (h:A->B,h)) /\ ring_pow (tensor_ring
      (k,s,s) (h:A->B,h)) w p IN module_span k (tensor_module k (algebra_module
      (k,s) (h:A->B),algebra_module (k,s) (h:A->B))) {module_tensor k
      (algebra_module (k,s) (h:A->B),algebra_module (k,s) (h:A->B)) (ring_pow s
      a p) (ring_pow s b p) | a IN (X:B->bool) /\ b IN (Y:B->bool)}}`]
      MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET; IN_ELIM_THM; IN_INTER] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
         TENSOR_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
  [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[RING_0];
    ASM_SIMP_TAC[RING_POW_ZERO];
    X_GEN_TAC `(x:(B#B->A)->bool)` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG;
        RING_POW_NEG] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`(x:(B#B->A)->bool)`; `y:(B#B->A)->bool`] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_FRESHMAN_PRIME];
    MAP_EVERY X_GEN_TAC [`c:A`; `(x:(B#B->A)->bool)`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
        `c:A`; `(x:(B#B->A)->bool)`] TENSOR_RING_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `tensor_ring_inl (k,s,s) (h:A->B,h) ((h:A->B) c) IN
        ring_carrier(tensor_ring (k,s,s) (h:A->B,h))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `tensor_ring (k,s,s) (h:A->B,h)`;
         `tensor_ring_inl (k,s,s) (h:A->B,h) o (h:A->B)`; `c:A`]
         RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_POW] THEN
    MP_TAC(SPECL [`c:A`; `p:num`] (MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
        `ring_homomorphism(k,tensor_ring (k,s,s) (h:A->B,h)) (tensor_ring_inl
        (k,s,s) (h:A->B,h) o h)`))) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
        `ring_pow (k:A ring) (c:A) p`;
                   `ring_pow (tensor_ring (k,s,s) (h:A->B,h))
                       (x:(B#B->A)->bool) p`] TENSOR_RING_SMUL) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "SND"))
        (concl th))) THEN
    ASM_SIMP_TAC[RING_POW];
    X_GEN_TAC `w:(B#B->A)->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl
        th) = `w:(B#B->A)->bool`)) THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier s /\ (b:B) IN ring_carrier s`
      STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   `a:B`; `b:B`; `p:num`]
      MODULE_TENSOR_RING_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:A ring`; `FST(tensor_module k
        (algebra_module (k,s) (h:A->B),algebra_module (k,s) (h:A->B)))`;
        `SND(tensor_module k (algebra_module (k,s) (h:A->B),algebra_module
        (k,s) (h:A->B)))`;
      `{module_tensor k (algebra_module (k,s) (h:A->B),algebra_module (k,s)
          (h:A->B)) (ring_pow s a p) (ring_pow s b p) | a IN (X:B->bool) /\
          b IN (Y:B->bool)}`;
      `module_tensor k (algebra_module (k,s) (h:A->B),algebra_module (k,s)
          (h:A->B)) (ring_pow s a p) (ring_pow s b p)`]
          IN_MODULE_SPAN_SUPERSET)) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MODULE_TENSOR_IN_CARRIER_ALGEBRA_MODULE THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN
      ASM_REWRITE_TAC[]]]);;

let TENSOR_RING_FROBENIUS_SPAN_POW = prove
 (`!k (s:B ring) (h:A->B) p n z.
     ring_homomorphism(k,s) h /\ prime p /\ ring_of_num k p = ring_0 k /\ z IN
         ring_carrier(tensor_ring (k,s,s) (h:A->B,h))
     ==> ring_pow (tensor_ring (k,s,s) (h:A->B,h)) z (p EXP n) IN module_span k
         (tensor_module k (algebra_module (k,s) (h:A->B),algebra_module (k,s)
         (h:A->B))) {module_tensor k (algebra_module (k,s)
         (h:A->B),algebra_module (k,s) (h:A->B)) (ring_pow s a (p EXP n))
         (ring_pow s b (p EXP n)) | a,b | a IN ring_carrier s /\ b IN
         ring_carrier s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP] THEN ASM_SIMP_TAC[RING_POW_1] THEN
    SUBGOAL_THEN `z IN group_carrier(FST(tensor_module k (algebra_module (k,s)
        (h:A->B),algebra_module (k,s) (h:A->B))))` MP_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(tensor_ring (k,s,s) (h:A->B,h))` THEN
         ASM_SIMP_TAC[TENSOR_RING]; ALL_TAC] THEN
    REWRITE_TAC[GSYM(REWRITE_RULE[PAIR] (ISPECL [`k:A ring`;
        `FST(algebra_module (k,s) (h:A->B))`; `SND(algebra_module (k,s)
        (h:A->B))`; `FST(algebra_module (k,s) (h:A->B))`; `SND(algebra_module
        (k,s) (h:A->B))`]
      MODULE_SPAN_MODULE_TENSOR))] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC(SET_RULE
                 `s SUBSET t ==> (x:(B#B->A)->bool) IN s ==> x IN t`) THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`x:B`; `y:B`] THEN ASM_SIMP_TAC[RING_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow (tensor_ring (k,s,s) (h:A->B,h)) z (p EXP SUC n) =
      ring_pow (tensor_ring (k,s,s) (h:A->B,h)) (ring_pow (tensor_ring (k,s,s)
      (h:A->B,h)) z (p EXP n)) p` SUBST1_TAC
  THENL
   [ASM_SIMP_TAC[RING_POW_POW; EXP] THEN AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `h:A->B`; `p:num`; `{ring_pow s x (p
      EXP n) | x | x IN ring_carrier (s:B ring)}`; `{ring_pow s x (p EXP n) | x
      | x IN ring_carrier (s:B ring)}`; `ring_pow (tensor_ring (k,s,s)
      (h:A->B,h)) z (p EXP n)`]
    TENSOR_RING_FROBENIUS_SPAN_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[RING_POW] THEN
    FIRST_X_ASSUM(MP_TAC) THEN MATCH_MP_TAC(SET_RULE `s = t ==> x IN s ==>
        (x:(B#B->A)->bool) IN t`) THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC
        `w:(B#B->A)->bool` THEN EQ_TAC THEN
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`ring_pow s (a:B) (p EXP n)`; `ring_pow s (b:B) (p
         EXP n)`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[]; EXISTS_TAC
          `b:B` THEN ASM_REWRITE_TAC[]];
      MAP_EVERY EXISTS_TAC [`x:B`; `x':B`] THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC(SET_RULE `s = t ==> x IN s ==> (x:(B#B->A)->bool) IN t`) THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `!x:B. x IN ring_carrier s ==> ring_pow s (ring_pow s x (p EXP
        n)) p = ring_pow s x (p EXP SUC n)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_POW; EXP] THEN
         AP_TERM_TAC THEN REWRITE_TAC[MULT_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:(B#B->A)->bool` THEN
        EQ_TAC THEN STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`x:B`; `x':B`] THEN ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC
        [`ring_pow s (a:B) (p EXP n)`; `ring_pow s (b:B) (p EXP n)`] THEN
      ASM_SIMP_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]]]);;

let TENSOR_RING_ALGEBRA_MODULE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> FST(algebra_module (r,tensor_ring (r,s,t) (h,k))
                               (tensor_ring_inl (r,s,t) (h,k) o h)) =
            FST(tensor_module r
                 (algebra_module (r,s) h,algebra_module (r,t) k)) /\
            (!a z. a IN ring_carrier r /\
                   z IN group_carrier(FST(tensor_module r
                         (algebra_module (r,s) h,algebra_module (r,t) k)))
                   ==> SND(algebra_module (r,tensor_ring (r,s,t) (h,k))
                                (tensor_ring_inl (r,s,t) (h,k) o h)) a z =
                       SND(tensor_module r
                            (algebra_module (r,s) h,algebra_module (r,t) k))
                         a z)`,
  SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP_TENSOR_RING; o_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_SMUL THEN
  ASM_SIMP_TAC[TENSOR_RING]);;

let MODULE_HOMOMORPHISM_TENSOR_RING_ALGEBRA_MODULE = prove
 (`!r s t (h:A->B) (k:A->C) (P:D group#(A->D->D)) f.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> (module_homomorphism r
              (algebra_module (r,tensor_ring (r,s,t) (h,k))
                              (tensor_ring_inl (r,s,t) (h,k) o h),P) f <=>
             module_homomorphism r
              (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
               P) f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_SOURCE_EQ THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_SIMP_TAC[]);;

let TENSOR_RING_LINEAR_EQ = prove
 (`!r s t (h:A->B) (k:A->C) (P:D group#(A->D->D)) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        module r P /\
        module_homomorphism r
         (algebra_module (r,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k) o h),P) f /\
        module_homomorphism r
         (algebra_module (r,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k) o h),P) g /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier t
               ==> f(module_tensor r
                      (algebra_module (r,s) h,algebra_module (r,t) k) x y) =
                   g(module_tensor r
                      (algebra_module (r,s) h,algebra_module (r,t) k) x y))
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k)) ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u:((B#C->A)->bool)->D.
        module_homomorphism (r:A ring)
         (algebra_module (r,tensor_ring (r,s:B ring,t:C ring) (h,k))
                         (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h),
          P:D group#(A->D->D)) u <=>
        module_homomorphism r
         (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),P)
         u`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SOURCE_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TENSOR_RING] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`; `P:D group#(A->D->D)`;
    `f:((B#C->A)->bool)->D`; `g:((B#C->A)->bool)->D`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]);;

let TENSOR_RING_DUAL_PULLBACK_EQ = prove
 (`!k s (h:A->B) (w:D ring) hw L P Q.
     ring_homomorphism(k,s) h /\ ring_homomorphism(k,w) hw /\
     module_homomorphism k
      (algebra_module (k,tensor_ring (k,s,s) (h,h))
       (tensor_ring_inl (k,s,s) (h,h) o h),
       algebra_module (k,w) hw) L /\
     P IN group_carrier(FST(dual_module k (algebra_module (k,w) hw))) /\
     Q IN group_carrier(FST(dual_module k
            (algebra_module (k,tensor_ring (k,s,s) (h,h))
             (tensor_ring_inl (k,s,s) (h,h) o h)))) /\
     (!a b. a IN ring_carrier s /\ b IN ring_carrier s
            ==> P(L(module_tensor k
                    (algebra_module (k,s) h,algebra_module (k,s) h) a b)) =
                Q(module_tensor k
                  (algebra_module (k,s) h,algebra_module (k,s) h) a b))
     ==> !z. z IN ring_carrier(tensor_ring (k,s,s) (h,h)) ==> P(L z) = Q z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,tensor_ring (k,s,s) (h,h))
                  (tensor_ring_inl (k,s:B ring,s) (h,h) o (h:A->B))`
                    ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                 `ring_module(k:A ring)`; `(P:D->A) o (L:((B#B->A)->bool)->D)`;
                     `Q:((B#B->A)->bool)->A`]
    TENSOR_RING_LINEAR_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `algebra_module (k,w) (hw:A->D)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE];
    MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]]);;

let MODULE_ISOMORPHISM_ALGEBRA_MODULE_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> module_isomorphism r
             (algebra_module (r,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k) o h),
              tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k))
             (\z. z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              ALGEBRA_MODULE; o_THM] THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP_TENSOR_RING; GROUP_ISOMORPHISM_ID;
               GROUP_HOMOMORPHISM_ID] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TENSOR_RING_SMUL THEN
  ASM_SIMP_TAC[TENSOR_RING]);;

let ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> algebra_homomorphism (r,s,tensor_ring (r,s,t) (h,k))
             (h,tensor_ring_inl (r,s,t) (h,k) o h)
             (tensor_ring_inl (r,s,t) (h,k))`,
  SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_TENSOR_RING_INL; o_THM]);;

let ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> algebra_homomorphism (r,t,tensor_ring (r,s,t) (h,k))
             (k,tensor_ring_inl (r,s,t) (h,k) o h)
             (tensor_ring_inr (r,s,t) (h,k))`,
  SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_TENSOR_RING_INR; o_THM;
           TENSOR_RING_INL_INR]);;

let ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL_ALT = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> algebra_homomorphism (r,s,tensor_ring (r,s,t) (h,k))
             (h,tensor_ring_inr (r,s,t) (h,k) o k)
             (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[algebra_homomorphism; o_THM] THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL; TENSOR_RING_INL_INR]);;

let TENSOR_RING_SUBRING_GENERATED = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> subring_generated (tensor_ring (r,s,t) (h,k))
             (IMAGE (tensor_ring_inl (r,s,t) (h,k)) (ring_carrier s) UNION
              IMAGE (tensor_ring_inr (r,s,t) (h,k)) (ring_carrier t)) =
            tensor_ring (r,s,t) (h,k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  ABBREV_TAC
   `S = ring_carrier(subring_generated (tensor_ring (r,s,t) (h,k))
         (IMAGE (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
                (ring_carrier s) UNION
          IMAGE (tensor_ring_inr (r,s,t) (h,k)) (ring_carrier t)))` THEN
  SUBGOAL_THEN `(S:((B#C->A)->bool)->bool) subring_of tensor_ring (r,s,t) (h,k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s
         ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) x
             IN S) /\
    (!y. y IN ring_carrier t
         ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) y
             IN S)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[tensor_ring_inl; tensor_ring_inr; TENSOR_RING_MODULE_TENSOR;
                 RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier s /\ y IN ring_carrier t
          ==> module_tensor r (algebra_module (r:A ring,s:B ring) (h:A->B),
                               algebra_module (r:A ring,t:C ring) (k:A->C))
                              x y IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                   `x:B`; `y:C`] TENSOR_RING_MUL_INL_INR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c z. c IN ring_carrier r /\ z IN S
          ==> SND(tensor_module r
                   (algebra_module (r:A ring,s:B ring) (h:A->B),
                    algebra_module (r:A ring,t:C ring) (k:A->C))) c z IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(z:(B#C->A)->bool) IN ring_carrier(tensor_ring (r,s,t) (h,k))`
    ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                   `c:A`; `z:(B#C->A)->bool`] TENSOR_RING_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TENSOR_RING] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(algebra_module (r:A ring,s:B ring) (h:A->B))`;
    `SND(algebra_module (r:A ring,s:B ring) (h:A->B))`;
    `FST(algebra_module (r:A ring,t:C ring) (k:A->C))`;
    `SND(algebra_module (r:A ring,t:C ring) (k:A->C))`]
   MODULE_SPAN_MODULE_TENSOR) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(tensor_module r (algebra_module (r:A ring,s:B ring) (h:A->B),
                          algebra_module (r:A ring,t:C ring) (k:A->C)))`;
    `SND(tensor_module r (algebra_module (r:A ring,s:B ring) (h:A->B),
                          algebra_module (r:A ring,t:C ring) (k:A->C)))`;
    `{module_tensor r (algebra_module (r:A ring,s:B ring) (h:A->B),
                       algebra_module (r:A ring,t:C ring) (k:A->C)) x y |
      x,y | x IN group_carrier(FST(algebra_module (r,s) h)) /\
            y IN group_carrier(FST(algebra_module (r,t) k))}`;
    `S:((B#C->A)->bool)->bool`]
   MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[submodule; PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_ADDITIVE_GROUP_TENSOR_RING;
                 SUBRING_IMP_SUBGROUP_ADDITIVE];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; ALGEBRA_MODULE;
                RING_ADDITIVE_GROUP] THEN
    ASM_MESON_TAC[]]);;

let TENSOR_RING_FIELD_FRACTION = prove
 (`!(r:A ring) (s:B ring) (k:C ring) h rho t.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,k) rho /\ field k /\
        (!y. y IN ring_carrier k
             ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                       ~(rho b = ring_0 k) /\ ring_mul k (rho b) y = rho a) /\
        t IN ring_carrier(tensor_ring (r,s,k) (h,rho))
        ==> ?z b. z IN ring_carrier s /\ b IN ring_carrier r /\
                  ~(rho b = ring_0 k) /\
                  ring_mul (tensor_ring (r,s,k) (h,rho))
                   (tensor_ring_inl (r,s,k) (h,rho) (h b)) t =
                  tensor_ring_inl (r,s,k) (h,rho) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (r,s,k) (h,rho))
                     (tensor_ring_inl (r,s,k) (h:A->B,rho:A->C)) /\
    ring_homomorphism(k,tensor_ring (r,s,k) (h,rho))
                     (tensor_ring_inr (r,s,k) (h:A->B,rho:A->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!b. b IN ring_carrier r ==> (h:A->B) b IN ring_carrier s) /\
    (!b. b IN ring_carrier r ==> (rho:A->C) b IN ring_carrier k) /\
    (!x. x IN ring_carrier s
         ==> tensor_ring_inl (r,s,k) (h,rho) x IN
             ring_carrier(tensor_ring (r,s,k) (h,rho))) /\
    (!y. y IN ring_carrier k
         ==> tensor_ring_inr (r,s,k) (h,rho) y IN
             ring_carrier(tensor_ring (r,s,k) (h,rho))) /\
    h(ring_1 r) = ring_1 s /\ rho(ring_1 r) = ring_1 k /\
    tensor_ring_inl (r,s,k) (h,rho) (ring_1 s) =
    ring_1(tensor_ring (r,s,k) (h,rho)) /\
    tensor_ring_inl (r,s,k) (h,rho) (ring_0 s) =
    ring_0(tensor_ring (r,s,k) (h,rho)) /\
    (!b c. b IN ring_carrier r /\ c IN ring_carrier r
           ==> h(ring_mul r b c) = ring_mul s (h b) (h c)) /\
    (!b c. b IN ring_carrier r /\ c IN ring_carrier r
           ==> rho(ring_mul r b c) = ring_mul k (rho b) (rho c)) /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s
           ==> tensor_ring_inl (r,s,k) (h,rho) (ring_add s x y) =
               ring_add (tensor_ring (r,s,k) (h,rho))
                (tensor_ring_inl (r,s,k) (h,rho) x)
                (tensor_ring_inl (r,s,k) (h,rho) y)) /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s
           ==> tensor_ring_inl (r,s,k) (h,rho) (ring_mul s x y) =
               ring_mul (tensor_ring (r,s,k) (h,rho))
                (tensor_ring_inl (r,s,k) (h,rho) x)
                (tensor_ring_inl (r,s,k) (h,rho) y)) /\
    (!x. x IN ring_carrier s
         ==> tensor_ring_inl (r,s,k) (h,rho) (ring_neg s x) =
             ring_neg (tensor_ring (r,s,k) (h,rho))
              (tensor_ring_inl (r,s,k) (h,rho) x)) /\
    (!x y. x IN ring_carrier k /\ y IN ring_carrier k
           ==> tensor_ring_inr (r,s,k) (h,rho) (ring_mul k x y) =
               ring_mul (tensor_ring (r,s,k) (h,rho))
                (tensor_ring_inr (r,s,k) (h,rho) x)
                (tensor_ring_inr (r,s,k) (h,rho) y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_1;
                  RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_ADD;
                  RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier
          (subring_generated (tensor_ring (r,s,k) (h:A->B,rho:A->C))
            (IMAGE (tensor_ring_inl (r,s,k) (h,rho)) (ring_carrier s) UNION
             IMAGE (tensor_ring_inr (r,s,k) (h,rho)) (ring_carrier k)))
        ==> t IN ring_carrier(tensor_ring (r,s,k) (h,rho)) /\
            ?z b. z IN ring_carrier s /\ b IN ring_carrier r /\
                  ~(rho b = ring_0 k) /\
                  ring_mul (tensor_ring (r,s,k) (h,rho))
                   (tensor_ring_inl (r,s,k) (h,rho) (h b)) t =
                  tensor_ring_inl (r,s,k) (h,rho) z`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[TENSOR_RING_SUBRING_GENERATED] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `x:(B#C->A)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
     (X_CHOOSE_THEN `y:C` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THENL
     [MAP_EVERY EXISTS_TAC [`y:B`; `ring_1 r:A`] THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL_LID];
      FIRST_X_ASSUM(MP_TAC o SPEC `y:C` o check (fun th ->
        is_forall(concl th) && is_exists(rand(snd(dest_forall(concl th))))))
            THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))
          THEN
      MAP_EVERY EXISTS_TAC [`(h:A->B) a`; `b:A`] THEN
      ASM_SIMP_TAC[TENSOR_RING_INL_INR] THEN
      UNDISCH_TAC `ring_mul k ((rho:A->C) b) y = rho a` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[RING_0];
    MAP_EVERY EXISTS_TAC [`ring_0 s:B`; `ring_1 r:A`] THEN
    ASM_SIMP_TAC[RING_0; RING_1; FIELD_NONTRIVIAL; RING_MUL_RZERO];
    REWRITE_TAC[RING_1];
    MAP_EVERY EXISTS_TAC [`ring_1 s:B`; `ring_1 r:A`] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL_LID];
    X_GEN_TAC `x:(B#C->A)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_NEG] THEN
    MAP_EVERY EXISTS_TAC [`ring_neg s (z:B)`; `b:A`] THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL_RNEG];
    MAP_EVERY X_GEN_TAC [`x:(B#C->A)->bool`; `y:(B#C->A)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z1:B` (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z2:B` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add s (ring_mul s ((h:A->B) b2) z1) (ring_mul s (h b1) z2)`;
      `ring_mul r (b1:A) b2`] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (R:Z ring) u1 x = z1 /\ ring_mul R u2 y = z2
      ==> ring_mul R (ring_mul R u1 u2) (ring_add R x y) =
          ring_add R (ring_mul R u2 z1) (ring_mul R u1 z2)`)) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:(B#C->A)->bool`; `y:(B#C->A)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z1:B` (X_CHOOSE_THEN `b1:A` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z2:B` (X_CHOOSE_THEN `b2:A` STRIP_ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MAP_EVERY EXISTS_TAC [`ring_mul s (z1:B) z2`; `ring_mul r (b1:A) b2`] THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (R:Z ring) u1 x = z1 /\ ring_mul R u2 y = z2
      ==> ring_mul R (ring_mul R u1 u2) (ring_mul R x y) =
          ring_mul R z1 z2`)) THEN
    ASM_SIMP_TAC[]]);;

let RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING = prove
 (`!r s t w (h:A->B) (k:A->C) (f:((B#C->A)->bool)->D) g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(tensor_ring (r,s,t) (h,k),w) f /\
        ring_homomorphism(tensor_ring (r,s,t) (h,k),w) g /\
        (!x. x IN ring_carrier s
             ==> f(tensor_ring_inl (r,s,t) (h,k) x) =
                 g(tensor_ring_inl (r,s,t) (h,k) x)) /\
        (!y. y IN ring_carrier t
             ==> f(tensor_ring_inr (r,s,t) (h,k) y) =
                 g(tensor_ring_inr (r,s,t) (h,k) y))
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k)) ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                TENSOR_RING_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED THEN
  EXISTS_TAC `w:D ring` THEN ASM_REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  ASM_MESON_TAC[]);;

let TENSOR_RING_UNIVERSAL = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g
        ==> ?q. algebra_homomorphism
                   (r,tensor_ring (r,s,t) (h,k),w)
                   (tensor_ring_inl (r,s,t) (h,k) o h,u) q /\
                  (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                         ==> q(module_tensor r
                                  (algebra_module (r,s) h,
                                   algebra_module (r,t) k) x y) =
                             ring_mul w (f x) (g y)) /\
                  (!x. x IN ring_carrier s
                       ==> q(tensor_ring_inl (r,s,t) (h,k) x) = f x) /\
                  (!y. y IN ring_carrier t
                       ==> q(tensor_ring_inr (r,s,t) (h,k) y) = g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->D)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->D) o (h:A->B)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (algebra_module (r:A ring,s:B ring) (h:A->B),
      algebra_module (r:A ring,w:D ring) (u:A->D)) (f:B->D) /\
    module_homomorphism r
     (algebra_module (r:A ring,t:C ring) (k:A->C),
      algebra_module (r:A ring,w:D ring) (u:A->D)) (g:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
                       check (is_conj o concl))) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (f:B->D) x IN ring_carrier w) /\
    (!y. y IN ring_carrier t ==> (g:C->D) y IN ring_carrier w) /\
    (!c. c IN ring_carrier r ==> (u:A->D) c IN ring_carrier w) /\
    (!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s) /\
    (!x x'. x IN ring_carrier s /\ x' IN ring_carrier s
            ==> f(ring_mul s x x') = ring_mul w (f x) (f x')) /\
    (!y y'. y IN ring_carrier t /\ y' IN ring_carrier t
            ==> g(ring_mul t y y') = ring_mul w (g y) (g y')) /\
    f(ring_1 s) = ring_1 w /\ g(ring_1 t) = ring_1 w`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`]
                MODULE_BILINEAR_ALGEBRA_MODULE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r
     (algebra_module (r:A ring,s:B ring) (h:A->B),
      algebra_module (r:A ring,t:C ring) (k:A->C),
      algebra_module (r:A ring,w:D ring) (u:A->D))
     (\x y. ring_mul w ((f:B->D) x) ((g:C->D) y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BILINEAR_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`algebra_module (r:A ring,w:D ring) u`;
                          `algebra_module (r:A ring,w:D ring) u`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = tensor_lift r (algebra_module (r:A ring,s:B ring) h,
                         algebra_module (r:A ring,t:C ring) k)
                        (algebra_module (r:A ring,w:D ring) u)
                        (\x y. ring_mul w ((f:B->D) x) ((g:C->D) y))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,w:D ring) u`;
    `\x y. ring_mul w ((f:B->D) x) ((g:C->D) y)`] TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) = `q:((B#C->A)->bool)->D`)) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  EXISTS_TAC `q:((B#C->A)->bool)->D` THEN
  ASM_SIMP_TAC[algebra_homomorphism; tensor_ring_inl; tensor_ring_inr; o_THM;
               RING_1; RING_MUL_LID; RING_MUL_RID] THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[TENSOR_RING; RING_1; RING_MUL_LID] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,w:D ring) u`;
    `\z z'. (q:((B#C->A)->bool)->D)
             (tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k) z z')`;
    `\z z'. ring_mul w ((q:((B#C->A)->bool)->D) z) (q z')`]
   MODULE_BILINEAR_TENSOR_MODULE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_BILINEAR THEN
      EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                   algebra_module (r:A ring,t:C ring) k)` THEN
      ASM_SIMP_TAC[MODULE_BILINEAR_TENSOR_RING_MUL; ETA_AX];
      MATCH_MP_TAC MODULE_BILINEAR_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`algebra_module (r:A ring,w:D ring) u`;
                            `algebra_module (r:A ring,w:D ring) u`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_MUL]];
    REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lift [f,g]: s (x) t -> w of algebra maps f: s -> w and g: t -> w, the *)
(* coproduct property of TENSOR_RING_UNIVERSAL with its witness named        *)
(* (Waterhouse 1.4: homomorphisms A (x) B -> R correspond to pairs of        *)
(* homomorphisms A, B -> R). It is the tensor_lift of x, y |-> f x * g y,    *)
(* EXTENSIONAL, unique on the carrier, depends only on f and g on the        *)
(* carriers, and is natural: p o [f,g] = [p o f,p o g]; [inl,inr] is the     *)
(* identity. On a sum of products inl(a y) inr(b y) the lift [p,q] acts      *)
(* termwise (TENSOR_RING_LIFT_SUM_INL_INR).                                  *)
(* ------------------------------------------------------------------------- *)

let tensor_ring_lift = new_definition
 `tensor_ring_lift (r:A ring,s:B ring,t:C ring,w:D ring)
                   (h:A->B,k:A->C,u:A->D) (f:B->D,g:C->D) =
        tensor_lift r (algebra_module (r,s) h,algebra_module (r,t) k)
                    (algebra_module (r,w) u) (\x y. ring_mul w (f x) (g y))`;;

let TENSOR_RING_LIFT = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g
        ==> algebra_homomorphism
               (r,tensor_ring (r,s,t) (h,k),w)
               (tensor_ring_inl (r,s,t) (h,k) o h,u)
               (tensor_ring_lift (r,s,t,w) (h,k,u) (f,g)) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                   ==> tensor_ring_lift (r,s,t,w) (h,k,u) (f,g)
                         (module_tensor r
                            (algebra_module (r,s) h,algebra_module
                             (r,t) k) x y) =
                       ring_mul w (f x) (g y)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_lift (r,s,t,w) (h,k,u) (f,g)
                       (tensor_ring_inl (r,s,t) (h,k) x) = f x) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring_lift (r,s,t,w) (h,k,u) (f,g)
                       (tensor_ring_inr (r,s,t) (h,k) y) = g y)`,
  REWRITE_TAC[tensor_ring_lift] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,w) (u:A->D)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(f:B->D) o (h:A->B)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (algebra_module (r:A ring,s:B ring) (h:A->B),
      algebra_module (r:A ring,w:D ring) (u:A->D)) (f:B->D) /\
    module_homomorphism r
     (algebra_module (r:A ring,t:C ring) (k:A->C),
      algebra_module (r:A ring,w:D ring) (u:A->D)) (g:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
                       check (is_conj o concl))) THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (f:B->D) x IN ring_carrier w) /\
    (!y. y IN ring_carrier t ==> (g:C->D) y IN ring_carrier w) /\
    (!c. c IN ring_carrier r ==> (u:A->D) c IN ring_carrier w) /\
    (!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s) /\
    (!x x'. x IN ring_carrier s /\ x' IN ring_carrier s
            ==> f(ring_mul s x x') = ring_mul w (f x) (f x')) /\
    (!y y'. y IN ring_carrier t /\ y' IN ring_carrier t
            ==> g(ring_mul t y y') = ring_mul w (g y) (g y')) /\
    f(ring_1 s) = ring_1 w /\ g(ring_1 t) = ring_1 w`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `u:A->D`]
                MODULE_BILINEAR_ALGEBRA_MODULE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r
     (algebra_module (r:A ring,s:B ring) (h:A->B),
      algebra_module (r:A ring,t:C ring) (k:A->C),
      algebra_module (r:A ring,w:D ring) (u:A->D))
     (\x y. ring_mul w ((f:B->D) x) ((g:C->D) y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BILINEAR_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`algebra_module (r:A ring,w:D ring) u`;
                          `algebra_module (r:A ring,w:D ring) u`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `q = tensor_lift r (algebra_module (r:A ring,s:B ring) h,
                         algebra_module (r:A ring,t:C ring) k)
                        (algebra_module (r:A ring,w:D ring) u)
                        (\x y. ring_mul w ((f:B->D) x) ((g:C->D) y))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,w:D ring) u`;
    `\x y. ring_mul w ((f:B->D) x) ((g:C->D) y)`] TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) = `q:((B#C->A)->bool)->D`)) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[algebra_homomorphism; tensor_ring_inl; tensor_ring_inr; o_THM;
               RING_1; RING_MUL_LID; RING_MUL_RID] THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[TENSOR_RING; RING_1; RING_MUL_LID] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,s:B ring) h`;
    `algebra_module (r:A ring,t:C ring) k`;
    `algebra_module (r:A ring,w:D ring) u`;
    `\z z'. (q:((B#C->A)->bool)->D)
             (tensor_ring_mul (r:A ring,s:B ring,t:C ring) (h,k) z z')`;
    `\z z'. ring_mul w ((q:((B#C->A)->bool)->D) z) (q z')`]
   MODULE_BILINEAR_TENSOR_MODULE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_BILINEAR THEN
      EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                                   algebra_module (r:A ring,t:C ring) k)` THEN
      ASM_SIMP_TAC[MODULE_BILINEAR_TENSOR_RING_MUL; ETA_AX];
      MATCH_MP_TAC MODULE_BILINEAR_COMPOSE THEN
      MAP_EVERY EXISTS_TAC [`algebra_module (r:A ring,w:D ring) u`;
                            `algebra_module (r:A ring,w:D ring) u`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_MUL] THEN
      ASM_SIMP_TAC[RING_MUL_AC; RING_MUL]];
    REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC]);;

let TENSOR_RING_LIFT_EXTENSIONAL = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> tensor_ring_lift (r,s,t,w) (h,k,u) (f,g) IN
            EXTENSIONAL (ring_carrier(tensor_ring (r,s,t) (h,k)))`,
  SIMP_TAC[tensor_ring_lift; TENSOR_RING; TENSOR_LIFT_EXTENSIONAL]);;

let TENSOR_RING_LIFT_EQ = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g f' g'.
        (!x. x IN ring_carrier s ==> f' x = f x) /\
        (!y. y IN ring_carrier t ==> g' y = g y)
        ==> tensor_ring_lift (r,s,t,w) (h,k,u) (f',g') =
            tensor_ring_lift (r,s,t,w) (h,k,u) (f,g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tensor_ring_lift; algebra_module; tensor_lift] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP]);;

let TENSOR_RING_LIFT_UNIQUE = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D) f g q.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g /\
        ring_homomorphism(tensor_ring (r,s,t) (h,k),w) q /\
        (!x. x IN ring_carrier s
             ==> q(tensor_ring_inl (r,s,t) (h,k) x) = f x) /\
        (!y. y IN ring_carrier t
             ==> q(tensor_ring_inr (r,s,t) (h,k) y) = g y)
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
                ==> q z = tensor_ring_lift (r,s,t,w) (h,k,u) (f,g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:D ring`; `h:A->B`;
                 `k:A->C`; `u:A->D`; `f:B->D`; `g:C->D`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
  EXISTS_TAC `w:D ring` THEN ASM_SIMP_TAC[ETA_AX]);;

let TENSOR_RING_LIFT_COMPOSE = prove
 (`!r s t w w' (h:A->B) (k:A->C) (u:A->D) (u':A->E) f g p.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,w) (h,u) f /\
        algebra_homomorphism (r,t,w) (k,u) g /\
        algebra_homomorphism (r,w,w') (u,u') p
        ==> !z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
                ==> p(tensor_ring_lift (r,s,t,w) (h,k,u) (f,g) z) =
                    tensor_ring_lift (r,s,t,w') (h,k,u') (p o f,p o g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,w') (h:A->B,u':A->E) ((p:D->E) o (f:B->D)) /\
    algebra_homomorphism (r,t,w') (k:A->C,u':A->E) (p o (g:C->D))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:D ring`; `h:A->B`;
                 `k:A->C`; `u:A->D`; `f:B->D`; `g:C->D`] TENSOR_RING_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w':E ring`; `h:A->B`;
                 `k:A->C`; `u':A->E`; `(p:D->E) o (f:B->D)`;
                 `(p:D->E) o (g:C->D)`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[algebra_homomorphism] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w':E ring`; `h:A->B`;
                 `k:A->C`;
                 `(p:D->E) o tensor_ring_lift (r:A ring,s,t,w) (h,k,u:A->D)
                                 (f:B->D,g:C->D)`;
                 `tensor_ring_lift (r:A ring,s,t,w') (h,k,u':A->E)
                    ((p:D->E) o (f:B->D),p o (g:C->D))`]
         RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
  ASM_SIMP_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `w:D ring` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN ASM_REWRITE_TAC[]);;

let TENSOR_RING_LIFT_INJECTIONS = prove
 (`!r s t (h:A->B) (k:A->C) z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_lift (r,s,t,tensor_ring (r,s,t) (h,k))
              (h,k,tensor_ring_inl (r,s,t) (h,k) o h)
              (tensor_ring_inl (r,s,t) (h,k),tensor_ring_inr (r,s,t)
               (h,k)) z = z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
         ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
         ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
                 `tensor_ring (r,s,t) (h:A->B,k:A->C)`; `h:A->B`; `k:A->C`;
                 `tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h`;
                 `tensor_ring_inl (r,s,t) (h:A->B,k:A->C)`;
                 `tensor_ring_inr (r,s,t) (h:A->B,k:A->C)`]
                   TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[algebra_homomorphism] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
                 `tensor_ring (r,s,t) (h:A->B,k:A->C)`; `h:A->B`; `k:A->C`;
                 `tensor_ring_lift (r,s,t,tensor_ring (r,s,t) (h,k))
                   (h,k,tensor_ring_inl (r,s,t) (h,k) o h)
                   (tensor_ring_inl (r,s,t) (h:A->B,k:A->C),
                    tensor_ring_inr (r,s,t) (h,k))`;
                 `\z:(B#C->A)->bool. z`]
         RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID]);;

let TENSOR_RING_LIFT_SUM_INL_INR = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->W) p q (a:K->B) (b:K->C) g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,w) (h,u) p /\
        algebra_homomorphism (r,t,w) (k,u) q /\ FINITE g /\
        (!y. y IN g ==> a y IN ring_carrier s /\ b y IN ring_carrier t)
        ==> tensor_ring_lift (r,s,t,w) (h,k,u) (p,q)
              (ring_sum (tensor_ring (r,s,t) (h,k)) g
                 (\y. ring_mul (tensor_ring (r,s,t) (h,k))
                        (tensor_ring_inl (r,s,t) (h,k) (a y))
                        (tensor_ring_inr (r,s,t) (h,k) (b y)))) =
            ring_sum w g (\y. ring_mul w (p(a y)) (q(b y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:W ring`; `h:A->B`;
                 `k:A->C`; `u:A->W`; `p:B->W`; `q:C->W`] TENSOR_RING_LIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`tensor_ring (r,s,t) (h:A->B,k:A->C)`; `w:W ring`;
                 `tensor_ring_lift (r,s,t,w) (h:A->B,k:A->C,u:A->W) (p,q)`;
                 `g:K->bool`;
                 `\y:K. tensor_ring_inl (r,s,t) (h:A->B,k:A->C) (a y)`;
                 `\y:K. tensor_ring_inr (r,s,t) (h:A->B,k:A->C) (b y)`]
    RING_HOMOMORPHISM_SUM_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tensor products of algebra maps: for f: s -> s' and g: t -> t', f (x) g = *)
(* [inl o f,inr o g]: s (x) t -> s' (x) t', with x (x) y |-> f x (x) g y. It *)
(* is linear (TENSOR_RING_MAP_MODULE_HOMOMORPHISM) and functorial: id (x) id *)
(* = id and (f' (x) g') o (f (x) g) = (f' o f) (x) (g' o g) on the carrier.  *)
(* For an algebra map d: s -> s (x) s, the map m (x) m, with m = [1,1] the   *)
(* multiplication of s, sends the product of (inl (x) inl)(d x) and (inr (x) *)
(* inr)(d y) to d(xy) (TENSOR_RING_MAP_MULTIPLICATION_COMUL), and m o (f (x) *)
(* g) = [f,g] for algebra maps f and g into s                                *)
(* (TENSOR_RING_LIFT_MULTIPLICATION_MAP). A lift composed with a tensor      *)
(* product of maps is the lift of the composites, [p,q] o (f (x) g) = [p o   *)
(* f,q o g] (TENSOR_RING_LIFT_MAP), and f (x) g depends only on f and g on   *)
(* the carriers (TENSOR_RING_MAP_EQ). Over a field, f (x) g is one-to-one    *)
(* when f and g are (TENSOR_RING_MAP_INJECTIVE_FIELD); and for a subring K   *)
(* of s containing the image of k, the image of K (x) K in s (x) s lies in   *)
(* the span of the a (x) b with a and b in K (TENSOR_RING_MAP_SUBRING_SPAN). *)
(* ------------------------------------------------------------------------- *)

let tensor_ring_map = new_definition
 `tensor_ring_map (r:A ring,s:B ring,t:C ring,s':D ring,t':E ring)
                  (h:A->B,k:A->C,h':A->D,k':A->E) (f:B->D,g:C->E) =
        tensor_ring_lift (r,s,t,tensor_ring (r,s',t') (h',k'))
         (h,k,tensor_ring_inl (r,s',t') (h',k') o h')
         (tensor_ring_inl (r,s',t') (h',k') o f,
          tensor_ring_inr (r,s',t') (h',k') o g)`;;

let TENSOR_RING_MAP = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g
        ==> algebra_homomorphism
             (r,tensor_ring (r,s,t) (h,k),tensor_ring (r,s',t') (h',k'))
             (tensor_ring_inl (r,s,t) (h,k) o h,
              tensor_ring_inl (r,s',t') (h',k') o h')
             (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)) /\
            (!x y. x IN ring_carrier s /\ y IN ring_carrier t
                   ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)
                        (module_tensor r
                          (algebra_module (r,s) h,algebra_module (r,t) k)
                          x y) =
                       module_tensor r
                        (algebra_module (r,s') h',algebra_module (r,t') k')
                        (f x) (g y)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)
                      (tensor_ring_inl (r,s,t) (h,k) x) =
                     tensor_ring_inl (r,s',t') (h',k') (f x)) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)
                      (tensor_ring_inr (r,s,t) (h,k) y) =
                     tensor_ring_inr (r,s',t') (h',k') (g y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s') (h':A->D) /\ ring_homomorphism(r,t') (k':A->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ALGEBRA_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
                 `tensor_ring (r,s',t') (h':A->D,k':A->E)`; `h:A->B`;
                 `k:A->C`; `tensor_ring_inl (r,s',t') (h':A->D,k':A->E) o h'`;
                 `tensor_ring_inl (r,s',t') (h':A->D,k':A->E) o (f:B->D)`;
                 `tensor_ring_inr (r,s',t') (h':A->D,k':A->E) o (g:C->E)`]
         TENSOR_RING_LIFT) THEN
  REWRITE_TAC[GSYM tensor_ring_map; o_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE;
                  ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                  ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TENSOR_RING_MUL_INL_INR THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism; ring_homomorphism;
                              SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

let TENSOR_RING_MAP_MODULE_HOMOMORPHISM = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,s') h' /\ ring_homomorphism(r,t') k' /\
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r,s) h,algebra_module (r,t) k),
              tensor_module r
               (algebra_module (r,s') h',algebra_module (r,t') k'))
             (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s':D ring`; `t':E ring`;
                 `h:A->B`; `k:A->C`; `h':A->D`; `k':A->E`; `f:B->D`; `g:C->E`]
    TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r,s,t) (h:A->B,k:A->C)`;
                 `tensor_ring (r,s',t') (h':A->D,k':A->E)`;
                 `tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h`;
                 `tensor_ring_inl (r,s',t') (h':A->D,k':A->E) o h'`;
                 `tensor_ring_map (r,s,t,s',t') (h:A->B,k:A->C,h':A->D,k':A->E)
                    (f,g)`]
    ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    TENSOR_RING_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `s':D ring`; `t':E ring`; `h':A->D`; `k':A->E`]
    TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `z:((B#C)->A)->bool`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [GSYM(MATCH_MP th (CONJ (ASSUME `(a:A) IN ring_carrier r`)
      (ASSUME `(z:((B#C)->A)->bool) IN group_carrier(FST(tensor_module r
         (algebra_module (r,s) (h:A->B),algebra_module (r,t) (k:A->C))))`)))])
    o check (fun th -> is_forall(concl th) &&
       can (find_term ((=) `s:B ring`)) (concl th) &&
       not (can (find_term ((=) `s':D ring`)) (concl th)) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) = "SND"))
         (concl th))) THEN
  SUBGOAL_THEN
   `tensor_ring_map (r,s,t,s',t') (h:A->B,k:A->C,h':A->D,k':A->E) (f,g) z IN
    group_carrier(FST(tensor_module r
      (algebra_module (r,s') h',algebra_module (r,t') k')))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                      "group_homomorphism")) (concl th))) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> REWRITE_TAC
    [GSYM(MATCH_MP th (CONJ (ASSUME `(a:A) IN ring_carrier r`)
      (ASSUME `tensor_ring_map (r,s,t,s',t') (h:A->B,k:A->C,h':A->D,k':A->E)
                 (f,g) z IN group_carrier(FST(tensor_module r
                   (algebra_module (r,s') h',algebra_module (r,t') k')))`)))])
    o check (fun th -> is_forall(concl th) &&
       can (find_term ((=) `s':D ring`)) (concl th) &&
       not (can (find_term
                 (fun t -> is_const t && fst(dest_const t) = "tensor_ring_map"))
            (concl th)) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) = "SND"))
         (concl th))) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TENSOR_RING_MAP_INJECTIVE_FIELD = prove
 (`!k s t s' t' (h:A->B) (j:A->C) (h':A->D) (j':A->E) f g z z'.
     field k /\
     ring_homomorphism(k,s) h /\ ring_homomorphism(k,t) j /\
     ring_homomorphism(k,s') h' /\ ring_homomorphism(k,t') j' /\
     algebra_homomorphism (k,s,s') (h,h') f /\ algebra_homomorphism
       (k,t,t') (j,j') g /\
     (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ f x = f
      y ==> x = y) /\
     (!x y. x IN ring_carrier t /\ y IN ring_carrier t /\ g x = g
      y ==> x = y) /\
     z IN ring_carrier(tensor_ring (k,s,t) (h:A->B,j:A->C)) /\ z' IN
         ring_carrier(tensor_ring (k,s,t) (h:A->B,j:A->C)) /\
     tensor_ring_map (k,s,t,s',t') (h:A->B,j:A->C,h':A->D,j':A->E) (f,g) z =
         tensor_ring_map (k,s,t,s',t') (h:A->B,j:A->C,h':A->D,j':A->E) (f,g) z'
     ==> z = z'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module k (algebra_module (k,s) (h:A->B)) /\ module k
      (algebra_module (k,t) (j:A->C)) /\ module k (algebra_module (k,s')
      (h':A->D)) /\ module k (algebra_module (k,t') (j':A->E))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN `module_homomorphism k (algebra_module (k,s)
      (h:A->B),algebra_module (k,s') (h':A->D)) (f:B->D) /\ module_homomorphism
      k (algebra_module (k,t) (j:A->C),algebra_module (k,t') (j':A->E))
      (g:C->E)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,t) (j:A->C)`; `algebra_module
      (k,s) (h:A->B)`; `algebra_module (k,s') (h':A->D)`; `f:B->D`]
      FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,s') (h':A->D)`; `algebra_module
      (k,t) (j:A->C)`; `algebra_module (k,t') (j':A->E)`; `g:C->E`]
      FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT) THEN
  ASM_SIMP_TAC[FLAT_MODULE_FIELD; MODULE_MONOMORPHISM_GEN; ALGEBRA_MODULE;
               RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,s) (h:A->B)`; `algebra_module
      (k,t) (j:A->C)`; `algebra_module (k,s') (h':A->D)`; `algebra_module (k,t)
      (j:A->C)`; `algebra_module (k,s') (h':A->D)`; `algebra_module (k,t')
      (j':A->E)`;
                 `f:B->D`; `\y:C. y`; `\x:D. x`; `g:C->E`]
                   TENSOR_MODULE_MAP_COMPOSE) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  SUBGOAL_THEN `(\x:D. x) o (f:B->D) = f /\ (g:C->E) o (\y:C. y) = g` (fun th
      -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `s':D ring`; `t':E ring`;
                 `h:A->B`; `j:A->C`;
                 `h':A->D`; `j':A->E`; `f:B->D`; `g:C->E`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `j:A->C`]
      TENSOR_RING_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `s':D ring`; `t':E ring`; `h':A->D`; `j':A->E`]
      TENSOR_RING_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN ring_carrier(tensor_ring (k,s,t) (h:A->B,j:A->C)) ==>
      tensor_ring_map (k,s,t,s',t') (h:A->B,j:A->C,h':A->D,j':A->E) (f,g) w =
      tensor_module_map k (algebra_module (k,s) (h:A->B),algebra_module (k,t)
      (j:A->C)) (algebra_module (k,s') (h':A->D),algebra_module (k,t')
      (j':A->E)) (f:B->D) (g:C->E) w` ASSUME_TAC THENL
   [MATCH_MP_TAC TENSOR_RING_LINEAR_EQ THEN EXISTS_TAC `tensor_module k
       (algebra_module (k,s') (h':A->D),algebra_module (k,t') (j':A->E))` THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; ETA_AX] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,tensor_ring (k,s,t)
         (h:A->B,j:A->C)) (tensor_ring_inl (k,s,t) (h:A->B,j:A->C) o h)`;
                     `tensor_module k (algebra_module (k,s')
                         (h':A->D),algebra_module (k,t') (j':A->E))`;
                     `algebra_module (k,tensor_ring (k,s',t')
                         (h':A->D,j':A->E)) (tensor_ring_inl (k,s',t')
                         (h':A->D,j':A->E) o h')`;
                     `tensor_ring_map (k,s,t,s',t')
                         (h:A->B,j:A->C,h':A->D,j':A->E) (f,g)`]
                         MODULE_HOMOMORPHISM_TARGET_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
      MP_TAC(ISPECL [`k:A ring`; `tensor_module k (algebra_module (k,s)
          (h:A->B),algebra_module (k,t) (j:A->C))`;
                     `algebra_module (k,tensor_ring (k,s,t) (h:A->B,j:A->C))
                         (tensor_ring_inl (k,s,t) (h:A->B,j:A->C) o h)`;
                     `tensor_module k (algebra_module (k,s')
                         (h':A->D),algebra_module (k,t') (j':A->E))`;
                         `tensor_module_map k (algebra_module (k,s)
                         (h:A->B),algebra_module (k,t) (j:A->C))
                         (algebra_module (k,s') (h':A->D),algebra_module (k,t')
                         (j':A->E)) (f:B->D) (g:C->E)`]
                         MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:A ring`; `FST(algebra_module (k,s)
          (h:A->B))`; `SND(algebra_module (k,s) (h:A->B))`; `FST(algebra_module
          (k,t) (j:A->C))`; `SND(algebra_module (k,t) (j:A->C))`;
                     `FST(algebra_module (k,s') (h':A->D))`;
                         `SND(algebra_module (k,s') (h':A->D))`;
                         `FST(algebra_module (k,t') (j':A->E))`;
                         `SND(algebra_module (k,t') (j':A->E))`; `f:B->D`;
                         `g:C->E`]
                     TENSOR_MODULE_MAP)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:A ring`; `FST(algebra_module (k,s)
          (h:A->B))`; `SND(algebra_module (k,s) (h:A->B))`; `FST(algebra_module
          (k,t) (j:A->C))`; `SND(algebra_module (k,t) (j:A->C))`;
                     `FST(algebra_module (k,s') (h':A->D))`;
                         `SND(algebra_module (k,s') (h':A->D))`;
                         `FST(algebra_module (k,t') (j':A->E))`;
                         `SND(algebra_module (k,t') (j':A->E))`; `f:B->D`;
                         `g:C->E`]
                     TENSOR_MODULE_MAP)) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term (fun t -> aconv t `tensor_module_map k (algebra_module (k,s)
        (h:A->B),algebra_module (k,t) (j:A->C)) (algebra_module (k,s')
        (h':A->D),algebra_module (k,t) (j:A->C)) (f:B->D) (\y:C. y)`)) (concl
        th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    can (find_term (fun t -> aconv t `tensor_module_map k (algebra_module
        (k,s') (h':A->D),algebra_module (k,t) (j:A->C)) (algebra_module (k,s')
        (h':A->D),algebra_module (k,t') (j':A->E)) (\x:D. x) (g:C->E)`)) (concl
        th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)] THEN
  SUBGOAL_THEN `!x. x IN group_carrier(FST(tensor_module k (algebra_module
      (k,s) (h:A->B),algebra_module (k,t) (j:A->C)))) ==> tensor_module_map k
      (algebra_module (k,s) (h:A->B),algebra_module (k,t) (j:A->C))
      (algebra_module (k,s') (h':A->D),algebra_module (k,t) (j:A->C)) (f:B->D)
      (\y:C. y) x IN group_carrier(FST(tensor_module k (algebra_module (k,s')
      (h':A->D),algebra_module (k,t) (j:A->C))))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(tensor_ring (k,s,t) (h:A->B,j:A->C)) =
      group_carrier(FST(tensor_module k (algebra_module (k,s)
      (h:A->B),algebra_module (k,t) (j:A->C))))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TENSOR_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:(B#C->A)->bool) IN group_carrier(FST(tensor_module k
      (algebra_module (k,s) (h:A->B),algebra_module (k,t) (j:A->C)))) /\
      (z':(B#C->A)->bool) IN group_carrier(FST(tensor_module k (algebra_module
      (k,s) (h:A->B),algebra_module (k,t) (j:A->C))))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
       `ring_carrier(tensor_ring (k,s,t) (h:A->B,j:A->C)) =
       group_carrier(FST(tensor_module k (algebra_module (k,s)
       (h:A->B),algebra_module (k,t) (j:A->C))))`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN group_carrier(FST(tensor_module k (algebra_module
      (k,s) (h:A->B),algebra_module (k,t) (j:A->C)))) ==> tensor_module_map k
      (algebra_module (k,s') (h':A->D),algebra_module (k,t) (j:A->C))
      (algebra_module (k,s') (h':A->D),algebra_module (k,t') (j':A->E)) (\x:D.
      x) (g:C->E) (tensor_module_map k (algebra_module (k,s)
      (h:A->B),algebra_module (k,t) (j:A->C)) (algebra_module (k,s')
      (h':A->D),algebra_module (k,t) (j:A->C)) (f:B->D) (\y:C. y) w) =
      tensor_ring_map (k,s,t,s',t') (h:A->B,j:A->C,h':A->D,j':A->E) (f,g) w`
      ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term (fun t -> aconv t `tensor_module_map k (algebra_module (k,s)
        (h:A->B),algebra_module (k,t) (j:A->C)) (algebra_module (k,s')
        (h':A->D),algebra_module (k,t') (j':A->E)) (f:B->D) (g:C->E)`)) (concl
        th)))) THEN
  DISCH_THEN(fun inj2 -> DISCH_THEN(fun inj1 ->
    MATCH_MP_TAC inj1 THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC inj2 THEN
    ASM_SIMP_TAC[])));;

let TENSOR_RING_MAP_ID = prove
 (`!r s t (h:A->B) (k:A->C) z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_map (r,s,t,s,t) (h,k,h,k) ((\x. x),(\y. y)) z = z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_ring_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
                 `tensor_ring (r,s,t) (h:A->B,k:A->C)`; `h:A->B`; `k:A->C`;
                 `tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h`;
                 `tensor_ring_inl (r,s,t) (h:A->B,k:A->C)`;
                 `tensor_ring_inr (r,s,t) (h:A->B,k:A->C)`;
                 `tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o (\x:B. x)`;
                 `tensor_ring_inr (r,s,t) (h:A->B,k:A->C) o (\y:C. y)`]
         TENSOR_RING_LIFT_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TENSOR_RING_LIFT_INJECTIONS]);;

let TENSOR_RING_MAP_COMPOSE = prove
 (`!r s t s' t' s'' t'' (h:A->B) (k:A->C) (h':A->D) (k':A->E)
    (h'':A->P) (k'':A->Q) f g f' g' z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g /\
        algebra_homomorphism (r,s',s'') (h',h'') f' /\
        algebra_homomorphism (r,t',t'') (k',k'') g' /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_map (r,s',t',s'',t'') (h',k',h'',k'') (f',g')
              (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g) z) =
            tensor_ring_map (r,s,t,s'',t'') (h,k,h'',k'') (f' o f,g' o g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,s') (h':A->D) /\ ring_homomorphism(r,t') (k':A->E)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ALGEBRA_STRUCTURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s ==> (f:B->D) x IN ring_carrier s') /\
    (!y. y IN ring_carrier t ==> (g:C->E) y IN ring_carrier t')`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism; ring_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s':D ring`;
                 `t':E ring`; `h:A->B`; `k:A->C`; `h':A->D`; `k':A->E`;
                 `f:B->D`; `g:C->E`] TENSOR_RING_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s':D ring`; `t':E ring`; `s'':P ring`;
                 `t'':Q ring`; `h':A->D`; `k':A->E`; `h'':A->P`;
                 `k'':A->Q`; `f':D->P`; `g':E->Q`] TENSOR_RING_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s'':P ring`;
                 `t'':Q ring`; `h:A->B`; `k:A->C`; `h'':A->P`;
                 `k'':A->Q`; `(f':D->P) o (f:B->D)`; `(g':E->Q) o (g:C->E)`]
         TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  REWRITE_TAC[algebra_homomorphism] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`;
                 `tensor_ring (r,s'',t'') (h'':A->P,k'':A->Q)`;
                 `h:A->B`; `k:A->C`;
                 `tensor_ring_map (r,s',t',s'',t'') (h',k',h'',k'')
                    (f':D->P,g':E->Q) o
                  tensor_ring_map (r,s,t,s',t') (h:A->B,k:A->C,h',k')
                    (f:B->D,g:C->E)`;
                 `tensor_ring_map (r,s,t,s'',t'') (h:A->B,k:A->C,h'',k'')
                    ((f':D->P) o (f:B->D),(g':E->Q) o (g:C->E))`]
         RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
  ASM_SIMP_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ASM_SIMP_TAC[]]);;

let TENSOR_RING_MAP_MULTIPLICATION_COMUL = prove
 (`!r s (h:A->B) d x y.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
                             (h,tensor_ring_inl (r,s,s) (h,h) o h) d /\
        x IN ring_carrier s /\ y IN ring_carrier s
        ==> tensor_ring_map
             (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),s,s)
             (tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h,h,h)
             (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)),
              tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)))
             (ring_mul (tensor_ring (r,tensor_ring (r,s,s) (h,h),
                                       tensor_ring (r,s,s) (h,h))
                                    (tensor_ring_inl (r,s,s) (h,h) o h,
                                     tensor_ring_inl (r,s,s) (h,h) o h))
               (tensor_ring_map
                 (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                  tensor_ring_inl (r,s,s) (h,h) o h)
                 (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
                 (d x))
               (tensor_ring_map
                 (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
                 (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                  tensor_ring_inl (r,s,s) (h,h) o h)
                 (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
                 (d y))) =
            d(ring_mul s x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,s) (h,h))
                     (tensor_ring_inl (r,s,s) (h:A->B,h) o h)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `\x:B. x`; `\x:B. x`]
    TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h)
      (tensor_ring_inl (r,s,s) (h:A->B,h)) /\
    algebra_homomorphism (r,s,tensor_ring (r,s,s) (h,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h)
      (tensor_ring_inr (r,s,s) (h:A->B,h))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:B->(B#B->A)->bool) x IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
    d y IN ring_carrier(tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)) /\
    d(ring_mul s x y) = ring_mul (tensor_ring (r,s,s) (h,h)) (d x) (d y)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [algebra_homomorphism]
     o check (fun th -> rand(concl th) = `d:B->(B#B->A)->bool`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ th
        (ASSUME `x IN ring_carrier(s:B ring)`));
      MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ th
        (ASSUME `y IN ring_carrier(s:B ring)`))]);
    ALL_TAC] THEN
  MAP_EVERY (fun f ->
    MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `s:B ring`;
      `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
      `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `h:A->B`; `h:A->B`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
      `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`; f; f]
     TENSOR_RING_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [algebra_homomorphism] o CONJUNCT1))
   [`tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)`] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_map
             (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),s,s)
             (tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h,h,h)
             (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)),
              tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)))
             (tensor_ring_map
               (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
               (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                tensor_ring_inl (r,s,s) (h,h) o h)
               (tensor_ring_inl (r,s,s) (h,h),tensor_ring_inl (r,s,s) (h,h))
               z) = z /\
            tensor_ring_map
             (r,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h),s,s)
             (tensor_ring_inl (r,s,s) (h,h) o h,
              tensor_ring_inl (r,s,s) (h,h) o h,h,h)
             (tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)),
              tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x)))
             (tensor_ring_map
               (r,s,s,tensor_ring (r,s,s) (h,h),tensor_ring (r,s,s) (h,h))
               (h,h,tensor_ring_inl (r,s,s) (h,h) o h,
                tensor_ring_inl (r,s,s) (h,h) o h)
               (tensor_ring_inr (r,s,s) (h,h),tensor_ring_inr (r,s,s) (h,h))
               z) = (z:(B#B->A)->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(B#B->A)->bool` THEN DISCH_TAC THEN
    MAP_EVERY (fun f ->
      MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `s:B ring`;
        `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
        `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
        `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
        `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
        `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
        `h:A->B`; `h:A->B`; f; f;
        `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
           ((\x:B. x),(\x:B. x))`;
        `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
           ((\x:B. x),(\x:B. x))`; `z:(B#B->A)->bool`]
       TENSOR_RING_MAP_COMPOSE))
     [`tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h)`;
      `tensor_ring_inr (r:A ring,s:B ring,s) (h:A->B,h)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
                   `z:(B#B->A)->bool`] TENSOR_RING_MAP_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> GEN_REWRITE_TAC
      (BINOP_CONV o RAND_CONV) [SYM th]) THEN
    CONJ_TAC THEN AP_THM_TAC THEN REWRITE_TAC[tensor_ring_map] THEN
    MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`;
    `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)`; `s:B ring`; `s:B ring`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`;
    `tensor_ring_inl (r:A ring,s:B ring,s) (h:A->B,h) o h`; `h:A->B`; `h:A->B`;
    `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
       ((\x:B. x),(\x:B. x))`;
    `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
       ((\x:B. x),(\x:B. x))`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o CONJUNCT1 o
    GEN_REWRITE_RULE I [algebra_homomorphism] o CONJUNCT1) THEN
  DISCH_THEN(fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
    lhand o snd)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let TENSOR_RING_LIFT_MULTIPLICATION_MAP = prove
 (`!r s (h:A->B) f g z.
        ring_homomorphism(r,s) h /\
        algebra_homomorphism (r,s,s) (h,h) f /\
        algebra_homomorphism (r,s,s) (h,h) g /\
        z IN ring_carrier(tensor_ring (r,s,s) (h,h))
        ==> tensor_ring_lift (r,s,s,s) (h,h,h) ((\x. x),(\x. x))
             (tensor_ring_map (r,s,s,s,s) (h,h,h,h) (f,g) z) =
            tensor_ring_lift (r,s,s,s) (h,h,h) (f,g) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`;
                 `h:A->B`; `h:A->B`; `\x:B. x`; `\x:B. x`]
    TENSOR_RING_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `s:B ring`;
                 `h:A->B`; `h:A->B`; `h:A->B`; `h:A->B`; `f:B->B`; `g:B->B`]
    TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[ALGEBRA_HOMOMORPHISM_ID] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s ==> (f:B->B) x IN ring_carrier s /\
                                (g:B->B) x IN ring_carrier s`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`;
    `h:A->B`; `f:B->B`; `g:B->B`;
    `tensor_ring_lift (r:A ring,s:B ring,s,s) (h:A->B,h,h)
       ((\x:B. x),(\x:B. x)) o
     tensor_ring_map (r,s,s,s,s) (h,h,h,h) (f:B->B,g:B->B)`]
   TENSOR_RING_LIFT_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_ring (r:A ring,s:B ring,s) (h:A->B,h)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TENSOR_RING_LIFT_MAP = prove
 (`!r s t s' t' w (h:A->B) (k:A->C) (h':A->D) (k':A->E) (u:A->P) f g p q z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        algebra_homomorphism (r,s,s') (h,h') f /\
        algebra_homomorphism (r,t,t') (k,k') g /\
        algebra_homomorphism (r,s',w) (h',u) p /\
        algebra_homomorphism (r,t',w) (k',u) q /\
        z IN ring_carrier(tensor_ring (r,s,t) (h,k))
        ==> tensor_ring_lift (r,s',t',w) (h',k',u) (p,q)
              (tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g) z) =
            tensor_ring_lift (r,s,t,w) (h,k,u) (p o f,q o g) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,s') (h':A->D) /\
                ring_homomorphism(r,t') (k':A->E)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ALGEBRA_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s':D ring`; `t':E ring`;
                 `h:A->B`; `k:A->C`; `h':A->D`; `k':A->E`; `f:B->D`; `g:C->E`]
         TENSOR_RING_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s':D ring`; `t':E ring`; `w:P ring`;
                 `h':A->D`; `k':A->E`; `u:A->P`; `p:D->P`; `q:E->P`]
         TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `w:P ring`;
    `h:A->B`; `k:A->C`; `u:A->P`; `(p:D->P) o (f:B->D)`; `(q:E->P) o (g:C->E)`;
    `tensor_ring_lift (r,s',t',w) (h':A->D,k':A->E,u:A->P) (p,q) o
     tensor_ring_map (r,s,t,s',t') (h:A->B,k:A->C,h',k') (f:B->D,g:C->E)`]
   TENSOR_RING_LIFT_UNIQUE) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`s':D ring`; `h':A->D`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    MAP_EVERY EXISTS_TAC [`t':E ring`; `k':A->E`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_ring (r,s',t') (h':A->D,k':A->E)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `s:B ring` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `t:C ring` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
    ASM_REWRITE_TAC[]]);;

let TENSOR_RING_MAP_EQ = prove
 (`!r s t s' t' (h:A->B) (k:A->C) (h':A->D) (k':A->E) f g f' g'.
        (!x. x IN ring_carrier s ==> f' x = f x) /\
        (!y. y IN ring_carrier t ==> g' y = g y)
        ==> tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f',g') =
            tensor_ring_map (r,s,t,s',t') (h,k,h',k') (f,g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tensor_ring_map] THEN
  MATCH_MP_TAC TENSOR_RING_LIFT_EQ THEN ASM_SIMP_TAC[o_THM]);;

let TENSOR_RING_MAP_SUBRING_SPAN = prove
 (`!k (s:B ring) (h:A->B) K z.
     ring_homomorphism(k,s) h /\ K subring_of s /\
     (!a. a IN ring_carrier k ==> h a IN K) /\
     z IN ring_carrier(tensor_ring (k,subring_generated s K,
                                    subring_generated s K) (h,h))
     ==> tensor_ring_map (k,subring_generated s K,subring_generated s K,s,s)
           (h,h,h,h) ((\y. y),(\y. y)) z IN
         module_span k
          (tensor_module k (algebra_module (k,s) h,algebra_module (k,s) h))
          {module_tensor k (algebra_module (k,s) h,algebra_module (k,s) h) a b |
           a IN K /\ b IN K}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated s (K:B->bool)) = K`
    ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,subring_generated s (K:B->bool)) (h:A->B)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebra_homomorphism (k,subring_generated s (K:B->bool),s)
                (h:A->B,h) (\y:B. y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subring_generated s (K:B->bool)`;
      `subring_generated s (K:B->bool)`; `s:B ring`; `s:B ring`; `h:A->B`;
      `h:A->B`; `h:A->B`; `h:A->B`; `\y:B. y`; `\y:B. y`] TENSOR_RING_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module_homomorphism k (tensor_module k (algebra_module
      (k,subring_generated s (K:B->bool)) (h:A->B),algebra_module
      (k,subring_generated s (K:B->bool)) (h:A->B)),tensor_module k
      (algebra_module (k,s) (h:A->B),algebra_module (k,s) (h:A->B)))
      (tensor_ring_map (k,subring_generated s (K:B->bool),subring_generated s
      (K:B->bool),s,s) (h:A->B,h,h,h) ((\y:B. y),(\y:B. y)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subring_generated s (K:B->bool)`;
       `subring_generated s (K:B->bool)`; `h:A->B`; `h:A->B`]
      TENSOR_RING_ALGEBRA_MODULE) THEN
    MP_TAC(ISPECL [`k:A ring`; `s:B ring`; `s:B ring`; `h:A->B`; `h:A->B`]
      TENSOR_RING_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `tensor_module k (algebra_module
        (k,subring_generated s (K:B->bool)) (h:A->B),algebra_module
        (k,subring_generated s (K:B->bool)) (h:A->B))`; `algebra_module
        (k,tensor_ring (k,subring_generated s (K:B->bool),subring_generated s
        (K:B->bool)) (h:A->B,h)) (tensor_ring_inl (k,subring_generated s
        (K:B->bool),subring_generated s (K:B->bool)) (h:A->B,h) o h)`;
        `tensor_module k (algebra_module (k,s) (h:A->B),algebra_module (k,s)
        (h:A->B))`; `tensor_ring_map (k,subring_generated s
        (K:B->bool),subring_generated s (K:B->bool),s,s) (h:A->B,h,h,h) ((\y:B.
        y),(\y:B. y))`]
      MODULE_HOMOMORPHISM_SOURCE_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,tensor_ring
        (k,subring_generated s (K:B->bool),subring_generated s (K:B->bool))
        (h:A->B,h)) (tensor_ring_inl (k,subring_generated s
        (K:B->bool),subring_generated s (K:B->bool)) (h:A->B,h) o h)`;
        `tensor_module k (algebra_module (k,s) (h:A->B),algebra_module (k,s)
        (h:A->B))`; `algebra_module (k,tensor_ring (k,s,s) (h:A->B,h))
        (tensor_ring_inl (k,s,s) (h:A->B,h) o h)`; `tensor_ring_map
        (k,subring_generated s (K:B->bool),subring_generated s (K:B->bool),s,s)
        (h:A->B,h,h,h) ((\y:B. y),(\y:B. y))`]
      MODULE_HOMOMORPHISM_TARGET_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:(B#B->A)->bool) IN module_span k (tensor_module k
      (algebra_module (k,subring_generated s (K:B->bool))
      (h:A->B),algebra_module (k,subring_generated s (K:B->bool)) (h:A->B)))
      {module_tensor k (algebra_module (k,subring_generated s (K:B->bool))
      (h:A->B),algebra_module (k,subring_generated s (K:B->bool)) (h:A->B)) x y
      | x,y | x IN K /\ y IN K}` MP_TAC THENL
   [MP_TAC(REWRITE_RULE[PAIR] (ISPECL [`k:A ring`;
       `FST(algebra_module (k,subring_generated s (K:B->bool)) (h:A->B))`;
           `SND(algebra_module (k,subring_generated s (K:B->bool)) (h:A->B))`;
           `FST(algebra_module (k,subring_generated s (K:B->bool)) (h:A->B))`;
           `SND(algebra_module (k,subring_generated s (K:B->bool)) (h:A->B))`]
       MODULE_SPAN_MODULE_TENSOR)) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(z:(B#B->A)->bool) IN
      ring_carrier(tensor_ring (k,subring_generated s
          (K:B->bool),subring_generated s (K:B->bool)) (h:A->B,h))` THEN
    ASM_SIMP_TAC[TENSOR_RING];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(tensor_ring_map (k,subring_generated s
      (K:B->bool),subring_generated s (K:B->bool),s,s) (h:A->B,h,h,h) ((\y:B.
      y),(\y:B. y))) (z:(B#B->A)->bool) IN
                IMAGE (tensor_ring_map (k,subring_generated s
                    (K:B->bool),subring_generated s (K:B->bool),s,s)
                    (h:A->B,h,h,h) ((\y:B. y),(\y:B. y))) (module_span k
                    (tensor_module k (algebra_module (k,subring_generated s
                    (K:B->bool)) (h:A->B),algebra_module (k,subring_generated s
                    (K:B->bool)) (h:A->B))) {module_tensor k (algebra_module
                    (k,subring_generated s (K:B->bool)) (h:A->B),algebra_module
                    (k,subring_generated s (K:B->bool)) (h:A->B)) x y | x,y |
                    x IN K /\ y IN K})` MP_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `tensor_module k (algebra_module
      (k,subring_generated s (K:B->bool)) (h:A->B),algebra_module
      (k,subring_generated s (K:B->bool)) (h:A->B))`; `tensor_module k
      (algebra_module (k,s) (h:A->B),algebra_module (k,s) (h:A->B))`;
      `tensor_ring_map (k,subring_generated s (K:B->bool),subring_generated s
      (K:B->bool),s,s) (h:A->B,h,h,h) ((\y:B. y),(\y:B. y))`; `{module_tensor k
      (algebra_module (k,subring_generated s (K:B->bool))
      (h:A->B),algebra_module (k,subring_generated s (K:B->bool)) (h:A->B)) x y
      | x,y | x IN K /\ y IN K}`]
    MODULE_SPAN_HOMOMORPHIC_IMAGE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_TENSOR_IN_CARRIER_ALGEBRA_MODULE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(SET_RULE `(u:C->bool) SUBSET t ==> x IN u ==> x IN t`) THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  UNDISCH_TAC `(x:B) IN K` THEN UNDISCH_TAC `(y:B) IN K` THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The triple tensor product (s (x) t) (x) u, with its injections j1, j2 and *)
(* j3 and the lifts [p,q,v] out of it; two ring maps out of it that agree on *)
(* the images of the injections agree on its carrier. The associativity      *)
(* isomorphism alpha: (s (x) t) (x) u -> s (x) (t (x) u), (x (x) y) (x) z    *)
(* |-> x (x) (y (x) z), is the lift of inl, inr o inl and inr o inr; its     *)
(* inverse is the lift of j1 and [j2,j3], and both composites are identities *)
(* by uniqueness. The associativity isomorphism sends (x (x) y) (x) z to     *)
(* x (x) (y (x) z) (TENSOR_RING_ASSOC_MODULE_TENSOR).                        *)
(* ------------------------------------------------------------------------- *)

let tensor_ring3 = new_definition
 `tensor_ring3 (r:A ring,s:B ring,t:C ring,u:D ring) (h:A->B,k:A->C,m:A->D) =
        tensor_ring (r,tensor_ring (r,s,t) (h,k),u)
                    (tensor_ring_inl (r,s,t) (h,k) o h,m)`;;

let tensor_ring3_inj1 = new_definition
 `tensor_ring3_inj1 (r:A ring,s:B ring,t:C ring,u:D ring)
                    (h:A->B,k:A->C,m:A->D) =
        tensor_ring_inl (r,tensor_ring (r,s,t) (h,k),u)
                        (tensor_ring_inl (r,s,t) (h,k) o h,m) o
        tensor_ring_inl (r,s,t) (h,k)`;;

let tensor_ring3_inj2 = new_definition
 `tensor_ring3_inj2 (r:A ring,s:B ring,t:C ring,u:D ring)
                    (h:A->B,k:A->C,m:A->D) =
        tensor_ring_inl (r,tensor_ring (r,s,t) (h,k),u)
                        (tensor_ring_inl (r,s,t) (h,k) o h,m) o
        tensor_ring_inr (r,s,t) (h,k)`;;

let tensor_ring3_inj3 = new_definition
 `tensor_ring3_inj3 (r:A ring,s:B ring,t:C ring,u:D ring)
                    (h:A->B,k:A->C,m:A->D) =
        tensor_ring_inr (r,tensor_ring (r,s,t) (h,k),u)
                        (tensor_ring_inl (r,s,t) (h,k) o h,m)`;;

let TENSOR_RING3_INJ = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,u) m
        ==> algebra_homomorphism (r,s,tensor_ring3 (r,s,t,u) (h,k,m))
             (h,tensor_ring3_inj1 (r,s,t,u) (h,k,m) o h)
             (tensor_ring3_inj1 (r,s,t,u) (h,k,m)) /\
            algebra_homomorphism (r,t,tensor_ring3 (r,s,t,u) (h,k,m))
             (k,tensor_ring3_inj1 (r,s,t,u) (h,k,m) o h)
             (tensor_ring3_inj2 (r,s,t,u) (h,k,m)) /\
            algebra_homomorphism (r,u,tensor_ring3 (r,s,t,u) (h,k,m))
             (m,tensor_ring3_inj1 (r,s,t,u) (h,k,m) o h)
             (tensor_ring3_inj3 (r,s,t,u) (h,k,m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tensor_ring3; tensor_ring3_inj1; tensor_ring3_inj2;
              tensor_ring3_inj3; GSYM o_ASSOC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE ORELSE
   ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR]) THEN
  EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN
  EXISTS_TAC `tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h` THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR]);;

let tensor_ring3_lift = new_definition
 `tensor_ring3_lift (r:A ring,s:B ring,t:C ring,u:D ring,w:E ring)
                    (h:A->B,k:A->C,m:A->D,c:A->E) (p:B->E,q:C->E,v:D->E) =
        tensor_ring_lift (r,tensor_ring (r,s,t) (h,k),u,w)
                         (tensor_ring_inl (r,s,t) (h,k) o h,m,c)
                         (tensor_ring_lift (r,s,t,w) (h,k,c) (p,q),v)`;;

let TENSOR_RING3_LIFT = prove
 (`!r s t u w (h:A->B) (k:A->C) (m:A->D) (c:A->E) p q v.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,u) m /\
        algebra_homomorphism (r,s,w) (h,c) p /\
        algebra_homomorphism (r,t,w) (k,c) q /\
        algebra_homomorphism (r,u,w) (m,c) v
        ==> algebra_homomorphism (r,tensor_ring3 (r,s,t,u) (h,k,m),w)
             (tensor_ring3_inj1 (r,s,t,u) (h,k,m) o h,c)
             (tensor_ring3_lift (r,s,t,u,w) (h,k,m,c) (p,q,v)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring3_lift (r,s,t,u,w) (h,k,m,c) (p,q,v)
                      (tensor_ring3_inj1 (r,s,t,u) (h,k,m) x) = p x) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring3_lift (r,s,t,u,w) (h,k,m,c) (p,q,v)
                      (tensor_ring3_inj2 (r,s,t,u) (h,k,m) y) = q y) /\
            (!z. z IN ring_carrier u
                 ==> tensor_ring3_lift (r,s,t,u,w) (h,k,m,c) (p,q,v)
                      (tensor_ring3_inj3 (r,s,t,u) (h,k,m) z) = v z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tensor_ring3; tensor_ring3_inj1; tensor_ring3_inj2;
              tensor_ring3_inj3; tensor_ring3_lift; o_THM; GSYM o_ASSOC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:E ring`; `h:A->B`;
                 `k:A->C`; `c:A->E`; `p:B->E`; `q:C->E`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s
         ==> tensor_ring_inl (r,s,t) (h:A->B,k:A->C) x IN
             ring_carrier(tensor_ring (r,s,t) (h,k))) /\
    (!y. y IN ring_carrier t
         ==> tensor_ring_inr (r,s,t) (h:A->B,k:A->C) y IN
             ring_carrier(tensor_ring (r,s,t) (h,k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `s:B ring`; EXISTS_TAC `t:C ring`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `tensor_ring (r,s,t) (h:A->B,k:A->C)`; `u:D ring`;
                 `w:E ring`; `tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h`;
                 `m:A->D`; `c:A->E`;
                 `tensor_ring_lift (r,s,t,w) (h:A->B,k:A->C,c:A->E)
                                   (p:B->E,q:C->E)`; `v:D->E`]
         TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING3 = prove
 (`!r s t u w (h:A->B) (k:A->C) (m:A->D)
    (f:((((B#C->A)->bool)#D->A)->bool)->E) g.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,u) m /\
        ring_homomorphism(tensor_ring3 (r,s,t,u) (h,k,m),w) f /\
        ring_homomorphism(tensor_ring3 (r,s,t,u) (h,k,m),w) g /\
        (!x. x IN ring_carrier s
             ==> f(tensor_ring3_inj1 (r,s,t,u) (h,k,m) x) =
                 g(tensor_ring3_inj1 (r,s,t,u) (h,k,m) x)) /\
        (!y. y IN ring_carrier t
             ==> f(tensor_ring3_inj2 (r,s,t,u) (h,k,m) y) =
                 g(tensor_ring3_inj2 (r,s,t,u) (h,k,m) y)) /\
        (!z. z IN ring_carrier u
             ==> f(tensor_ring3_inj3 (r,s,t,u) (h,k,m) z) =
                 g(tensor_ring3_inj3 (r,s,t,u) (h,k,m) z))
        ==> !z. z IN ring_carrier(tensor_ring3 (r,s,t,u) (h,k,m))
                ==> f z = g z`,
  REWRITE_TAC[tensor_ring3; tensor_ring3_inj1; tensor_ring3_inj2;
              tensor_ring3_inj3; o_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING THEN
  EXISTS_TAC `w:E ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `w:E ring`; `h:A->B`;
                 `k:A->C`;
                 `(f:((((B#C->A)->bool)#D->A)->bool)->E) o
                  tensor_ring_inl (r,tensor_ring (r,s,t) (h,k),u)
                    (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h,m:A->D)`;
                 `(g:((((B#C->A)->bool)#D->A)->bool)->E) o
                  tensor_ring_inl (r,tensor_ring (r,s,t) (h,k),u)
                    (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h,m:A->D)`]
         RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `tensor_ring (r,tensor_ring (r,s,t) (h,k),u)
                (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h,m:A->D)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL]);;

let tensor_ring_assoc = new_definition
 `tensor_ring_assoc (r:A ring,s:B ring,t:C ring,u:D ring)
                    (h:A->B,k:A->C,m:A->D) =
        tensor_ring3_lift
         (r,s,t,u,tensor_ring (r,s,tensor_ring (r,t,u) (k,m))
                              (h,tensor_ring_inl (r,t,u) (k,m) o k))
         (h,k,m,tensor_ring_inl (r,s,tensor_ring (r,t,u) (k,m))
                                (h,tensor_ring_inl (r,t,u) (k,m) o k) o h)
         (tensor_ring_inl (r,s,tensor_ring (r,t,u) (k,m))
                          (h,tensor_ring_inl (r,t,u) (k,m) o k),
          tensor_ring_inr (r,s,tensor_ring (r,t,u) (k,m))
                          (h,tensor_ring_inl (r,t,u) (k,m) o k) o
          tensor_ring_inl (r,t,u) (k,m),
          tensor_ring_inr (r,s,tensor_ring (r,t,u) (k,m))
                          (h,tensor_ring_inl (r,t,u) (k,m) o k) o
          tensor_ring_inr (r,t,u) (k,m))`;;

let ALGEBRA_ISOMORPHISM_TENSOR_RING_ASSOC = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,u) m
        ==> algebra_isomorphism
             (r,tensor_ring3 (r,s,t,u) (h,k,m),
              tensor_ring (r,s,tensor_ring (r,t,u) (k,m))
                          (h,tensor_ring_inl (r,t,u) (k,m) o k))
             (tensor_ring3_inj1 (r,s,t,u) (h,k,m) o h,
              tensor_ring_inl (r,s,tensor_ring (r,t,u) (k,m))
                              (h,tensor_ring_inl (r,t,u) (k,m) o k) o h)
             (tensor_ring_assoc (r,s,t,u) (h,k,m)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_assoc (r,s,t,u) (h,k,m)
                      (tensor_ring3_inj1 (r,s,t,u) (h,k,m) x) =
                     tensor_ring_inl (r,s,tensor_ring (r,t,u) (k,m))
                                     (h,tensor_ring_inl (r,t,u) (k,m) o k) x) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring_assoc (r,s,t,u) (h,k,m)
                      (tensor_ring3_inj2 (r,s,t,u) (h,k,m) y) =
                     tensor_ring_inr (r,s,tensor_ring (r,t,u) (k,m))
                                     (h,tensor_ring_inl (r,t,u) (k,m) o k)
                      (tensor_ring_inl (r,t,u) (k,m) y)) /\
            (!z. z IN ring_carrier u
                 ==> tensor_ring_assoc (r,s,t,u) (h,k,m)
                      (tensor_ring3_inj3 (r,s,t,u) (h,k,m) z) =
                     tensor_ring_inr (r,s,tensor_ring (r,t,u) (k,m))
                                     (h,tensor_ring_inl (r,t,u) (k,m) o k)
                      (tensor_ring_inr (r,t,u) (k,m) z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,t,u) (k:A->C,m:A->D))
    (tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `t:C ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                      (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k))
    (tensor_ring_inl (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
     (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k) o h)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier t ==> tensor_ring_inl (r,t,u) (k:A->C,m:A->D) y IN
     ring_carrier(tensor_ring (r,t,u) (k:A->C,m:A->D))) /\
    (!z. z IN ring_carrier u ==> tensor_ring_inr (r,t,u) (k:A->C,m:A->D) z IN
     ring_carrier(tensor_ring (r,t,u) (k:A->C,m:A->D)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `t:C ring`; EXISTS_TAC `u:D ring`] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `u:D ring`;
                 `tensor_ring (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                  (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k)`;
                 `h:A->B`; `k:A->C`; `m:A->D`;
                 `tensor_ring_inl (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                  (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k) o h`;
                 `tensor_ring_inl (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                  (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k)`;
                 `tensor_ring_inr (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                  (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k) o
                  tensor_ring_inl (r,t,u) (k:A->C,m:A->D)`;
                 `tensor_ring_inr (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                  (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k) o
                  tensor_ring_inr (r,t,u) (k:A->C,m:A->D)`]
         TENSOR_RING3_LIFT) THEN
  REWRITE_TAC[GSYM tensor_ring_assoc; o_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL] THEN
    CONJ_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_ring (r,t,u) (k:A->C,m:A->D)` THEN EXISTS_TAC
      `tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k` THEN
    ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
                 ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `u:D ring`; `h:A->B`;
                 `k:A->C`; `m:A->D`] TENSOR_RING3_INJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `u:D ring`;
                 `tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D)`; `k:A->C`;
                 `m:A->D`; `tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o
                            h`; `tensor_ring3_inj2 (r,s,t,u)
                                 (h:A->B,k:A->C,m:A->D)`;
                 `tensor_ring3_inj3 (r,s,t,u) (h:A->B,k:A->C,m:A->D)`]
                   TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `tensor_ring (r,t,u) (k:A->C,m:A->D)`;
                 `tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D)`; `h:A->B`;
                 `tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k`;
                 `tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o h`;
                 `tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D)`;
                 `tensor_ring_lift
                  (r,t,u,tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D))
                  (k,m,tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o h)
                  (tensor_ring3_inj2 (r,s,t,u) (h:A->B,k:A->C,m:A->D),
                   tensor_ring3_inj3 (r,s,t,u) (h:A->B,k:A->C,m:A->D))`]
                   TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN ring_carrier(tensor_ring (r,t,u) (k:A->C,m:A->D))
        ==> tensor_ring_assoc (r,s,t,u) (h:A->B,k:A->C,m:A->D)
          (tensor_ring_lift
           (r,t,u,tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D))
           (k,m,tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o h)
           (tensor_ring3_inj2 (r,s,t,u) (h:A->B,k:A->C,m:A->D),tensor_ring3_inj3
            (r,s,t,u) (h:A->B,k:A->C,m:A->D)) v) = tensor_ring_inr
          (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
          (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k) v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `u:D ring`;
                   `tensor_ring (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                    (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o
                     k)`; `k:A->C`;
                   `m:A->D`; `tensor_ring_assoc (r,s,t,u)
                              (h:A->B,k:A->C,m:A->D) o tensor_ring_lift
                              (r,t,u,tensor_ring3 (r,s,t,u)
                               (h:A->B,k:A->C,m:A->D))
                              (k,m,tensor_ring3_inj1 (r,s,t,u)
                               (h:A->B,k:A->C,m:A->D) o h)
                              (tensor_ring3_inj2 (r,s,t,u)
                               (h:A->B,k:A->C,m:A->D),tensor_ring3_inj3
                               (r,s,t,u) (h:A->B,k:A->C,m:A->D))`;
                   `tensor_ring_inr (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                    (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k)`]
           RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D)` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR]];
    ALL_TAC] THEN
  REWRITE_TAC[algebra_isomorphism; ring_isomorphism; ring_isomorphisms] THEN
  CONJ_TAC THENL [ALL_TAC;
                  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
                  ASM_REWRITE_TAC[]] THEN
  EXISTS_TAC `tensor_ring_lift
              (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D),tensor_ring3 (r,s,t,u)
               (h:A->B,k:A->C,m:A->D))
              (h,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k,tensor_ring3_inj1
               (r,s,t,u) (h:A->B,k:A->C,m:A->D) o h)
              (tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D),
               tensor_ring_lift
               (r,t,u,tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D))
               (k,m,tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o h)
               (tensor_ring3_inj2 (r,s,t,u) (h:A->B,k:A->C,m:A->D),
                tensor_ring3_inj3 (r,s,t,u) (h:A->B,k:A->C,m:A->D)))` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `u:D ring`;
                   `tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D)`;
                   `h:A->B`; `k:A->C`; `m:A->D`;
                   `tensor_ring_lift
                    (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D),tensor_ring3
                     (r,s,t,u) (h:A->B,k:A->C,m:A->D))
                    (h,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k,
                     tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o h)
                    (tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D),
                     tensor_ring_lift
                     (r,t,u,tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D))
                     (k,m,tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o
                      h) (tensor_ring3_inj2 (r,s,t,u) (h:A->B,k:A->C,m:A->D),
                          tensor_ring3_inj3 (r,s,t,u) (h:A->B,k:A->C,m:A->D))) o
                    tensor_ring_assoc (r,s,t,u) (h:A->B,k:A->C,m:A->D)`;
                   `\z:(((B#C->A)->bool)#D->A)->bool. z`]
           RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING3) THEN
    ASM_SIMP_TAC[o_THM; RING_HOMOMORPHISM_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `tensor_ring (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
       (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k)` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`;
                   `tensor_ring (r,t,u) (k:A->C,m:A->D)`;
                   `tensor_ring (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D))
                    (h:A->B,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o
                     k)`; `h:A->B`;
                   `tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k`;
                   `tensor_ring_assoc (r,s,t,u) (h:A->B,k:A->C,m:A->D) o
                    tensor_ring_lift
                    (r,s,tensor_ring (r,t,u) (k:A->C,m:A->D),tensor_ring3
                     (r,s,t,u) (h:A->B,k:A->C,m:A->D))
                    (h,tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k,
                     tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o h)
                    (tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D),
                     tensor_ring_lift
                     (r,t,u,tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D))
                     (k,m,tensor_ring3_inj1 (r,s,t,u) (h:A->B,k:A->C,m:A->D) o
                      h) (tensor_ring3_inj2 (r,s,t,u) (h:A->B,k:A->C,m:A->D),
                          tensor_ring3_inj3 (r,s,t,u) (h:A->B,k:A->C,m:A->D)))`;
                   `\z:(B#((C#D->A)->bool)->A)->bool. z`]
           RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
    ASM_SIMP_TAC[o_THM; RING_HOMOMORPHISM_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
      `tensor_ring3 (r,s,t,u) (h:A->B,k:A->C,m:A->D)` THEN
    ASM_REWRITE_TAC[]]);;

let TENSOR_RING_ASSOC_MODULE_TENSOR = prove
 (`!r s t u (h:A->B) (k:A->C) (m:A->D) x y z.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,u) m /\
        x IN ring_carrier s /\ y IN ring_carrier t /\ z IN ring_carrier u
        ==> tensor_ring_assoc (r,s,t,u) (h,k,m)
             (module_tensor r
               (algebra_module (r,tensor_ring (r,s,t) (h,k))
                               (tensor_ring_inl (r,s,t) (h,k) o h),
                algebra_module (r,u) m)
               (module_tensor r (algebra_module (r,s) h,algebra_module (r,t) k)
                              x y) z) =
            module_tensor r
             (algebra_module (r,s) h,
              algebra_module (r,tensor_ring (r,t,u) (k,m))
                             (tensor_ring_inl (r,t,u) (k,m) o k))
             x (module_tensor r (algebra_module (r,t) k,algebra_module (r,u) m)
                              y z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `u:D ring`; `h:A->B`;
                 `k:A->C`; `m:A->D`] ALGEBRA_ISOMORPHISM_TENSOR_RING_ASSOC) THEN
  ASM_REWRITE_TAC[algebra_isomorphism; tensor_ring3; tensor_ring3_inj1;
                  tensor_ring3_inj2; tensor_ring3_inj3; o_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h) /\
    ring_homomorphism(r,tensor_ring (r,t,u) (k,m))
      (tensor_ring_inl (r,t,u) (k:A->C,m:A->D) o k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_STRUCTURE]; ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC)
   [ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
      RING_HOMOMORPHISM_TENSOR_RING_INL;
    ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
      RING_HOMOMORPHISM_TENSOR_RING_INR;
    ISPECL [`r:A ring`; `t:C ring`; `u:D ring`; `k:A->C`; `m:A->D`]
      RING_HOMOMORPHISM_TENSOR_RING_INL;
    ISPECL [`r:A ring`; `t:C ring`; `u:D ring`; `k:A->C`; `m:A->D`]
      RING_HOMOMORPHISM_TENSOR_RING_INR;
    ISPECL [`r:A ring`; `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`;
            `u:D ring`;
            `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o h`;
            `m:A->D`] RING_HOMOMORPHISM_TENSOR_RING_INL;
    ISPECL [`r:A ring`; `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`;
            `u:D ring`;
            `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o h`;
            `m:A->D`] RING_HOMOMORPHISM_TENSOR_RING_INR;
    ISPECL [`r:A ring`; `s:B ring`;
            `tensor_ring (r:A ring,t:C ring,u:D ring) (k,m)`; `h:A->B`;
            `tensor_ring_inl (r:A ring,t:C ring,u:D ring) (k,m) o k`]
      RING_HOMOMORPHISM_TENSOR_RING_INL;
    ISPECL [`r:A ring`; `s:B ring`;
            `tensor_ring (r:A ring,t:C ring,u:D ring) (k,m)`; `h:A->B`;
            `tensor_ring_inl (r:A ring,t:C ring,u:D ring) (k,m) o k`]
      RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
  DEEP_ASM_SIMP_TAC[GSYM TENSOR_RING_MUL_INL_INR; TENSOR_RING_MODULE_TENSOR;
                    RING_MUL; RING_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Extension and restriction of scalars for algebra maps. An r-algebra map q *)
(* from s to a w-algebra z (structure v o u) extends to the w-algebra map    *)
(* [q,v] from s (x)_r w, which agrees with q on inl                          *)
(* (TENSOR_RING_LIFT_BASE_CHANGE); conversely a w-algebra map p from s (x)_r *)
(* w gives the r-algebra map p o inl                                         *)
(* (ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL).                           *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E) p.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) p
        ==> algebra_homomorphism (r,s,z) (h,v o u)
                                 (p o tensor_ring_inl (r,s,w) (h,u))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_COMPOSE THEN
  MAP_EVERY EXISTS_TAC
   [`tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u) o (u:A->D)`] THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL_ALT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[algebra_homomorphism]) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let TENSOR_RING_LIFT_BASE_CHANGE = prove
 (`!r s w z (h:A->B) (u:A->D) (v:D->E) q.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u /\
        ring_homomorphism(w,z) v /\
        algebra_homomorphism (r,s,z) (h,v o u) q
        ==> algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
             (tensor_ring_inr (r,s,w) (h,u),v)
             (tensor_ring_lift (r,s,w,z) (h,u,v o u) (q,v)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_lift (r,s,w,z) (h,u,v o u) (q,v)
                      (tensor_ring_inl (r,s,w) (h,u) x) = q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `z:E ring`;
                 `h:A->B`; `u:A->D`; `(v:D->E) o (u:A->D)`;
                 `q:B->E`; `v:D->E`] TENSOR_RING_LIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM]; ALL_TAC] THEN
  SIMP_TAC[algebra_homomorphism]);;

(* ------------------------------------------------------------------------- *)
(* Base change of a tensor product of algebras. tensor_ring_base_change is   *)
(* the w-algebra map from (s (x)_r t) (x)_r w to (s (x)_r w) (x)_w (t (x)_r  *)
(* w) that sends (x (x) y) (x) c to (x (x) 1) (x) (y (x) 1) times c; it is   *)
(* built from the lifts above, and TENSOR_RING_BASE_CHANGE gives its values  *)
(* on the generators.                                                        *)
(* ------------------------------------------------------------------------- *)

let tensor_ring_base_change = new_definition
 `tensor_ring_base_change (r:A ring,s:B ring,t:C ring,w:D ring)
                          (h:A->B,k:A->C,u:A->D) =
        tensor_ring_lift
         (r,tensor_ring (r,s,t) (h,k),w,
          tensor_ring (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
                      (tensor_ring_inr (r,s,w) (h,u),
                       tensor_ring_inr (r,t,w) (k,u)))
         (tensor_ring_inl (r,s,t) (h,k) o h,u,
          (tensor_ring_inl
            (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
            (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,t,w) (k,u)) o
           tensor_ring_inr (r,s,w) (h,u)) o u)
         (tensor_ring_lift
           (r,s,t,tensor_ring (w,tensor_ring (r,s,w) (h,u),
                                  tensor_ring (r,t,w) (k,u))
                                 (tensor_ring_inr (r,s,w) (h,u),
                                  tensor_ring_inr (r,t,w) (k,u)))
           (h,k,(tensor_ring_inl
                  (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
                  (tensor_ring_inr (r,s,w) (h,u),
                   tensor_ring_inr (r,t,w) (k,u)) o
                 tensor_ring_inr (r,s,w) (h,u)) o u)
           (tensor_ring_inl
             (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
             (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,t,w) (k,u)) o
            tensor_ring_inl (r,s,w) (h,u),
            tensor_ring_inr
             (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
             (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,t,w) (k,u)) o
            tensor_ring_inl (r,t,w) (k,u)),
          tensor_ring_inl
           (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
           (tensor_ring_inr (r,s,w) (h,u),tensor_ring_inr (r,t,w) (k,u)) o
          tensor_ring_inr (r,s,w) (h,u))`;;

let TENSOR_RING_BASE_CHANGE_LIFT = prove
 (`!r s t w z (h:A->B) (k:A->C) (u:A->D) (v:D->E) a b.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,w) u /\ ring_homomorphism(w,z) v /\
        algebra_homomorphism (w,tensor_ring (r,s,w) (h,u),z)
                             (tensor_ring_inr (r,s,w) (h,u),v) a /\
        algebra_homomorphism (w,tensor_ring (r,t,w) (k,u),z)
                             (tensor_ring_inr (r,t,w) (k,u),v) b
        ==> algebra_homomorphism
             (w,tensor_ring (r,tensor_ring (r,s,t) (h,k),w)
                            (tensor_ring_inl (r,s,t) (h,k) o h,u),z)
             (tensor_ring_inr (r,tensor_ring (r,s,t) (h,k),w)
                              (tensor_ring_inl (r,s,t) (h,k) o h,u),v)
             (tensor_ring_lift
               (r,tensor_ring (r,s,t) (h,k),w,z)
               (tensor_ring_inl (r,s,t) (h,k) o h,u,v o u)
               (tensor_ring_lift (r,s,t,z) (h,k,v o u)
                  (a o tensor_ring_inl (r,s,w) (h,u),
                   b o tensor_ring_inl (r,t,w) (k,u)),v)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_lift
                      (r,tensor_ring (r,s,t) (h,k),w,z)
                      (tensor_ring_inl (r,s,t) (h,k) o h,u,v o u)
                      (tensor_ring_lift (r,s,t,z) (h,k,v o u)
                         (a o tensor_ring_inl (r,s,w) (h,u),
                          b o tensor_ring_inl (r,t,w) (k,u)),v)
                      (tensor_ring_inl (r,tensor_ring (r,s,t) (h,k),w)
                                       (tensor_ring_inl (r,s,t) (h,k) o h,u)
                                       (tensor_ring_inl (r,s,t) (h,k) x)) =
                     a(tensor_ring_inl (r,s,w) (h,u) x)) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring_lift
                      (r,tensor_ring (r,s,t) (h,k),w,z)
                      (tensor_ring_inl (r,s,t) (h,k) o h,u,v o u)
                      (tensor_ring_lift (r,s,t,z) (h,k,v o u)
                         (a o tensor_ring_inl (r,s,w) (h,u),
                          b o tensor_ring_inl (r,t,w) (k,u)),v)
                      (tensor_ring_inl (r,tensor_ring (r,s,t) (h,k),w)
                                       (tensor_ring_inl (r,s,t) (h,k) o h,u)
                                       (tensor_ring_inr (r,s,t) (h,k) y)) =
                     b(tensor_ring_inl (r,t,w) (k,u) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`; `z:E ring`; `h:A->B`; `k:A->C`;
    `(v:D->E) o (u:A->D)`;
    `(a:((B#D->A)->bool)->E) o tensor_ring_inl (r:A ring,s:B ring,w:D ring)
                                                (h,u)`;
    `(b:((C#D->A)->bool)->E) o tensor_ring_inl (r:A ring,t:C ring,w:D ring)
                                                (k,u)`]
   TENSOR_RING_LIFT) THEN
  ASM_SIMP_TAC[ALGEBRA_HOMOMORPHISM_COMPOSE_TENSOR_RING_INL] THEN
  ABBREV_TAC
   `q = tensor_ring_lift (r:A ring,s:B ring,t:C ring,z:E ring) (h,k,v o u)
         ((a:((B#D->A)->bool)->E) o tensor_ring_inl (r,s,w:D ring) (h,u),
          (b:((C#D->A)->bool)->E) o tensor_ring_inl (r,t,w) (k,u:A->D))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)`;
    `w:D ring`; `z:E ring`;
    `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) o (h:A->B)`;
    `u:A->D`; `v:D->E`; `q:((B#C->A)->bool)->E`]
   TENSOR_RING_LIFT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h,k) x IN
      ring_carrier(tensor_ring (r,s,t) (h,k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
      ASM_SIMP_TAC[o_THM]];
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k) y IN
      ring_carrier(tensor_ring (r,s,t) (h,k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `t:C ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR];
      ASM_SIMP_TAC[o_THM]]]);;

let TENSOR_RING_BASE_CHANGE = prove
 (`!r s t w (h:A->B) (k:A->C) (u:A->D).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_homomorphism(r,w) u
        ==> algebra_homomorphism
             (w,tensor_ring (r,tensor_ring (r,s,t) (h,k),w)
                            (tensor_ring_inl (r,s,t) (h,k) o h,u),
              tensor_ring (w,tensor_ring (r,s,w) (h,u),
                             tensor_ring (r,t,w) (k,u))
                            (tensor_ring_inr (r,s,w) (h,u),
                             tensor_ring_inr (r,t,w) (k,u)))
             (tensor_ring_inr (r,tensor_ring (r,s,t) (h,k),w)
                              (tensor_ring_inl (r,s,t) (h,k) o h,u),
              tensor_ring_inl
               (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
               (tensor_ring_inr (r,s,w) (h,u),
                tensor_ring_inr (r,t,w) (k,u)) o
              tensor_ring_inr (r,s,w) (h,u))
             (tensor_ring_base_change (r,s,t,w) (h,k,u)) /\
            (!x. x IN ring_carrier s
                 ==> tensor_ring_base_change (r,s,t,w) (h,k,u)
                      (tensor_ring_inl (r,tensor_ring (r,s,t) (h,k),w)
                                       (tensor_ring_inl (r,s,t) (h,k) o h,u)
                                       (tensor_ring_inl (r,s,t) (h,k) x)) =
                     tensor_ring_inl
                      (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
                      (tensor_ring_inr (r,s,w) (h,u),
                       tensor_ring_inr (r,t,w) (k,u))
                      (tensor_ring_inl (r,s,w) (h,u) x)) /\
            (!y. y IN ring_carrier t
                 ==> tensor_ring_base_change (r,s,t,w) (h,k,u)
                      (tensor_ring_inl (r,tensor_ring (r,s,t) (h,k),w)
                                       (tensor_ring_inl (r,s,t) (h,k) o h,u)
                                       (tensor_ring_inr (r,s,t) (h,k) y)) =
                     tensor_ring_inr
                      (w,tensor_ring (r,s,w) (h,u),tensor_ring (r,t,w) (k,u))
                      (tensor_ring_inr (r,s,w) (h,u),
                       tensor_ring_inr (r,t,w) (k,u))
                      (tensor_ring_inl (r,t,w) (k,u) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tensor_ring_base_change] THEN
  MATCH_MP_TAC TENSOR_RING_BASE_CHANGE_LIFT THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INL;
               ALGEBRA_HOMOMORPHISM_TENSOR_RING_INR] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR;
               RING_HOMOMORPHISM_TENSOR_RING_INL]);;

(* ------------------------------------------------------------------------- *)
(* The unit laws s (x) r ~= s and r (x) t ~= t, with inl, resp. inr, as the  *)
(* isomorphism. Here r is an algebra over itself through (\x. x).            *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_ISOMORPHISM_TENSOR_RING_RID = prove
 (`!r s (h:A->B).
        ring_homomorphism(r,s) h
        ==> algebra_isomorphism
             (r,s,tensor_ring (r,s,r) (h,(\x. x)))
             (h,tensor_ring_inl (r,s,r) (h,(\x. x)) o h)
             (tensor_ring_inl (r,s,r) (h,(\x. x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `s:B ring`; `h:A->B`;
                 `\x:A. x`; `h:A->B`; `\x:B. x`; `h:A->B`]
                TENSOR_RING_UNIVERSAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; ALGEBRA_HOMOMORPHISM_ID;
               ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B#A->A)->bool)->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [algebra_homomorphism]) THEN
  REWRITE_TAC[algebra_isomorphism; ring_isomorphism; ring_isomorphisms;
              o_THM] THEN
  EXISTS_TAC `q:((B#A->A)->bool)->B` THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL; RING_HOMOMORPHISM_ID] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`;
                 `tensor_ring (r:A ring,s:B ring,r) (h:A->B,(\x:A. x))`;
                 `h:A->B`; `\x:A. x`;
                 `tensor_ring_inl (r:A ring,s:B ring,r) (h:A->B,(\x:A. x)) o
                  (q:((B#A->A)->bool)->B)`;
                 `\z:(B#A->A)->bool. z`]
                RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; o_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL; RING_HOMOMORPHISM_ID];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `r:A ring`; `h:A->B`;
                     `\x:A. x`; `y:A`] TENSOR_RING_INL_INR) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_ID]];
    REWRITE_TAC[]]);;

let ALGEBRA_ISOMORPHISM_TENSOR_RING_LID = prove
 (`!r t (k:A->C).
        ring_homomorphism(r,t) k
        ==> algebra_isomorphism
             (r,t,tensor_ring (r,r,t) ((\x. x),k))
             (k,tensor_ring_inl (r,r,t) ((\x. x),k) o (\x. x))
             (tensor_ring_inr (r,r,t) ((\x. x),k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `t:C ring`; `t:C ring`; `\x:A. x`;
                 `k:A->C`; `k:A->C`; `k:A->C`; `\x:C. x`]
                TENSOR_RING_UNIVERSAL) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; ALGEBRA_HOMOMORPHISM_ID;
               ALGEBRA_HOMOMORPHISM_STRUCTURE_MAP] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((A#C->A)->bool)->C` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [algebra_homomorphism]) THEN
  REWRITE_TAC[algebra_isomorphism; ring_isomorphism; ring_isomorphisms;
              o_THM] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `q:((A#C->A)->bool)->C` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR; RING_HOMOMORPHISM_ID] THEN
    MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `t:C ring`;
                   `tensor_ring (r:A ring,r,t:C ring) ((\x:A. x),k:A->C)`;
                   `\x:A. x`; `k:A->C`;
                   `tensor_ring_inr (r:A ring,r,t:C ring) ((\x:A. x),k:A->C) o
                    (q:((A#C->A)->bool)->C)`;
                   `\z:(A#C->A)->bool. z`]
                  RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ID; o_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `t:C ring` THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR; RING_HOMOMORPHISM_ID];
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `t:C ring`; `\x:A. x`;
                       `k:A->C`; `x:A`] TENSOR_RING_INL_INR) THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_ID]];
      REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`r:A ring`; `r:A ring`; `t:C ring`; `\x:A. x`;
                   `k:A->C`; `a:A`] TENSOR_RING_INL_INR) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Base change: s (x) t is an s-algebra through inl, and its s-module is the *)
(* base change of the r-module of t. Finite and finite-type algebras are     *)
(* stable under base change.                                                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> module_isomorphism s
             (algebra_module (s,tensor_ring (r,s,t) (h,k))
                             (tensor_ring_inl (r,s,t) (h,k)),
              base_change_module (r,s) h (algebra_module (r,t) k))
             (\z. z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              ALGEBRA_MODULE; BASE_CHANGE_MODULE] THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP_TENSOR_RING; GROUP_ISOMORPHISM_ID;
               GROUP_HOMOMORPHISM_ID] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `z:(B#C->A)->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                 `FST(algebra_module (r:A ring,t:C ring) (k:A->C))`;
                 `SND(algebra_module (r:A ring,t:C ring) (k:A->C))`; `a:B`]
                BASE_CHANGE_MODULE_ACTION) THEN
  ASM_SIMP_TAC[PAIR; MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                MODULE_BILINEAR_TENSOR_RING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_BILINEAR_ALT] o
             CONJUNCT1) THEN
  UNDISCH_TAC
   `(z:(B#C->A)->bool) IN group_carrier(FST(tensor_module r
      (algebra_module (r:A ring,s:B ring) (h:A->B),
       algebra_module (r:A ring,t:C ring) (k:A->C))))` THEN
  ASM_SIMP_TAC[TENSOR_RING; tensor_ring_inl] THEN
  SPEC_TAC(`z:(B#C->A)->bool`,`z:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
  EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                               algebra_module (r:A ring,t:C ring) k)` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_TENSOR_IN_CARRIER_ALGEBRA_MODULE;
               RING_1; ETA_AX] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[TENSOR_RING_MUL_TENSOR; RING_1; RING_MUL_LID]);;

let FINITE_ALGEBRA_BASE_CHANGE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ finite_algebra (r,t) k
        ==> finite_algebra (s,tensor_ring (r,s,t) (h,k))
                           (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_algebra] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  MP_TAC(ISPECL
   [`s:B ring`;
    `algebra_module (s:B ring,tensor_ring (r:A ring,s,t:C ring)
                                (h:A->B,k:A->C))
                    (tensor_ring_inl (r,s,t) (h,k))`;
    `base_change_module (r:A ring,s:B ring) h
                        (algebra_module (r,t:C ring) (k:A->C))`]
   FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_TENSOR_RING_INL;
               MODULE_BASE_CHANGE_MODULE;
               FINITELY_GENERATED_BASE_CHANGE_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  EXISTS_TAC `\z:(B#C->A)->bool. z` THEN
  ASM_SIMP_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING]);;

let FINITE_TYPE_ALGEBRA_BASE_CHANGE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ finite_type_algebra (r,t) k
        ==> finite_type_algebra (s,tensor_ring (r,s,t) (h,k))
                                (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)) /\
    ring_homomorphism(t,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `IMAGE (tensor_ring_inr (r:A ring,s:B ring,t:C ring)
                                     (h:A->B,k:A->C)) b` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  ABBREV_TAC
   `S = ring_carrier(subring_generated (tensor_ring (r,s,t) (h,k))
         (IMAGE (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
                (ring_carrier s) UNION
          IMAGE (tensor_ring_inr (r,s,t) (h,k)) b))` THEN
  SUBGOAL_THEN `(S:((B#C->A)->bool)->bool) subring_of tensor_ring (r,s,t) (h,k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s
         ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) x
             IN S) /\
    (!y. y IN b
         ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) y
             IN S)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_SIMP_TAC[IN_UNION; FUN_IN_IMAGE] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier t
        ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) y
            IN S`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`t:C ring`; `tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)`;
      `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)`;
      `S:((B#C->A)->bool)->bool`] SUBRING_OF_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`t:C ring`;
      `{y | y IN ring_carrier t /\
            tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) y
            IN S}`;
      `IMAGE (k:A->C) (ring_carrier r) UNION b`] SUBRING_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                       `c:A`] TENSOR_RING_INL_INR) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        X_GEN_TAC `y:C` THEN DISCH_TAC THEN ASM_SMT_TAC[SUBSET]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                TENSOR_RING_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Tensoring with a quotient: (s / j) (x) t ~= (s (x) t) / J, where J is the *)
(* ideal of s (x) t generated by inl(j), with (x mod j) (x) y |-> x (x) y    *)
(* mod J. Both maps come from the universal properties of the tensor ring    *)
(* and the quotient ring.                                                    *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_QUOTIENT_RING = prove
 (`!r s t (h:A->B) (k:A->C) j.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
        ring_ideal s j
        ==> ?f. ring_isomorphism
                 (tensor_ring (r,quotient_ring s j,t) (ring_coset s j o h,k),
                  quotient_ring (tensor_ring (r,s,t) (h,k))
                   (ideal_generated (tensor_ring (r,s,t) (h,k))
                     (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j))) f /\
                !x y. x IN ring_carrier s /\ y IN ring_carrier t
                      ==> f(module_tensor r
                             (algebra_module (r,quotient_ring s j)
                                             (ring_coset s j o h),
                              algebra_module (r,t) k)
                             (ring_coset s j x) y) =
                          ring_coset (tensor_ring (r,s,t) (h,k))
                           (ideal_generated (tensor_ring (r,s,t) (h,k))
                             (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j))
                           (module_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `J = ideal_generated (tensor_ring (r,s,t) (h:A->B,k:A->C))
                        (IMAGE (tensor_ring_inl (r,s,t) (h,k)) j)` THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inl (r,s,t) (h:A->B,k:A->C)) /\
    ring_homomorphism(t,tensor_ring (r,s,t) (h,k))
                     (tensor_ring_inr (r,s,t) (h:A->B,k:A->C)) /\
    ring_homomorphism(r,quotient_ring s j) (ring_coset s j o (h:A->B)) /\
    ring_homomorphism(s,quotient_ring s j) (ring_coset s (j:B->bool)) /\
    ring_ideal (tensor_ring (r,s,t) (h:A->B,k:A->C)) J /\
    ring_homomorphism(tensor_ring (r,s,t) (h:A->B,k:A->C),
                      quotient_ring (tensor_ring (r,s,t) (h,k)) J)
                     (ring_coset (tensor_ring (r,s,t) (h,k)) J)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INR];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (quotient_ring s j,
      tensor_ring (r,quotient_ring s j,t) (ring_coset s j o h,k))
     (tensor_ring_inl (r,quotient_ring s j,t)
                      (ring_coset s j o (h:A->B),k:A->C)) /\
    ring_homomorphism
     (t,tensor_ring (r,quotient_ring s j,t) (ring_coset s j o h,k))
     (tensor_ring_inr (r,quotient_ring s j,t)
                      (ring_coset s j o (h:A->B),k:A->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier s
         ==> ring_coset s j x IN ring_carrier(quotient_ring s (j:B->bool))) /\
    (!x. x IN ring_carrier s
         ==> tensor_ring_inl (r,s,t) (h:A->B,k:A->C) x IN
             ring_carrier(tensor_ring (r,s,t) (h,k))) /\
    (!y. y IN ring_carrier t
         ==> tensor_ring_inr (r,s,t) (h:A->B,k:A->C) y IN
             ring_carrier(tensor_ring (r,s,t) (h,k))) /\
    (!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s) /\
    (!x. x IN j ==> x IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_IDEAL_IMP_SUBSET;
                  SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J`;
    `j:B->bool`;
    `ring_coset (tensor_ring (r,s,t) (h:A->B,k:A->C)) J o
     tensor_ring_inl (r,s,t) (h,k)`] QUOTIENT_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
      EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE; SUBSET; FORALL_IN_IMAGE]];
    DISCH_THEN(X_CHOOSE_THEN `f1:(B->bool)->((B#C->A)->bool)->bool`
      (STRIP_ASSUME_TAC o REWRITE_RULE[o_THM]))] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring s (j:B->bool)`; `t:C ring`;
    `quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J`;
    `ring_coset s j o (h:A->B)`; `k:A->C`;
    `ring_coset (tensor_ring (r,s,t) (h:A->B,k:A->C)) J o
     tensor_ring_inl (r,s,t) (h,k) o h`;
    `f1:(B->bool)->((B#C->A)->bool)->bool`;
    `ring_coset (tensor_ring (r,s,t) (h:A->B,k:A->C)) J o
     tensor_ring_inr (r,s,t) (h,k)`]
   TENSOR_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC TENSOR_RING_INL_INR THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN
      `p:(((B->bool)#C->A)->bool)->((B#C->A)->bool)->bool`
      (STRIP_ASSUME_TAC o REWRITE_RULE[o_THM]))] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [algebra_homomorphism]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`;
    `tensor_ring (r,quotient_ring s j,t) (ring_coset s j o (h:A->B),k:A->C)`;
    `h:A->B`; `k:A->C`;
    `tensor_ring_inl (r,quotient_ring s j,t)
                     (ring_coset s j o (h:A->B),k:A->C) o
     ring_coset s j o h`;
    `tensor_ring_inl (r,quotient_ring s j,t)
                     (ring_coset s j o (h:A->B),k:A->C) o
     ring_coset s j`;
    `tensor_ring_inr (r,quotient_ring s j,t)
                     (ring_coset s j o (h:A->B),k:A->C)`]
   TENSOR_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `quotient_ring s (j:B->bool)` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`r:A ring`; `quotient_ring s (j:B->bool)`; `t:C ring`;
                     `ring_coset s j o (h:A->B)`; `k:A->C`; `a:A`]
                    TENSOR_RING_INL_INR) THEN
      ASM_REWRITE_TAC[o_THM]];
    DISCH_THEN(X_CHOOSE_THEN
      `p0:((B#C->A)->bool)->(((B->bool)#C->A)->bool)`
      (STRIP_ASSUME_TAC o REWRITE_RULE[o_THM]))] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [algebra_homomorphism]) THEN
  MP_TAC(ISPECL
   [`tensor_ring (r,s,t) (h:A->B,k:A->C)`;
    `tensor_ring (r,quotient_ring s j,t) (ring_coset s j o (h:A->B),k:A->C)`;
    `J:((B#C->A)->bool)->bool`;
    `p0:((B#C->A)->bool)->(((B->bool)#C->A)->bool)`]
   QUOTIENT_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "J" THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_coset s j (x:B) = ring_0(quotient_ring s j)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    DISCH_THEN(X_CHOOSE_THEN
      `q:(((B#C->A)->bool)->bool)->(((B->bool)#C->A)->bool)`
      STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `p:(((B->bool)#C->A)->bool)->((B#C->A)->bool)->bool` THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN CONJ_TAC THENL
   [EXISTS_TAC `q:(((B#C->A)->bool)->bool)->(((B->bool)#C->A)->bool)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `quotient_ring s (j:B->bool)`; `t:C ring`;
        `tensor_ring (r,quotient_ring s j,t)
                     (ring_coset s j o (h:A->B),k:A->C)`;
        `ring_coset s j o (h:A->B)`; `k:A->C`;
        `(q:(((B#C->A)->bool)->bool)->(((B->bool)#C->A)->bool)) o
         (p:(((B->bool)#C->A)->bool)->((B#C->A)->bool)->bool)`;
        `\z:((B->bool)#C->A)->bool. z`]
       RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
      ASM_REWRITE_TAC[o_THM; RING_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC];
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `t:C ring`;
        `quotient_ring (tensor_ring (r,s,t) (h:A->B,k:A->C)) J`;
        `h:A->B`; `k:A->C`;
        `(p:(((B->bool)#C->A)->bool)->((B#C->A)->bool)->bool) o
         (p0:((B#C->A)->bool)->(((B->bool)#C->A)->bool))`;
        `ring_coset (tensor_ring (r,s,t) (h:A->B,k:A->C)) J`]
       RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
      ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `tensor_ring (r,quotient_ring s j,t)
                                (ring_coset s j o (h:A->B),k:A->C)` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                   `x:B`; `y:C`] TENSOR_RING_MUL_INL_INR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Localization as base change: for an r-algebra h: r -> s and a             *)
(* multiplicative system S of r, (S^-1 r) (x) s ~= (h S)^-1 s, with          *)
(* (c/1) (x) x |-> (h(c) x)/1.                                               *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_LOCALIZATION = prove
 (`!r s (h:A->B) S.
        ring_homomorphism(r,s) h /\ ring_multsys r S
        ==> ?f. ring_isomorphism
                 (tensor_ring (r,ring_localization r S,s)
                              (ring_fractionate r S,h),
                  ring_localization s (IMAGE h S)) f /\
                !c x. c IN ring_carrier r /\ x IN ring_carrier s
                      ==> f(module_tensor r
                             (algebra_module (r,ring_localization r S)
                                             (ring_fractionate r S),
                              algebra_module (r,s) h)
                             (ring_fractionate r S c) x) =
                          ring_fractionate s (IMAGE h S) (ring_mul s (h c) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_multsys s (IMAGE (h:A->B) S)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MULTSYS_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,ring_localization r S)
                     (ring_fractionate r (S:A->bool)) /\
    ring_homomorphism(s,ring_localization s (IMAGE h S))
                     (ring_fractionate s (IMAGE (h:A->B) S)) /\
    ring_homomorphism
     (ring_localization r S,
      tensor_ring (r,ring_localization r S,s) (ring_fractionate r S,h))
     (tensor_ring_inl (r,ring_localization r S,s)
                      (ring_fractionate r (S:A->bool),h:A->B)) /\
    ring_homomorphism
     (s,tensor_ring (r,ring_localization r S,s) (ring_fractionate r S,h))
     (tensor_ring_inr (r,ring_localization r S,s)
                      (ring_fractionate r (S:A->bool),h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FRACTIONATE;
                 RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s) /\
    (!c. c IN S ==> c IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MULTSYS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `S:A->bool`; `ring_localization s (IMAGE (h:A->B) S)`;
    `ring_fractionate s (IMAGE (h:A->B) S) o h`]
   RING_LOCALIZATION_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_UNIT_FRACTIONATE THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    DISCH_THEN(X_CHOOSE_THEN `l:((A#A)->bool)->((B#B)->bool)`
      (STRIP_ASSUME_TAC o REWRITE_RULE[o_THM]))] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_localization r (S:A->bool)`; `s:B ring`;
    `ring_localization s (IMAGE (h:A->B) S)`;
    `ring_fractionate r (S:A->bool)`; `h:A->B`;
    `ring_fractionate s (IMAGE (h:A->B) S) o h`;
    `l:((A#A)->bool)->((B#B)->bool)`;
    `ring_fractionate s (IMAGE (h:A->B) S)`]
   TENSOR_RING_UNIVERSAL) THEN
  ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `p:((((A#A)->bool)#B->A)->bool)->((B#B)->bool)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`s:B ring`; `IMAGE (h:A->B) S`;
    `tensor_ring (r,ring_localization r S,s)
                 (ring_fractionate r (S:A->bool),h:A->B)`;
    `tensor_ring_inr (r,ring_localization r S,s)
                     (ring_fractionate r (S:A->bool),h:A->B)`]
   RING_LOCALIZATION_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ring_localization r (S:A->bool)`; `s:B ring`;
                   `ring_fractionate r (S:A->bool)`; `h:A->B`; `c:A`]
                  TENSOR_RING_INL_INR) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_localization r (S:A->bool)` THEN
    ASM_SIMP_TAC[RING_UNIT_FRACTIONATE];
    DISCH_THEN(X_CHOOSE_THEN
      `q:((B#B)->bool)->((((A#A)->bool)#B->A)->bool)` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `p:((((A#A)->bool)#B->A)->bool)->((B#B)->bool)` THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN CONJ_TAC THENL
   [EXISTS_TAC `q:((B#B)->bool)->((((A#A)->bool)#B->A)->bool)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `ring_localization r (S:A->bool)`; `s:B ring`;
        `tensor_ring (r,ring_localization r S,s)
                     (ring_fractionate r (S:A->bool),h:A->B)`;
        `ring_fractionate r (S:A->bool)`; `h:A->B`;
        `(q:((B#B)->bool)->((((A#A)->bool)#B->A)->bool)) o
         (p:((((A#A)->bool)#B->A)->bool)->((B#B)->bool))`;
        `\z:(((A#A)->bool)#B->A)->bool. z`]
       RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING) THEN
      ASM_REWRITE_TAC[o_THM; RING_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `ring_localization s (IMAGE (h:A->B) S)` THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`r:A ring`; `S:A->bool`;
          `tensor_ring (r,ring_localization r S,s)
                       (ring_fractionate r (S:A->bool),h:A->B)`;
          `(q:((B#B)->bool)->((((A#A)->bool)#B->A)->bool)) o
           (l:((A#A)->bool)->((B#B)->bool))`;
          `tensor_ring_inl (r,ring_localization r S,s)
                           (ring_fractionate r (S:A->bool),h:A->B)`]
         RING_LOCALIZATION_HOMOMORPHISM_UNIQUE) THEN
        ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
            EXISTS_TAC `ring_localization s (IMAGE (h:A->B) S)` THEN
            ASM_REWRITE_TAC[];
            REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
            CONV_TAC SYM_CONV THEN MATCH_MP_TAC TENSOR_RING_INL_INR THEN
            ASM_REWRITE_TAC[]];
          ASM_SIMP_TAC[]];
        ASM_SIMP_TAC[]];
      MP_TAC(ISPECL
       [`s:B ring`; `IMAGE (h:A->B) S`;
        `ring_localization s (IMAGE (h:A->B) S)`;
        `(p:((((A#A)->bool)#B->A)->bool)->((B#B)->bool)) o
         (q:((B#B)->bool)->((((A#A)->bool)#B->A)->bool))`;
        `\y:(B#B)->bool. y`]
       RING_LOCALIZATION_HOMOMORPHISM_UNIQUE) THEN
      ASM_REWRITE_TAC[o_THM; RING_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `tensor_ring (r,ring_localization r S,s)
                                (ring_fractionate r (S:A->bool),h:A->B)` THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_FRACTIONATE_IN_CARRIER] THEN
    CONV_TAC SYM_CONV THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Flat algebras: h: r -> s is flat when algebra_module (r,s) h is a flat    *)
(* r-module. The identity and localizations are flat, flatness is invariant  *)
(* under isomorphism of algebras, and base change along a flat algebra       *)
(* preserves monomorphisms.                                                  *)
(* ------------------------------------------------------------------------- *)

let flat_algebra = new_definition
 `flat_algebra (r:A ring,s:B ring) (h:A->B) <=>
        ring_homomorphism(r,s) h /\ flat_module r (algebra_module (r,s) h)`;;

let ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM = prove
 (`!r s t (h:A->B) (k:A->C) f.
        ring_homomorphism(r,s) h /\ algebra_isomorphism (r,s,t) (h,k) f
        ==> module_isomorphism r
             (algebra_module (r,s) h,algebra_module (r,t) k) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRA_HOMOMORPHISM_IMP_MODULE_HOMOMORPHISM THEN
    ASM_SIMP_TAC[ALGEBRA_ISOMORPHISM_IMP_HOMOMORPHISM];
    RULE_ASSUM_TAC(REWRITE_RULE[algebra_isomorphism; RING_ISOMORPHISM]) THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[]]);;

let FLAT_ALGEBRA_ID = prove
 (`!r:A ring. flat_algebra (r,r) (\x. x)`,
  GEN_TAC THEN REWRITE_TAC[flat_algebra; RING_HOMOMORPHISM_ID] THEN
  SUBGOAL_THEN `algebra_module (r:A ring,r) (\x. x) = ring_module r`
  SUBST1_TAC THENL
   [REWRITE_TAC[algebra_module; ring_module; ETA_AX];
    REWRITE_TAC[FLAT_MODULE_RING_MODULE]]);;

(* Polynomial rings are flat: r[X_s] is free over r                          *)
(* (MODULE_ISOMORPHISM_FREE_POLY_RING), so poly_const r makes it a flat      *)
(* r-algebra (FLAT_ALGEBRA_POLY_RING), and so is r[t]/(d) for d with unit    *)
(* leading coefficient (FLAT_ALGEBRA_QUOTIENT_POLY_RING).                    *)
let FLAT_ALGEBRA_POLY_RING = prove
 (`!(r:A ring) (s:V->bool). flat_algebra (r,poly_ring r s) (poly_const r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[flat_algebra; RING_HOMOMORPHISM_POLY_CONST] THEN
  MATCH_MP_TAC(INST_TYPE [`:(V->num)->A`,`:B`] FLAT_MODULE_ISOMORPHIC) THEN
  EXISTS_TAC `free_module (r:A ring) {m:V->num | monomial s m}` THEN
  SIMP_TAC[MODULE_FREE_MODULE; MODULE_ALGEBRA_MODULE;
           RING_HOMOMORPHISM_POLY_CONST; FLAT_MODULE_FREE_MODULE] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  EXISTS_TAC
   `\c:(V->num)->A. \m:V->num. if monomial s m then c m else ring_0 r` THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_FREE_POLY_RING]);;

let FLAT_ALGEBRA_QUOTIENT_POLY_RING = prove
 (`!(r:A ring) d.
     d IN ring_carrier(poly_ring r (:1)) /\
     ring_unit r (coeff (poly_deg r d) d)
     ==> flat_algebra
          (r,quotient_ring (poly_ring r (:1))
                           (ideal_generated (poly_ring r (:1)) {d}))
          (ring_coset (poly_ring r (:1))
                      (ideal_generated (poly_ring r (:1)) {d}) o
           poly_const r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[flat_algebra] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (:1)` THEN
    SIMP_TAC[RING_HOMOMORPHISM_POLY_CONST; RING_HOMOMORPHISM_RING_COSET;
             RING_IDEAL_IDEAL_GENERATED];
    DISCH_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:num->A`,`:B`] FLAT_MODULE_ISOMORPHIC) THEN
  EXISTS_TAC `free_module (r:A ring) {k | k < poly_deg r (d:(1->num)->A)}` THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ALGEBRA_MODULE;
               FLAT_MODULE_FREE_MODULE] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  MP_TAC(SPECL [`r:A ring`; `d:(1->num)->A`]
    MODULE_ISOMORPHISM_FREE_QUOTIENT_POLY_RING) THEN
  ASM_REWRITE_TAC[] THEN SMT_TAC[]);;

let FLAT_ALGEBRA_LOCALIZATION = prove
 (`!r (S:A->bool).
        ring_multsys r S
        ==> flat_algebra (r,ring_localization r S) (ring_fractionate r S)`,
  SIMP_TAC[flat_algebra; RING_HOMOMORPHISM_FRACTIONATE;
           FLAT_MODULE_LOCALIZATION]);;

let FLAT_ALGEBRA_ISOMORPHIC = prove
 (`!r s t (h:A->B) (k:A->C).
        flat_algebra (r,s) h /\ ring_homomorphism(r,t) k /\
        isomorphic_algebra (r,s,t) (h,k)
        ==> flat_algebra (r,t) k`,
  REWRITE_TAC[flat_algebra; isomorphic_algebra] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                       `algebra_module (r:A ring,t:C ring) k`]
                      FLAT_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  EXISTS_TAC `f:B->C` THEN
  MATCH_MP_TAC ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

let FLAT_ALGEBRA_TENSOR_MONOMORPHISM = prove
 (`!r s (h:A->B) (N':C group#(A->C->C)) (N:D group#(A->D->D)) u.
        flat_algebra (r,s) h /\ module r N' /\ module r N /\
        module_monomorphism r (N',N) u
        ==> module_monomorphism r
             (tensor_module r (algebra_module (r,s) h,N'),
              tensor_module r (algebra_module (r,s) h,N))
             (tensor_module_map r (algebra_module (r,s) h,N')
                                  (algebra_module (r,s) h,N) (\x. x) u)`,
  REWRITE_TAC[flat_algebra] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FLAT_MODULE_TENSOR_MONOMORPHISM_LEFT THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Finite and finite-type algebras are closed under tensor products.         *)
(* ------------------------------------------------------------------------- *)

let FINITE_ALGEBRA_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        finite_algebra (r,s) h /\ finite_algebra (r,t) k
        ==> finite_algebra (r,tensor_ring (r,s,t) (h,k))
                           (tensor_ring_inl (r,s,t) (h,k) o h)`,
  REWRITE_TAC[finite_algebra] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module (r,tensor_ring (r,s,t) (h,k))
                    (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                                     (h:A->B,k:A->C) o h)`;
    `tensor_module r (algebra_module (r:A ring,s:B ring) h,
                      algebra_module (r:A ring,t:C ring) k)`]
   FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_TENSOR_MODULE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
      MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
      EXISTS_TAC `\z:(B#C->A)->bool. z` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_ALGEBRA_MODULE_TENSOR_RING]];
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FINITELY_GENERATED_TENSOR_MODULE THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]]);;

let FINITE_TYPE_ALGEBRA_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        finite_type_algebra (r,s) h /\ finite_type_algebra (r,t) k
        ==> finite_type_algebra (r,tensor_ring (r,s,t) (h,k))
                                (tensor_ring_inl (r,s,t) (h,k) o h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:C->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)) /\
    ring_homomorphism(t,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)) b
    UNION IMAGE (tensor_ring_inr (r,s,t) (h,k)) c` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET] THEN
  ABBREV_TAC
   `S = ring_carrier(subring_generated (tensor_ring (r,s,t) (h,k))
         (IMAGE (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
                                 (h:A->B,k:A->C) o h)
                (ring_carrier r) UNION
          (IMAGE (tensor_ring_inl (r,s,t) (h,k)) b UNION
           IMAGE (tensor_ring_inr (r,s,t) (h,k)) c)))` THEN
  SUBGOAL_THEN `(S:((B#C->A)->bool)->bool) subring_of tensor_ring (r,s,t) (h,k)`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r
         ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
              (h a) IN S) /\
    (!x. x IN b
         ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) x
             IN S) /\
    (!y. y IN c
         ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) y
             IN S)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE; o_THM] THEN
    (CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]]) THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier s
        ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) x
            IN S`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_SUBSET THEN
    MAP_EVERY EXISTS_TAC
     [`tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)`;
      `IMAGE (h:A->B) (ring_carrier r) UNION b`] THEN
    ASM_REWRITE_TAC[IN_UNION; IN_IMAGE; ETA_AX] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier t
        ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) y
            IN S`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_SUBSET THEN
    MAP_EVERY EXISTS_TAC
     [`tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)`;
      `IMAGE (k:A->C) (ring_carrier r) UNION c`] THEN
    ASM_REWRITE_TAC[IN_UNION; IN_IMAGE; ETA_AX] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                   `x:A`] TENSOR_RING_INL_INR) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
                TENSOR_RING_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Symmetry: s (x) t ~= t (x) s as r-algebras, with x (x) y |-> y (x) x.     *)
(* ------------------------------------------------------------------------- *)

let TENSOR_RING_SYM = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> ?f. algebra_isomorphism
                 (r,tensor_ring (r,s,t) (h,k),tensor_ring (r,t,s) (k,h))
                 (tensor_ring_inl (r,s,t) (h,k) o h,
                  tensor_ring_inl (r,t,s) (k,h) o k) f /\
                !x y. x IN ring_carrier s /\ y IN ring_carrier t
                      ==> f(module_tensor r
                             (algebra_module (r,s) h,algebra_module (r,t) k)
                             x y) =
                          module_tensor r
                           (algebra_module (r,t) k,algebra_module (r,s) h)
                           y x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inl (r,s,t) (h:A->B,k:A->C)) /\
    ring_homomorphism(t,tensor_ring (r,s,t) (h,k))
      (tensor_ring_inr (r,s,t) (h:A->B,k:A->C)) /\
    ring_homomorphism(t,tensor_ring (r,t,s) (k,h))
      (tensor_ring_inl (r,t,s) (k:A->C,h:A->B)) /\
    ring_homomorphism(s,tensor_ring (r,t,s) (k,h))
      (tensor_ring_inr (r,t,s) (k:A->C,h:A->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:B ring`; `t:C ring`;
    `tensor_ring (r,t,s) (k:A->C,h:A->B)`; `h:A->B`; `k:A->C`;
    `tensor_ring_inl (r,t,s) (k:A->C,h:A->B) o k`;
    `tensor_ring_inr (r,t,s) (k:A->C,h:A->B)`;
    `tensor_ring_inl (r,t,s) (k:A->C,h:A->B)`] TENSOR_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TENSOR_RING_INL_INR THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `p:((B#C->A)->bool)->((C#B->A)->bool)`
      STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [algebra_homomorphism]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `t:C ring`; `s:B ring`;
    `tensor_ring (r,s,t) (h:A->B,k:A->C)`; `k:A->C`; `h:A->B`;
    `tensor_ring_inl (r,s,t) (h:A->B,k:A->C) o h`;
    `tensor_ring_inr (r,s,t) (h:A->B,k:A->C)`;
    `tensor_ring_inl (r,s,t) (h:A->B,k:A->C)`] TENSOR_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TENSOR_RING_INL_INR THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `q:((C#B->A)->bool)->((B#C->A)->bool)`
      STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [algebra_homomorphism]) THEN
  EXISTS_TAC `p:((B#C->A)->bool)->((C#B->A)->bool)` THEN
  REWRITE_TAC[algebra_isomorphism; ring_isomorphism; ring_isomorphisms;
              o_THM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `q:((C#B->A)->bool)->((B#C->A)->bool)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `t:C ring`;
        `tensor_ring (r,s,t) (h:A->B,k:A->C)`; `h:A->B`; `k:A->C`;
        `(q:((C#B->A)->bool)->((B#C->A)->bool)) o
         (p:((B#C->A)->bool)->((C#B->A)->bool))`;
        `\z:(B#C->A)->bool. z`] RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING);
      MP_TAC(ISPECL
       [`r:A ring`; `t:C ring`; `s:B ring`;
        `tensor_ring (r,t,s) (k:A->C,h:A->B)`; `k:A->C`; `h:A->B`;
        `(p:((B#C->A)->bool)->((C#B->A)->bool)) o
         (q:((C#B->A)->bool)->((B#C->A)->bool))`;
        `\z:(C#B->A)->bool. z`] RING_HOMOMORPHISMS_EQ_FROM_TENSOR_RING)] THEN
    ASM_SIMP_TAC[o_THM; RING_HOMOMORPHISM_ID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `tensor_ring (r,t,s) (k:A->C,h:A->B)`;
      EXISTS_TAC `tensor_ring (r,s,t) (h:A->B,k:A->C)`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TENSOR_RING_INL_INR THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `s:B ring`; `k:A->C`; `h:A->B`;
                   `y:C`; `x:B`] TENSOR_RING_MUL_INL_INR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Flatness is transitive and stable under base change. Both follow from the *)
(* cancellation isomorphism and FLAT_MODULE_EQ_TENSOR_MONOMORPHISM: the map  *)
(* tensored with a monomorphism is a composite of isomorphisms and a         *)
(* monomorphism already known to be injective. So a tensor product of flat   *)
(* algebras is flat (FLAT_ALGEBRA_TENSOR_RING).                              *)
(* ------------------------------------------------------------------------- *)

let FLAT_ALGEBRA_TRANS = prove
 (`!r s t (h:A->B) (k:B->C).
        flat_algebra (r,s) h /\ flat_algebra (s,t) k
        ==> flat_algebra (r,t) (k o h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [flat_algebra] o
    check (fun th ->
      concl th = `flat_algebra (r:A ring,s:B ring) (h:A->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [flat_algebra] o
    check (fun th ->
      concl th = `flat_algebra (s:B ring,t:C ring) (k:B->C)`)) THEN
  REWRITE_TAC[flat_algebra] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_module (r,t) ((k:B->C) o (h:A->B)) =
    (FST(algebra_module (s,t) k),\a. SND(algebra_module (s,t) k) (h a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[algebra_module; o_THM; FST; SND]; ALL_TAC] THEN
  SUBGOAL_THEN `module s (algebra_module (s:B ring,t:C ring) (k:B->C))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  ABBREV_TAC `P = algebra_module (s:B ring,t:C ring) (k:B->C)` THEN
  SUBGOAL_THEN `module r (FST P,\a. SND P ((h:A->B) a)) /\
                (!c x. c IN ring_carrier s /\ x IN group_carrier(FST P)
                       ==> SND (P:C group#(B->C->C)) c x IN
                           group_carrier(FST P)) /\
                (!x. x IN group_carrier(FST P)
                     ==> SND (P:C group#(B->C->C)) (ring_1 s) x = x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `FST(P:C group#(B->C->C))`; `SND(P:C group#(B->C->C))`]
                    MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC MODULE_SMUL_GEN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_1_SMUL_GEN THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM] THEN
  MAP_EVERY X_GEN_TAC
   [`N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `u:A->A`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':A group#(A->A->A)`; `N:A group#(A->A->A)`;
                 `(FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a))`;
                 `u:A->A`] MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:C group#(B->C->C)`;
                 `N':A group#(A->A->A)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`
   (X_CHOOSE_THEN `g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:C group#(B->C->C)`;
                 `N:A group#(A->A->A)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f2:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`
   (X_CHOOSE_THEN `g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `module_monomorphism s
     (base_change_module (r,s) (h:A->B) (N':A group#(A->A->A)),
      base_change_module (r,s) h (N:A group#(A->A->A)))
     (base_change_map (r,s) h (N',N) (u:A->A))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `FST(N':A group#(A->A->A))`; `SND(N':A group#(A->A->A))`;
                     `FST(N:A group#(A->A->A))`; `SND(N:A group#(A->A->A))`;
                     `u:A->A`] BASE_CHANGE_MAP) THEN
      ASM_REWRITE_TAC[PAIR] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `N':A group#(A->A->A)`; `N:A group#(A->A->A)`; `u:A->A`]
                    FLAT_ALGEBRA_TENSOR_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; BASE_CHANGE_MODULE;
                      base_change_map] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism s
     (tensor_module s (P,base_change_module (r,s) (h:A->B)
                          (N':A group#(A->A->A))),
      tensor_module s (P,base_change_module (r,s) h (N:A group#(A->A->A))))
     (tensor_module_map s
       (P:C group#(B->C->C),base_change_module (r,s) h N')
       (P,base_change_module (r,s) h N)
       (\x. x) (base_change_map (r,s) h (N',N) (u:A->A)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `t:C ring`; `k:B->C`;
                   `base_change_module (r,s) (h:A->B) (N':A group#(A->A->A))`;
                   `base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))`;
                   `base_change_map (r,s) (h:A->B) (N',N) (u:A->A)`]
                  FLAT_ALGEBRA_TENSOR_MONOMORPHISM) THEN
    ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism s
     (base_change_module (r,s) (h:A->B) (N':A group#(A->A->A)),
      base_change_module (r,s) h (N:A group#(A->A->A)))
     (base_change_map (r,s) h (N',N) (u:A->A)) /\
    (!c x. c IN ring_carrier s /\ x IN group_carrier(FST N')
           ==> base_change_map (r,s) h (N',N) u
                (module_tensor r (algebra_module (r,s) h,N') c x) =
               module_tensor r (algebra_module (r,s) h,N) c (u x))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `FST(N':A group#(A->A->A))`; `SND(N':A group#(A->A->A))`;
                   `FST(N:A group#(A->A->A))`; `SND(N:A group#(A->A->A))`;
                   `u:A->A`] BASE_CHANGE_MAP) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `P:C group#(B->C->C)`;
    `base_change_module (r,s) (h:A->B) (N':A group#(A->A->A))`;
    `P:C group#(B->C->C)`;
    `base_change_module (r,s) (h:A->B) (N:A group#(A->A->A))`;
    `\x:C. x`; `base_change_map (r,s) (h:A->B) (N',N) (u:A->A)`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a))`;
    `N':A group#(A->A->A)`;
    `(FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a))`;
    `N:A group#(A->A->A)`; `\z:C. z`; `u:A->A`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN REWRITE_TAC[FST] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
                       N':A group#(A->A->A)),
      (FST(tensor_module s (P,base_change_module (r,s) h N')),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N')) (h a)))
     (g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) /\
    module_homomorphism r
     ((FST(tensor_module s (P,base_change_module (r,s) h N')),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N')) (h a)),
      (FST(tensor_module s (P,base_change_module (r,s) h N)),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N)) (h a)))
     (tensor_module_map s (P,base_change_module (r,s) h N')
       (P,base_change_module (r,s) h (N:A group#(A->A->A)))
       (\x. x) (base_change_map (r,s) h (N',N) (u:A->A))) /\
    module_homomorphism r
     ((FST(tensor_module s (P,base_change_module (r,s) h N)),
       \a. SND(tensor_module s (P,base_change_module (r,s) h N)) (h a)),
      tensor_module r ((FST P,\a. SND P (h a)),N))
     (f2:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `s:B ring` THEN REWRITE_TAC[ETA_AX; PAIR] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_LEFT_TENSOR_MODULE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r
              ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
               N':A group#(A->A->A))))
        ==> tensor_module_map r ((FST P,\a. SND P (h a)),N')
             ((FST P,\a. SND P (h a)),N:A group#(A->A->A)) (\z. z) (u:A->A) z =
            (f2:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool))
             (tensor_module_map s (P,base_change_module (r,s) h N')
               (P,base_change_module (r,s) h N)
               (\x. x) (base_change_map (r,s) h (N',N) u)
               ((g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC `tensor_module r
                 ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
                  N:A group#(A->A->A))` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; ETA_AX] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `tensor_module r ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
                          N':A group#(A->A->A))`;
        `(FST(tensor_module s (P:C group#(B->C->C),
               base_change_module (r,s) (h:A->B) (N':A group#(A->A->A)))),
          \a. SND(tensor_module s (P,base_change_module (r,s) h N')) (h a))`;
        `(FST(tensor_module s (P:C group#(B->C->C),
               base_change_module (r,s) (h:A->B) (N:A group#(A->A->A)))),
          \a. SND(tensor_module s (P,base_change_module (r,s) h N)) (h a))`;
        `g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`;
        `tensor_module_map s
          (P:C group#(B->C->C),base_change_module (r,s) (h:A->B)
                                (N':A group#(A->A->A)))
          (P,base_change_module (r,s) h (N:A group#(A->A->A)))
          (\x. x) (base_change_map (r,s) h (N',N) (u:A->A))`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`;
        `tensor_module r ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
                          N':A group#(A->A->A))`;
        `(FST(tensor_module s (P:C group#(B->C->C),
               base_change_module (r,s) (h:A->B) (N:A group#(A->A->A)))),
          \a. SND(tensor_module s (P,base_change_module (r,s) h N)) (h a))`;
        `tensor_module r ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
                          N:A group#(A->A->A))`;
        `\z. tensor_module_map s
              (P:C group#(B->C->C),base_change_module (r,s) (h:A->B)
                                    (N':A group#(A->A->A)))
              (P,base_change_module (r,s) h (N:A group#(A->A->A)))
              (\x. x) (base_change_map (r,s) h (N',N) (u:A->A))
              ((g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) z)`;
        `f2:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `module_tensor r (algebra_module (r:A ring,s:B ring) (h:A->B),
                         N':A group#(A->A->A)) (ring_1 s) y IN
        group_carrier(FST(tensor_module r (algebra_module (r,s) h,N')))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`;
                       `algebra_module (r:A ring,s:B ring) (h:A->B)`;
                       `N':A group#(A->A->A)`] MODULE_TENSOR_BILINEAR_GEN) THEN
        ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE;
                     RING_ADDITIVE_GROUP; RING_1];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_1] THEN
      SUBGOAL_THEN `(u:A->A) y IN group_carrier(FST(N:A group#(A->A->A)))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP
          MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
          check (fun th -> rand(concl th) = `u:A->A`)) THEN
        REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[RING_1]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `v = tensor_module_map s
         (P:C group#(B->C->C),base_change_module (r,s) (h:A->B)
                               (N':A group#(A->A->A)))
         (P,base_change_module (r,s) h (N:A group#(A->A->A)))
         (\x. x) (base_change_map (r,s) h (N',N) (u:A->A))` THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`z1:(C#A->A)->bool`; `z2:(C#A->A)->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) z1 IN
    group_carrier(FST(tensor_module s (P:C group#(B->C->C),
                       base_change_module (r,s) (h:A->B)
                                          (N':A group#(A->A->A))))) /\
    g1 z2 IN group_carrier(FST(tensor_module s
                       (P,base_change_module (r,s) h N')))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        rand(concl th) =
        `g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                LEFT_TENSOR_MODULE; FST; SND] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(tensor_module s (P:C group#(B->C->C),
                 base_change_module (r,s) (h:A->B) (N':A group#(A->A->A)))))
        ==> (v:((C#((B#A->A)->bool)->B)->bool)->
               ((C#((B#A->A)->bool)->B)->bool)) y IN
            group_carrier(FST(tensor_module s
              (P,base_change_module (r,s) h (N:A group#(A->A->A)))))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th ->
        let c,args = strip_comb(concl th) in
        is_const c && fst(dest_const c) = "module_homomorphism" &&
        hd args = `s:B ring` &&
        last args = `v:((C#((B#A->A)->bool)->B)->bool)->
                       ((C#((B#A->A)->bool)->B)->bool)`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `tensor_module_map r ((FST P,\a. SND (P:C group#(B->C->C)) ((h:A->B) a)),
                          N':A group#(A->A->A))
     ((FST P,\a. SND P (h a)),N:A group#(A->A->A)) (\z. z) (u:A->A) z1 =
    tensor_module_map r ((FST P,\a. SND P (h a)),N')
     ((FST P,\a. SND P (h a)),N) (\z. z) u z2` THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `g2:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g1:((C#A->A)->bool)->((C#((B#A->A)->bool)->B)->bool)) z1 = g1 z2`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [MODULE_MONOMORPHISM_GEN] o check (fun th -> rand(concl th) =
        `v:((C#((B#A->A)->bool)->B)->bool)->
           ((C#((B#A->A)->bool)->B)->bool)`)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o AP_TERM
     `f1:((C#((B#A->A)->bool)->B)->bool)->((C#A->A)->bool)`) THEN
    ASM_SIMP_TAC[]]);;

let FLAT_ALGEBRA_BASE_CHANGE = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ flat_algebra (r,t) k
        ==> flat_algebra (s,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[flat_algebra] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  SUBGOAL_THEN `module r (algebra_module (r:A ring,t:C ring) (k:A->C)) /\
                module r (algebra_module (r:A ring,s:B ring) (h:A->B))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`s:B ring`;
    `base_change_module (r:A ring,s:B ring) (h:A->B)
                        (algebra_module (r,t:C ring) (k:A->C))`;
    `algebra_module (s,tensor_ring (r:A ring,s:B ring,t:C ring)
                                   (h:A->B,k:A->C))
                    (tensor_ring_inl (r,s,t) (h,k))`]
   FLAT_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_ALGEBRA_MODULE;
               RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_ALGEBRA_MODULE;
                 RING_HOMOMORPHISM_TENSOR_RING_INL] THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
    EXISTS_TAC `\z:(B#C->A)->bool. z` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING;
                 RING_HOMOMORPHISM_TENSOR_RING_INL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FLAT_MODULE_EQ_TENSOR_MONOMORPHISM;
               MODULE_BASE_CHANGE_MODULE] THEN
  MAP_EVERY X_GEN_TAC
   [`N':B group#(B->B->B)`; `N:B group#(B->B->B)`; `u:B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_MONOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `u:B->B`)) THEN
  ABBREV_TAC `MT = algebra_module (r:A ring,t:C ring) (k:A->C)` THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N':B group#(B->B->B)`;
                 `MT:C group#(A->C->C)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`
   (X_CHOOSE_THEN `g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N:B group#(B->B->B)`;
                 `MT:C group#(A->C->C)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f2:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`
   (X_CHOOSE_THEN `g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `module r (FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)) /\
    module r (FST N,\a. SND (N:B group#(B->B->B)) ((h:A->B) a)) /\
    module_homomorphism r
     ((FST N',\a. SND N' (h a)),(FST N,\a. SND N (h a))) (u:B->B)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `FST(N':B group#(B->B->B))`; `SND(N':B group#(B->B->B))`]
                    MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                     `FST(N:B group#(B->B->B))`; `SND(N:B group#(B->B->B))`]
                    MODULE_RESTRICT_SCALARS) THEN
      ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `s:B ring` THEN REWRITE_TAC[ETA_AX; PAIR] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_monomorphism r
     ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
      (FST N,\a. SND (N:B group#(B->B->B)) (h a))) (u:B->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN; FST]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `MT:C group#(A->C->C)`;
    `(FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a))`;
    `(FST N,\a. SND (N:B group#(B->B->B)) ((h:A->B) a))`;
    `u:B->B`] FLAT_MODULE_TENSOR_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a))`;
    `MT:C group#(A->C->C)`;
    `(FST N,\a. SND (N:B group#(B->B->B)) ((h:A->B) a))`;
    `MT:C group#(A->C->C)`; `u:B->B`; `\x:C. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:B ring`; `N':B group#(B->B->B)`;
    `base_change_module (r:A ring,s:B ring) (h:A->B) (MT:C group#(A->C->C))`;
    `N:B group#(B->B->B)`;
    `base_change_module (r:A ring,s:B ring) (h:A->B) (MT:C group#(A->C->C))`;
    `u:B->B`; `\x:(B#C->A)->bool. x`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID; MODULE_BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
                       MT:C group#(A->C->C)),
      (FST(tensor_module s (N',base_change_module (r,s) h MT)),
       \a. SND(tensor_module s (N',base_change_module (r,s) h MT)) (h a)))
     (g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)) /\
    module_homomorphism r
     ((FST(tensor_module s (N',base_change_module (r,s) h MT)),
       \a. SND(tensor_module s (N',base_change_module (r,s) h MT)) (h a)),
      (FST(tensor_module s (N:B group#(B->B->B),
                            base_change_module (r,s) h MT)),
       \a. SND(tensor_module s (N,base_change_module (r,s) h MT)) (h a)))
     (tensor_module_map s (N',base_change_module (r,s) h MT)
       (N,base_change_module (r,s) h MT) (u:B->B) (\x. x)) /\
    module_homomorphism r
     (tensor_module r ((FST N,\a. SND N (h a)),MT),
      (FST(tensor_module s (N,base_change_module (r,s) h MT)),
       \a. SND(tensor_module s (N,base_change_module (r,s) h MT)) (h a)))
     (g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `s:B ring` THEN REWRITE_TAC[ETA_AX; PAIR] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE THEN
      EXISTS_TAC `s:B ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m. m IN group_carrier(FST(MT:C group#(A->C->C)))
         ==> module_tensor r (algebra_module (r:A ring,s:B ring) (h:A->B),MT)
              (ring_1 s) m IN
             group_carrier(FST(tensor_module r (algebra_module (r,s) h,MT)))) /\
    (!p. p IN group_carrier(FST(N':B group#(B->B->B)))
         ==> (u:B->B) p IN group_carrier(FST(N:B group#(B->B->B))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) (h:A->B)`;
                     `MT:C group#(A->C->C)`] MODULE_TENSOR_BILINEAR_GEN) THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_1];
      FIRST_ASSUM(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> concl th =
          `module_homomorphism s (N':B group#(B->B->B),N) (u:B->B)`)) THEN
      SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(tensor_module r
              ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
               MT:C group#(A->C->C))))
        ==> tensor_module_map s (N',base_change_module (r,s) h MT)
             (N:B group#(B->B->B),base_change_module (r,s) h MT)
             (u:B->B) (\x. x)
             ((g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)) x) =
            (g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool))
             (tensor_module_map r ((FST N',\a. SND N' (h a)),MT)
               ((FST N,\a. SND N (h a)),MT) u (\x. x) x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC
     `(FST(tensor_module s (N:B group#(B->B->B),
            base_change_module (r,s) (h:A->B) (MT:C group#(A->C->C)))),
       \a. SND(tensor_module s (N,base_change_module (r,s) h MT)) (h a))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `s:B ring`; `h:A->B`;
        `FST(tensor_module s (N:B group#(B->B->B),
              base_change_module (r,s) (h:A->B) (MT:C group#(A->C->C))))`;
        `SND(tensor_module s (N:B group#(B->B->B),
              base_change_module (r,s) (h:A->B) (MT:C group#(A->C->C))))`]
       MODULE_RESTRICT_SCALARS) THEN
      ASM_SIMP_TAC[PAIR; MODULE_TENSOR_MODULE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `tensor_module r ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
                          MT:C group#(A->C->C))`;
        `(FST(tensor_module s (N':B group#(B->B->B),
               base_change_module (r,s) (h:A->B) (MT:C group#(A->C->C)))),
          \a. SND(tensor_module s (N',base_change_module (r,s) h MT)) (h a))`;
        `(FST(tensor_module s (N:B group#(B->B->B),
               base_change_module (r,s) (h:A->B) (MT:C group#(A->C->C)))),
          \a. SND(tensor_module s (N,base_change_module (r,s) h MT)) (h a))`;
        `g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`;
        `tensor_module_map s
          (N':B group#(B->B->B),base_change_module (r,s) (h:A->B)
                                 (MT:C group#(A->C->C)))
          (N:B group#(B->B->B),base_change_module (r,s) h MT)
          (u:B->B) (\x. x)`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `tensor_module r ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
                          MT:C group#(A->C->C))`;
        `tensor_module r ((FST N,\a. SND (N:B group#(B->B->B)) ((h:A->B) a)),
                          MT:C group#(A->C->C))`;
        `(FST(tensor_module s (N:B group#(B->B->B),
               base_change_module (r,s) (h:A->B) (MT:C group#(A->C->C)))),
          \a. SND(tensor_module s (N,base_change_module (r,s) h MT)) (h a))`;
        `tensor_module_map r
          ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
           MT:C group#(A->C->C))
          ((FST N,\a. SND (N:B group#(B->B->B)) (h a)),MT) (u:B->B) (\x. x)`;
        `g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`]
       MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = tensor_module_map s
         (N':B group#(B->B->B),base_change_module (r,s) (h:A->B)
                                (MT:C group#(A->C->C)))
         (N:B group#(B->B->B),base_change_module (r,s) h MT) (u:B->B)
         (\x. x)` THEN
  ABBREV_TAC
   `w' = tensor_module_map r
          ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
           MT:C group#(A->C->C))
          ((FST N,\a. SND (N:B group#(B->B->B)) (h a)),MT) (u:B->B)
          (\x. x)` THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s
                (N':B group#(B->B->B),base_change_module (r,s) (h:A->B)
                                       (MT:C group#(A->C->C)))))
        ==> (f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z IN
            group_carrier(FST(tensor_module r
              ((FST N',\a. SND N' (h a)),MT)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        rand(concl th) =
        `f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`)) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                LEFT_TENSOR_MODULE; FST; SND] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(tensor_module r
              ((FST N',\a. SND (N':B group#(B->B->B)) ((h:A->B) a)),
               MT:C group#(A->C->C))))
        ==> (w':((B#C->A)->bool)->((B#C->A)->bool)) y IN
            group_carrier(FST(tensor_module r
              ((FST N,\a. SND (N:B group#(B->B->B)) (h a)),MT)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th ->
        let c,args = strip_comb(concl th) in
        is_const c && fst(dest_const c) = "module_homomorphism" &&
        last args = `w':((B#C->A)->bool)->((B#C->A)->bool)`)) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s
                (N':B group#(B->B->B),base_change_module (r,s) (h:A->B)
                                       (MT:C group#(A->C->C)))))
        ==> (w:((B#((B#C->A)->bool)->B)->bool)->
               ((B#((B#C->A)->bool)->B)->bool)) z =
            (g2:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool))
             ((w':((B#C->A)->bool)->((B#C->A)->bool))
               ((f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(B#((B#C->A)->bool)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `z = (g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool))
           ((f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z1:(B#((B#C->A)->bool)->B)->bool`;
                       `z2:(B#((B#C->A)->bool)->B)->bool`] THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `(w:((B#((B#C->A)->bool)->B)->bool)->((B#((B#C->A)->bool)->B)->bool)) z1 =
    w z2` THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `f2:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)`) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f1:((B#((B#C->A)->bool)->B)->bool)->((B#C->A)->bool)) z1 = f1 z2`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [MODULE_MONOMORPHISM_GEN] o check (fun th -> rand(concl th) =
        `w':((B#C->A)->bool)->((B#C->A)->bool)`)) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o AP_TERM
     `g1:((B#C->A)->bool)->((B#((B#C->A)->bool)->B)->bool)`) THEN
    ASM_SIMP_TAC[]]);;

(* Flatness of r[X_s]/(F) for F monic up to a unit in one variable. Let R' = *)
(* r[X_(s - {v})] and let d in R'[t] have a unit leading coefficient.        *)
(* Evaluating t at X_v, with R' included in r[X_s]                           *)
(* (POLY_RING_HOMOMORPHISM_I), gives a polynomial F, and r[X_s]/(F) is flat  *)
(* over r (FLAT_ALGEBRA_QUOTIENT_POLY_RING_EVAL): it is isomorphic as an     *)
(* r-algebra to R'[t]/(d), which is flat over R'                             *)
(* (FLAT_ALGEBRA_QUOTIENT_POLY_RING), which is flat over r                   *)
(* (FLAT_ALGEBRA_POLY_RING, FLAT_ALGEBRA_TRANS).                             *)
let FLAT_ALGEBRA_QUOTIENT_POLY_RING_EVAL = prove
 (`!(r:A ring) (s:V->bool) v d.
     v IN s /\
     d IN ring_carrier(poly_ring (poly_ring r (s DELETE v)) (:1)) /\
     ring_unit (poly_ring r (s DELETE v))
               (coeff (poly_deg (poly_ring r (s DELETE v)) d) d)
     ==> flat_algebra
          (r,quotient_ring (poly_ring r s)
              (ideal_generated (poly_ring r s)
                {poly_extend (poly_ring r (s DELETE v),poly_ring r s)
                             (\x. x) (\i. poly_var r v) d}))
          (ring_coset (poly_ring r s)
              (ideal_generated (poly_ring r s)
                {poly_extend (poly_ring r (s DELETE v),poly_ring r s)
                             (\x. x) (\i. poly_var r v) d}) o
           poly_const r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_DEF] (ISPECL [`r:A ring`; `(s:V->bool) DELETE v`;
                                     `s:V->bool`] POLY_RING_HOMOMORPHISM_I))
                                        THEN
  ANTS_TAC THENL [SET_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) ((s:V->bool) DELETE v)`;
                 `poly_ring (r:A ring) (s:V->bool)`; `(:1)`;
                 `\x:(V->num)->A. x`; `\i:1. poly_var (r:A ring) (v:V)`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[POLY_VAR]; DISCH_TAC] THEN
  ABBREV_TAC `R = poly_ring (r:A ring) ((s:V->bool) DELETE v)` THEN
  ABBREV_TAC `P = poly_ring (r:A ring) (s:V->bool)` THEN
  ABBREV_TAC `TT = poly_ring (R:((V->num)->A) ring) (:1)` THEN
  ABBREV_TAC `ev = poly_extend (R:((V->num)->A) ring,P) (\x:(V->num)->A. x)
                     (\i:1. poly_var (r:A ring) (v:V))` THEN
  ABBREV_TAC `ff = (ev:((1->num)->(V->num)->A)->(V->num)->A) d` THEN
  ABBREV_TAC `jj = ideal_generated (P:((V->num)->A) ring) {ff}` THEN
  ABBREV_TAC `jd = ideal_generated (TT:((1->num)->(V->num)->A) ring) {d}` THEN
  SUBGOAL_THEN `ring_ideal (P:((V->num)->A) ring) jj /\
                ring_ideal (TT:((1->num)->(V->num)->A) ring) jd`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["jj"; "jd"] THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET o
    check (fun th -> rand(concl th) = `jj:((V->num)->A)->bool`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_RING_COSET o
    check (fun th -> rand(concl th) = `jd:((1->num)->(V->num)->A)->bool`)) THEN
  SUBGOAL_THEN `(ff:(V->num)->A) IN ring_carrier P` ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`TT:((1->num)->(V->num)->A) ring`;
                 `quotient_ring (P:((V->num)->A) ring) jj`;
                 `jd:((1->num)->(V->num)->A)->bool`;
                 `ring_coset (P:((V->num)->A) ring) jj o
                  (ev:((1->num)->(V->num)->A)->(V->num)->A)`]
    QUOTIENT_RING_UNIVERSAL_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `P:((V->num)->A) ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`x:(1->num)->(V->num)->A`; `y:(1->num)->(V->num)->A`] THEN
    STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(ev:((1->num)->(V->num)->A)->(V->num)->A) x IN
                  ring_carrier P /\ ev y IN ring_carrier P`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `ring_coset (TT:((1->num)->(V->num)->A) ring) jd x =
                 ring_coset TT jd y` THEN
    ASM_SIMP_TAC[RING_COSET_EQ] THEN
    SUBGOAL_THEN
     `jd = {z | ring_divides (TT:((1->num)->(V->num)->A) ring) d z} /\
      jj = {z | ring_divides (P:((V->num)->A) ring) ff z}`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MAP_EVERY EXPAND_TAC ["jd"; "jj"] THEN
      MATCH_MP_TAC IDEAL_GENERATED_SING THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(1->num)->(V->num)->A` STRIP_ASSUME_TAC o
      last o CONJUNCTS) THEN
    ASM_SIMP_TAC[RING_SUB] THEN
    EXISTS_TAC `(ev:((1->num)->(V->num)->A)->(V->num)->A) q` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th);
                                        MATCH_MP RING_HOMOMORPHISM_MUL th]) o
      check (fun th -> rand(concl th) =
                       `ev:((1->num)->(V->num)->A)->(V->num)->A`));
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `fb:(((1->num)->(V->num)->A)->bool)->((V->num)->A)->bool`
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,(R:((V->num)->A) ring)) (poly_const
      r)` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R:((V->num)->A) ring,
                     (TT:((1->num)->(V->num)->A) ring)) (poly_const R)`
  ASSUME_TAC THENL
   [EXPAND_TAC "TT" THEN REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r:A ring,quotient_ring TT jd)
     ((ring_coset (TT:((1->num)->(V->num)->A) ring) jd o
       poly_const (R:((V->num)->A) ring)) o poly_const r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `R:((V->num)->A) ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `TT:((1->num)->(V->num)->A) ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `gg = poly_extend
          (r:A ring,quotient_ring (TT:((1->num)->(V->num)->A) ring) jd)
          ((ring_coset TT jd o poly_const (R:((V->num)->A) ring)) o
           poly_const r)
          (\w:V. if w = v then ring_coset TT jd (poly_var R one)
                 else ring_coset TT jd (poly_const R (poly_var r w)))` THEN
  SUBGOAL_THEN
   `!w:V. w IN s
          ==> (if w = v
               then ring_coset (TT:((1->num)->(V->num)->A) ring) jd
                      (poly_var (R:((V->num)->A) ring) one)
               else ring_coset TT jd (poly_const R (poly_var (r:A ring) w)))
              IN ring_carrier(quotient_ring TT jd)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:V` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `TT:((1->num)->(V->num)->A) ring` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["TT"; "R"] THEN
    REWRITE_TAC[POLY_VAR; POLY_CONST; IN_UNIV; IN_DELETE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`;
    `s:V->bool`;
    `(ring_coset (TT:((1->num)->(V->num)->A) ring) jd o
      poly_const (R:((V->num)->A) ring)) o poly_const (r:A ring)`;
    `\w:V. if w = v then ring_coset (TT:((1->num)->(V->num)->A) ring) jd
                           (poly_var (R:((V->num)->A) ring) one)
           else ring_coset TT jd (poly_const R (poly_var (r:A ring) w))`]
    RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier R
        ==> (gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) c =
            ring_coset (TT:((1->num)->(V->num)->A) ring) jd
                       (poly_const (R:((V->num)->A) ring) c)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(V->num)->A` THEN DISCH_TAC THEN EXPAND_TAC "gg" THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM o_THM] THEN
    MATCH_MP_TAC POLY_EXTEND_UNIQUE THEN
    EXISTS_TAC `(s:V->bool) DELETE v` THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `TT:((1->num)->(V->num)->A) ring` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[IN_DELETE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) (poly_var r v) =
    ring_coset (TT:((1->num)->(V->num)->A) ring) jd
               (poly_var (R:((V->num)->A) ring) one)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`;
      `(ring_coset (TT:((1->num)->(V->num)->A) ring) jd o
        poly_const (R:((V->num)->A) ring)) o poly_const (r:A ring)`;
      `\w:V. if w = v then ring_coset (TT:((1->num)->(V->num)->A) ring) jd
                             (poly_var (R:((V->num)->A) ring) one)
             else ring_coset TT jd (poly_const R (poly_var (r:A ring) w))`;
      `v:V`] POLY_EXTEND_VAR) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `TT:((1->num)->(V->num)->A) ring` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "TT" THEN REWRITE_TAC[POLY_VAR; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier TT
        ==> (gg:((V->num)->A)->((1->num)->(V->num)->A)->bool)
             ((ev:((1->num)->(V->num)->A)->(V->num)->A) x) =
            ring_coset (TT:((1->num)->(V->num)->A) ring) jd x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:(1->num)->(V->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(R:((V->num)->A) ring,quotient_ring TT jd)
        (ring_coset (TT:((1->num)->(V->num)->A) ring) jd o poly_const R) /\
      ring_homomorphism(TT,quotient_ring TT jd)
        ((gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) o
         (ev:((1->num)->(V->num)->A)->(V->num)->A))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
       [EXISTS_TAC `TT:((1->num)->(V->num)->A) ring`;
        EXISTS_TAC `P:((V->num)->A) ring`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:((V->num)->A) ring`;
      `quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`; `(:1)`;
      `ring_coset (TT:((1->num)->(V->num)->A) ring) jd o
       poly_const (R:((V->num)->A) ring)`;
      `\i:1. ring_coset (TT:((1->num)->(V->num)->A) ring) jd
                        (poly_var (R:((V->num)->A) ring) i)`;
      `ring_coset (TT:((1->num)->(V->num)->A) ring) jd`;
      `x:(1->num)->(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
    MP_TAC(ISPECL
     [`R:((V->num)->A) ring`;
      `quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`; `(:1)`;
      `ring_coset (TT:((1->num)->(V->num)->A) ring) jd o
       poly_const (R:((V->num)->A) ring)`;
      `\i:1. ring_coset (TT:((1->num)->(V->num)->A) ring) jd
                        (poly_var (R:((V->num)->A) ring) i)`;
      `(gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) o
       (ev:((1->num)->(V->num)->A)->(V->num)->A)`;
      `x:(1->num)->(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
    ASM_REWRITE_TAC[o_THM; IN_UNIV] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `c:(V->num)->A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`R:((V->num)->A) ring`; `P:((V->num)->A) ring`;
          `\x:(V->num)->A. x`; `\i:1. poly_var (r:A ring) (v:V)`;
          `c:(V->num)->A`] POLY_EXTEND_CONST) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `i:1` THEN
        MP_TAC(ISPECL
         [`R:((V->num)->A) ring`; `P:((V->num)->A) ring`;
          `\x:(V->num)->A. x`; `\i:1. poly_var (r:A ring) (v:V)`;
          `i:1`] POLY_EXTEND_VAR) THEN
        ASM_REWRITE_TAC[] THEN
        ANTS_TAC THENL [EXPAND_TAC "P" THEN ASM_REWRITE_TAC[POLY_VAR];
                        DISCH_THEN SUBST1_TAC] THEN
        ONCE_REWRITE_TAC[one] THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) ff =
    ring_0(quotient_ring (TT:((1->num)->(V->num)->A) ring) jd)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      C MP (ASSUME `(d:(1->num)->(V->num)->A) IN ring_carrier TT`) o
      SPEC `d:(1->num)->(V->num)->A`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
    EXPAND_TAC "jd" THEN REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`P:((V->num)->A) ring`;
    `quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`;
    `jj:((V->num)->A)->bool`;
    `gg:((V->num)->A)->((1->num)->(V->num)->A)->bool`]
    QUOTIENT_RING_UNIVERSAL_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:(V->num)->A`; `y:(V->num)->A`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `ring_coset (P:((V->num)->A) ring) jj x = ring_coset P jj y` THEN
    ASM_SIMP_TAC[RING_COSET_EQ] THEN
    SUBGOAL_THEN `jj = {z | ring_divides (P:((V->num)->A) ring) ff z}`
    SUBST1_TAC THENL
     [EXPAND_TAC "jj" THEN MATCH_MP_TAC IDEAL_GENERATED_SING THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:(V->num)->A` STRIP_ASSUME_TAC o
      last o CONJUNCTS) THEN
    SUBGOAL_THEN
     `(gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) x IN
      ring_carrier(quotient_ring (TT:((1->num)->(V->num)->A) ring) jd) /\
      gg y IN ring_carrier(quotient_ring TT jd) /\
      gg q IN ring_carrier(quotient_ring TT jd)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`;
      `(gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) x`;
      `(gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) y`]
      RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th);
                                        MATCH_MP RING_HOMOMORPHISM_MUL th]) o
      check (fun th -> rand(concl th) =
               `gg:((V->num)->A)->((1->num)->(V->num)->A)->bool`)) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    DISCH_THEN(X_CHOOSE_THEN
     `gb:(((V->num)->A)->bool)->((1->num)->(V->num)->A)->bool`
     STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (fb:(((1->num)->(V->num)->A)->bool)->((V->num)->A)->bool)
             (ring_coset (TT:((1->num)->(V->num)->A) ring) jd
               (poly_const (R:((V->num)->A) ring) (poly_const r a))) =
            ring_coset (P:((V->num)->A) ring) jj (poly_const r a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_const r (a:A) IN ring_carrier (R:((V->num)->A) ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN `poly_const (R:((V->num)->A) ring) (poly_const r (a:A)) IN
                  ring_carrier (TT:((1->num)->(V->num)->A) ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "TT" THEN ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`R:((V->num)->A) ring`; `P:((V->num)->A) ring`;
      `\x:(V->num)->A. x`; `\i:1. poly_var (r:A ring) (v:V)`;
      `poly_const r (a:A):(V->num)->A`] POLY_EXTEND_CONST) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier P
        ==> (fb:(((1->num)->(V->num)->A)->bool)->((V->num)->A)->bool)
             ((gg:((V->num)->A)->((1->num)->(V->num)->A)->bool) p) =
            ring_coset (P:((V->num)->A) ring) jj p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:(V->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(P:((V->num)->A) ring,quotient_ring P jj)
       ((fb:(((1->num)->(V->num)->A)->bool)->((V->num)->A)->bool) o
        (gg:((V->num)->A)->((1->num)->(V->num)->A)->bool)) /\
      ring_homomorphism(r:A ring,quotient_ring P jj)
       (ring_coset P jj o poly_const r)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THENL
       [EXISTS_TAC `quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`;
        EXISTS_TAC `P:((V->num)->A) ring`] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "P" THEN
      REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring (P:((V->num)->A) ring) jj`; `s:V->bool`;
      `ring_coset (P:((V->num)->A) ring) jj o poly_const (r:A ring)`;
      `\w:V. ring_coset (P:((V->num)->A) ring) jj (poly_var (r:A ring) w)`;
      `ring_coset (P:((V->num)->A) ring) jj`; `p:(V->num)->A`]
      POLY_EXTEND_UNIQUE) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring (P:((V->num)->A) ring) jj`; `s:V->bool`;
      `ring_coset (P:((V->num)->A) ring) jj o poly_const (r:A ring)`;
      `\w:V. ring_coset (P:((V->num)->A) ring) jj (poly_var (r:A ring) w)`;
      `(fb:(((1->num)->(V->num)->A)->bool)->((V->num)->A)->bool) o
       (gg:((V->num)->A)->((1->num)->(V->num)->A)->bool)`;
      `p:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`;
        `(ring_coset (TT:((1->num)->(V->num)->A) ring) jd o
          poly_const (R:((V->num)->A) ring)) o poly_const (r:A ring)`;
        `\w:V. if w = v then ring_coset (TT:((1->num)->(V->num)->A) ring) jd
                               (poly_var (R:((V->num)->A) ring) one)
               else ring_coset TT jd (poly_const R (poly_var (r:A ring) w))`;
        `a:A`] POLY_EXTEND_CONST) THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    X_GEN_TAC `w:V` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`;
      `(ring_coset (TT:((1->num)->(V->num)->A) ring) jd o
        poly_const (R:((V->num)->A) ring)) o poly_const (r:A ring)`;
      `\w:V. if w = v then ring_coset (TT:((1->num)->(V->num)->A) ring) jd
                             (poly_var (R:((V->num)->A) ring) one)
             else ring_coset TT jd (poly_const R (poly_var (r:A ring) w))`;
      `w:V`] POLY_EXTEND_VAR) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `poly_var (R:((V->num)->A) ring) one IN
                    ring_carrier (TT:((1->num)->(V->num)->A) ring)`
      ASSUME_TAC THENL
       [EXPAND_TAC "TT" THEN REWRITE_TAC[POLY_VAR; IN_UNIV]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`R:((V->num)->A) ring`; `P:((V->num)->A) ring`;
        `\x:(V->num)->A. x`; `\i:1. poly_var (r:A ring) (v:V)`;
        `one`] POLY_EXTEND_VAR) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [EXPAND_TAC "P" THEN REWRITE_TAC[POLY_VAR] THEN ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      SUBGOAL_THEN `poly_var r (w:V) IN ring_carrier (R:((V->num)->A) ring)`
      ASSUME_TAC THENL
       [EXPAND_TAC "R" THEN REWRITE_TAC[POLY_VAR; IN_DELETE] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `poly_const (R:((V->num)->A) ring) (poly_var r (w:V)) IN
                    ring_carrier (TT:((1->num)->(V->num)->A) ring)`
      ASSUME_TAC THENL
       [EXPAND_TAC "TT" THEN ASM_REWRITE_TAC[POLY_CONST]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL
       [`R:((V->num)->A) ring`; `P:((V->num)->A) ring`;
        `\x:(V->num)->A. x`; `\i:1. poly_var (r:A ring) (v:V)`;
        `poly_var r (w:V):(V->num)->A`] POLY_EXTEND_CONST) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism
     (quotient_ring (TT:((1->num)->(V->num)->A) ring) jd,
      quotient_ring (P:((V->num)->A) ring) jj)
     (fb:(((1->num)->(V->num)->A)->bool)->((V->num)->A)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC `gb:(((V->num)->A)->bool)->((1->num)->(V->num)->A)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:(1->num)->(V->num)->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ev:((1->num)->(V->num)->A)->(V->num)->A) x IN
                  ring_carrier P` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:((1->num)->(V->num)->A)->bool`,`:B`]
    FLAT_ALGEBRA_ISOMORPHIC) THEN
  MAP_EVERY EXISTS_TAC
   [`quotient_ring (TT:((1->num)->(V->num)->A) ring) jd`;
    `(ring_coset (TT:((1->num)->(V->num)->A) ring) jd o
      poly_const (R:((V->num)->A) ring)) o poly_const (r:A ring)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FLAT_ALGEBRA_TRANS THEN
    EXISTS_TAC `R:((V->num)->A) ring` THEN CONJ_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[FLAT_ALGEBRA_POLY_RING];
      MAP_EVERY EXPAND_TAC ["jd"; "TT"] THEN
      MATCH_MP_TAC FLAT_ALGEBRA_QUOTIENT_POLY_RING THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `P:((V->num)->A) ring` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
    EXISTS_TAC
     `fb:(((1->num)->(V->num)->A)->bool)->((V->num)->A)->bool` THEN
    ASM_SIMP_TAC[o_THM]]);;

let FLAT_ALGEBRA_TENSOR_RING = prove
 (`!r s t (h:A->B) (k:A->C).
        flat_algebra (r,s) h /\ flat_algebra (r,t) k
        ==> flat_algebra (r,tensor_ring (r,s,t) (h,k))
                         (tensor_ring_inl (r,s,t) (h,k) o h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FLAT_ALGEBRA_TRANS THEN
  EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FLAT_ALGEBRA_BASE_CHANGE THEN
  ASM_MESON_TAC[flat_algebra]);;

(* ------------------------------------------------------------------------- *)
(* Base change on the right. FINITE_ALGEBRA_BASE_CHANGE and                  *)
(* FLAT_ALGEBRA_BASE_CHANGE change the base of the right factor t along h: r *)
(* -> s, giving the s-algebra s (x)_r t through inl. Here the new base w is  *)
(* the right factor of s (x)_r w, which is a w-algebra through inr; the swap *)
(* (ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM) transfers finiteness and flatness,   *)
(* and as a w-module s (x)_r w is the base change of s                       *)
(* (ISOMORPHIC_MODULE_BASE_CHANGE_TENSOR_RING_RIGHT). Finiteness is          *)
(* invariant under isomorphism of algebras (FINITE_ALGEBRA_ISOMORPHIC).      *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM = prove
 (`!r s t (h:A->B) (k:A->C).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k
        ==> isomorphic_algebra
             (t,tensor_ring (r,t,s) (k,h),tensor_ring (r,s,t) (h,k))
             (tensor_ring_inl (r,t,s) (k,h),tensor_ring_inr (r,s,t) (h,k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:C ring`; `s:B ring`; `k:A->C`; `h:A->B`]
    TENSOR_RING_SYM) THEN
  ASM_REWRITE_TAC[isomorphic_algebra; algebra_isomorphism] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:((C#B->A)->bool)->(B#C->A)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:C` THEN DISCH_TAC THEN
  REWRITE_TAC[tensor_ring_inl; tensor_ring_inr] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1]);;

let FINITE_ALGEBRA_ISOMORPHIC = prove
 (`!r s t (h:A->B) (k:A->C).
        finite_algebra (r,s) h /\ ring_homomorphism(r,t) k /\
        isomorphic_algebra (r,s,t) (h,k)
        ==> finite_algebra (r,t) k`,
  REWRITE_TAC[finite_algebra; isomorphic_algebra] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) h`;
                 `algebra_module (r:A ring,t:C ring) k`]
                FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  EXISTS_TAC `f:B->C` THEN
  MATCH_MP_TAC ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM THEN
  ASM_REWRITE_TAC[]);;

let FINITE_ALGEBRA_BASE_CHANGE_RIGHT = prove
 (`!r s w (h:A->B) (u:A->D).
        finite_algebra (r,s) h /\ ring_homomorphism(r,w) u
        ==> finite_algebra (w,tensor_ring (r,s,w) (h,u))
                           (tensor_ring_inr (r,s,w) (h,u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra]) THEN
  MATCH_MP_TAC(ISPECL
   [`w:D ring`; `tensor_ring (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inl (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`]
   FINITE_ALGEBRA_ISOMORPHIC) THEN
  ASM_SIMP_TAC[FINITE_ALGEBRA_BASE_CHANGE; RING_HOMOMORPHISM_TENSOR_RING_INR;
               ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM]);;

let FLAT_ALGEBRA_BASE_CHANGE_RIGHT = prove
 (`!r s w (h:A->B) (u:A->D).
        flat_algebra (r,s) h /\ ring_homomorphism(r,w) u
        ==> flat_algebra (w,tensor_ring (r,s,w) (h,u))
                         (tensor_ring_inr (r,s,w) (h,u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [flat_algebra]) THEN
  MATCH_MP_TAC(ISPECL
   [`w:D ring`; `tensor_ring (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring (r:A ring,s:B ring,w:D ring) (h,u)`;
    `tensor_ring_inl (r:A ring,w:D ring,s:B ring) (u,h)`;
    `tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u)`]
   FLAT_ALGEBRA_ISOMORPHIC) THEN
  ASM_SIMP_TAC[FLAT_ALGEBRA_BASE_CHANGE; RING_HOMOMORPHISM_TENSOR_RING_INR;
               ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM]);;

let ISOMORPHIC_MODULE_BASE_CHANGE_TENSOR_RING_RIGHT = prove
 (`!r s w (h:A->B) (u:A->D).
        ring_homomorphism(r,s) h /\ ring_homomorphism(r,w) u
        ==> isomorphic_module w
             (algebra_module (w,tensor_ring (r,s,w) (h,u))
                             (tensor_ring_inr (r,s,w) (h,u)),
              base_change_module (r,w) u (algebra_module (r,s) h))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`w:D ring`;
    `algebra_module (w,tensor_ring (r,s,w) (h,u))
                    (tensor_ring_inr (r:A ring,s:B ring,w:D ring) (h,u))`;
    `algebra_module (w,tensor_ring (r,w,s) (u,h))
                    (tensor_ring_inl (r:A ring,w:D ring,s:B ring) (u,h))`;
    `base_change_module (r,w:D ring) (u:A->D)
     (algebra_module (r:A ring,s:B ring) h)`]
   ISOMORPHIC_MODULE_TRANS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_HOMOMORPHISM_TENSOR_RING_INR] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `w:D ring`; `h:A->B`; `u:A->D`]
      ISOMORPHIC_ALGEBRA_TENSOR_RING_SYM) THEN
    ASM_REWRITE_TAC[isomorphic_algebra] THEN
    DISCH_THEN(X_CHOOSE_TAC `f:((D#B->A)->bool)->(B#D->A)->bool`) THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN EXISTS_TAC
     `f:((D#B->A)->bool)->(B#D->A)->bool` THEN
    MATCH_MP_TAC ALGEBRA_ISOMORPHISM_IMP_MODULE_ISOMORPHISM THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL];
    MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN EXISTS_TAC
     `\z:(D#B->A)->bool. z` THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_BASE_CHANGE_TENSOR_RING]]);;

(* ------------------------------------------------------------------------- *)
(* An r-algebra is of finite type iff it is an epimorphic image of a         *)
(* polynomial ring over r in finitely many variables, compatibly with the    *)
(* structure maps, iff it is isomorphic as an r-algebra to a quotient of     *)
(* such a polynomial ring.                                                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_TYPE_ALGEBRA_POLY_EPIMORPHISM = prove
 (`!r s (h:A->B).
        finite_type_algebra (r,s) h <=>
        ring_homomorphism(r,s) h /\
        ?n f. ring_epimorphism(poly_ring r (1..n),s) f /\
              !c. c IN ring_carrier r ==> f(poly_const r c) = h c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_type_algebra] THEN
  ASM_CASES_TAC `ring_homomorphism(r:A ring,s:B ring) h` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:num->B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`CARD(b:B->bool)`;
      `poly_extend (r:A ring,s:B ring) (h:A->B) (g:num->B)`] THEN
    SUBGOAL_THEN
     `!i. i IN 1..CARD(b:B->bool) ==> (g:num->B) i IN ring_carrier s`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EXTEND_CONST] THEN
    REWRITE_TAC[ring_epimorphism] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; POLY_EXTEND]; ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
                               [GSYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `s:B ring`)) THEN
    MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        EXISTS_TAC `poly_const r (x:A):(num->num)->A` THEN
        ASM_SIMP_TAC[POLY_EXTEND_CONST; POLY_CONST];
        X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `?i. i IN 1..CARD(b:B->bool) /\ y = (g:num->B) i`
        STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `poly_var r (i:num):(num->num)->A` THEN
        ASM_SIMP_TAC[POLY_EXTEND_VAR; POLY_VAR]];
      MP_TAC(ISPECL [`poly_ring (r:A ring) (1..CARD(b:B->bool))`; `s:B ring`;
                     `poly_extend (r:A ring,s:B ring) (h:A->B) (g:num->B)`]
                    SUBRING_RING_IMAGE) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_EXTEND; ring_image]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `f:((num->num)->A)->B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `IMAGE (\i. (f:((num->num)->A)->B) (poly_var r i)) (1..n)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; POLY_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier r) UNION
    IMAGE (\i. (f:((num->num)->A)->B) (poly_var r i)) (1..n) =
    IMAGE f ({poly_const r c | c | c IN ring_carrier r} UNION
             {poly_var r x | x IN 1..n})`
  SUBST1_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; IMAGE_UNION; GSYM IMAGE_o; o_DEF] THEN
    BINOP_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBRING_GENERATED_EQ] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (1..n)`; `s:B ring`;
                 `f:((num->num)->A)->B`;
                 `{poly_const r c | c | c IN ring_carrier r} UNION
                  {poly_var (r:A ring) x | x IN 1..n}`]
                SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[POLY_SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_GSPEC; POLY_CONST;
                POLY_VAR] THEN
    SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let FINITE_TYPE_ALGEBRA_POLY_QUOTIENT = prove
 (`!r s (h:A->B).
        finite_type_algebra (r,s) h <=>
        ring_homomorphism(r,s) h /\
        ?n j. ring_ideal (poly_ring r (1..n)) j /\
              isomorphic_algebra
               (r,quotient_ring (poly_ring r (1..n)) j,s)
               (ring_coset (poly_ring r (1..n)) j o poly_const r,h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_TYPE_ALGEBRA_POLY_EPIMORPHISM] THEN
  ASM_CASES_TAC `ring_homomorphism(r:A ring,s:B ring) h` THEN
  ASM_REWRITE_TAC[isomorphic_algebra; algebra_isomorphism; o_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `n:num`
     (X_CHOOSE_THEN `f:((num->num)->A)->B` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
    SUBGOAL_THEN
     `(!p. p IN ring_carrier(poly_ring r (1..n))
           ==> (f:((num->num)->A)->B) p IN ring_carrier s) /\
      (!p q. p IN ring_carrier(poly_ring r (1..n)) /\
             q IN ring_carrier(poly_ring r (1..n))
             ==> f(ring_sub (poly_ring r (1..n)) p q) =
                 ring_sub s (f p) (f q))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_SUB];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `ring_kernel (poly_ring (r:A ring) (1..n),s:B ring)
                            (f:((num->num)->A)->B)`] THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    MP_TAC(ISPECL [`poly_ring (r:A ring) (1..n)`; `s:B ring`;
                   `ring_kernel (poly_ring (r:A ring) (1..n),s:B ring)
                                (f:((num->num)->A)->B)`;
                   `f:((num->num)->A)->B`] QUOTIENT_RING_UNIVERSAL) THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; SUBSET_REFL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g:(((num->num)->A)->bool)->B` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[POLY_CONST] THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM; QUOTIENT_RING_CARRIER;
                 RING_IDEAL_RING_KERNEL; SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF;
                 ETA_AX] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) && rand(concl th) =
                         `ring_carrier(s:B ring)`)) THEN
      MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_RING_KERNEL] THEN
      REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_SUB_REFL]];
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `j:((num->num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `g:(((num->num)->A)->bool)->B` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `(g:(((num->num)->A)->bool)->B) o
                ring_coset (poly_ring (r:A ring) (1..n)) j`] THEN
    ASM_SIMP_TAC[o_THM; POLY_CONST] THEN
    MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring (poly_ring (r:A ring) (1..n)) j` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET;
                 RING_ISOMORPHISM_IMP_EPIMORPHISM]]);;

(* ------------------------------------------------------------------------- *)
(* Presentations. poly_quotient r v ps is r[X_v]/(ps), with its structure    *)
(* map poly_quotient_const, its generators poly_quotient_var and the algebra *)
(* maps poly_quotient_lift (r,w) v ps u x out of it, X_i |-> x i, for x      *)
(* satisfying the relations ps, through ring_quotient_lift (modules.ml) and  *)
(* the algebra map poly_extend (ALGEBRA_HOMOMORPHISM_POLY_EXTEND). The       *)
(* generators satisfy the relations and generate.                            *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_HOMOMORPHISM_POLY_EXTEND = prove
 (`!r w (v:V->bool) (u:A->D) x.
        ring_homomorphism(r,w) u /\ (!i. i IN v ==> x i IN ring_carrier w)
        ==> algebra_homomorphism (r,poly_ring r v,w) (poly_const r,u)
                                 (poly_extend (r,w) u x)`,
  SIMP_TAC[algebra_homomorphism; RING_HOMOMORPHISM_POLY_EXTEND;
           POLY_EXTEND_CONST]);;

let poly_quotient = new_definition
 `poly_quotient (r:A ring) (v:V->bool) ps =
        quotient_ring (poly_ring r v) (ideal_generated (poly_ring r v) ps)`;;

let poly_quotient_const = new_definition
 `poly_quotient_const (r:A ring) (v:V->bool) ps =
        ring_coset (poly_ring r v) (ideal_generated (poly_ring r v) ps) o
        poly_const r`;;

let poly_quotient_var = new_definition
 `poly_quotient_var (r:A ring) (v:V->bool) ps (i:V) =
        ring_coset (poly_ring r v) (ideal_generated (poly_ring r v) ps)
                   (poly_var r i)`;;

let poly_quotient_lift = new_definition
 `poly_quotient_lift (r:A ring,w:D ring) (v:V->bool) ps (u:A->D) x =
        ring_quotient_lift (poly_ring r v) (ideal_generated (poly_ring r v) ps)
                           (poly_extend (r,w) u x)`;;

let POLY_QUOTIENT = prove
 (`!r (v:V->bool) (ps:((V->num)->A)->bool).
        ring_homomorphism(r,poly_quotient r v ps)
          (poly_quotient_const r v ps) /\
        (!i. i IN v
             ==> poly_quotient_var r v ps i IN
                 ring_carrier(poly_quotient r v ps)) /\
        ring_carrier(subring_generated (poly_quotient r v ps)
          (IMAGE (poly_quotient_const r v ps) (ring_carrier r) UNION
           IMAGE (poly_quotient_var r v ps) v)) =
        ring_carrier(poly_quotient r v ps)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[poly_quotient; poly_quotient_const; poly_quotient_var] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`;
                 `ideal_generated (poly_ring (r:A ring) (v:V->bool)) ps`]
         RING_HOMOMORPHISM_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `poly_ring (r:A ring) (v:V->bool)` THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POLY_CONST];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `poly_ring (r:A ring) (v:V->bool)` THEN
    ASM_REWRITE_TAC[POLY_VAR];
    MP_TAC(ISPECL
     [`poly_ring (r:A ring) (v:V->bool)`;
      `quotient_ring (poly_ring (r:A ring) (v:V->bool))
                     (ideal_generated (poly_ring r v) ps)`;
      `ring_coset (poly_ring (r:A ring) (v:V->bool))
                  (ideal_generated (poly_ring r v) ps)`;
      `{poly_const r c |c| c IN ring_carrier r} UNION
       {poly_var (r:A ring) x | x IN (v:V->bool)}`]
     SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[POLY_SUBRING_GENERATED] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[POLY_CONST; POLY_VAR];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC[IN_IMAGE; IN_UNION; IN_ELIM_THM; o_THM;
                  poly_quotient_var] THEN
      MESON_TAC[];
      SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_GENERATED] THEN SET_TAC[]]]);;

let POLY_QUOTIENT_LIFT = prove
 (`!r w (v:V->bool) ps (u:A->D) x.
        ring_homomorphism(r,w) u /\ (!i. i IN v ==> x i IN ring_carrier w) /\
        ps SUBSET ring_carrier(poly_ring r v) /\
        (!p. p IN ps ==> poly_extend (r,w) u x p = ring_0 w)
        ==> algebra_homomorphism (r,poly_quotient r v ps,w)
             (poly_quotient_const r v ps,u)
             (poly_quotient_lift (r,w) v ps u x) /\
            (!i. i IN v
                 ==> poly_quotient_lift (r,w) v ps u x
                      (poly_quotient_var r v ps i) = x i) /\
            (!p. p IN ring_carrier(poly_ring r v)
                 ==> poly_quotient_lift (r,w) v ps u x
                      (ring_coset (poly_ring r v)
                         (ideal_generated (poly_ring r v) ps) p) =
                     poly_extend (r,w) u x p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:D ring`; `v:V->bool`; `u:A->D`; `x:V->D`]
         RING_HOMOMORPHISM_POLY_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`; `w:D ring`;
                 `ideal_generated (poly_ring (r:A ring) (v:V->bool)) ps`;
                 `poly_extend (r,w) (u:A->D) (x:V->D)`] RING_QUOTIENT_LIFT) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; GSYM poly_quotient_lift] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`;
                   `ring_kernel(poly_ring (r:A ring) (v:V->bool),w)
                               (poly_extend (r,w) (u:A->D) (x:V->D))`;
                   `ps:((V->num)->A)->bool`] IDEAL_GENERATED_MINIMAL) THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN
    ANTS_TAC THENL [REWRITE_TAC[ring_kernel] THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_kernel] THEN SET_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[poly_quotient; algebra_homomorphism] THEN
  ASM_SIMP_TAC[poly_quotient_const; poly_quotient_var; o_THM; POLY_CONST;
               POLY_VAR; POLY_EXTEND_CONST; POLY_EXTEND_VAR]);;

let POLY_QUOTIENT_RELATION = prove
 (`!r (v:V->bool) ps (p:(V->num)->A).
        p IN ps /\ p IN ring_carrier(poly_ring r v)
        ==> poly_extend (r,poly_quotient r v ps) (poly_quotient_const r v ps)
                        (poly_quotient_var r v ps) p =
            ring_0 (poly_quotient r v ps)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `v:V->bool`; `ps:((V->num)->A)->bool`]
         POLY_QUOTIENT) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `poly_quotient (r:A ring) (v:V->bool) ps`;
                 `v:V->bool`; `poly_quotient_const (r:A ring) (v:V->bool) ps`;
                 `poly_quotient_var (r:A ring) (v:V->bool) ps`;
                 `ring_coset (poly_ring (r:A ring) (v:V->bool))
                             (ideal_generated (poly_ring r v) ps)`;
                 `p:(V->num)->A`] POLY_EXTEND_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[poly_quotient; poly_quotient_const; poly_quotient_var;
                o_THM] THEN
    SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_GENERATED];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[poly_quotient] THEN
  SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED] THEN
  MP_TAC(ISPECL [`poly_ring (r:A ring) (v:V->bool)`;
                 `ideal_generated (poly_ring (r:A ring) (v:V->bool)) ps`;
                 `p:(V->num)->A`] RING_COSET_EQ_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[]);;
