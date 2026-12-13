(* ========================================================================= *)
(* Corner rings and free corners. For an idempotent e of a ring B, the       *)
(* corner ring ihara_corner_ring B e has the carrier e B, the operations of  *)
(* B and the unit e; the corner of a B-module is a module over it. Over a    *)
(* local ring O, the corner of a finite free O-module with a compatible      *)
(* B-action is free; for a finite O-algebra B with an idempotent splitting,  *)
(* each corner ring is finite over O, and free when B is; the corner of a    *)
(* free B-module with basis b has the basis e . b over the corner ring. The  *)
(* file needs FLT/iharacorner.ml, Algebra/flatness.ml and                    *)
(* Library/linear_algebra.ml.                                                *)
(*                                                                           *)
(*   ihara_corner_ring, IHARA_CORNER_RING_CARRIER_ALT, IHARA_CORNER_RING     *)
(*   and IHARA_CORNER_RING_MODULE: the corner ring.                          *)
(*                                                                           *)
(*   IHARA_CORNER_SUBMODULE_RETRACT and IHARA_FREE_CORNER_SUBMODULE: free    *)
(*   corners.                                                                *)
(*                                                                           *)
(*   IHARA_CORNER_RING_ALGEBRA_MODULE, IHARA_MODULE_ISOMORPHISM_ACTION_EQ,   *)
(*   IHARA_CORNER_RING_ALGEBRA_MODULE_DATA, IHARA_FINITE_CORNER_RING and     *)
(*   IHARA_FREE_CORNER_RING: the corner ring over O.                         *)
(*                                                                           *)
(*   IHARA_CORNER_RING_SUBMODULE_EQ, IHARA_CORNER_RING_SPAN_EQ and           *)
(*   IHARA_CORNER_BASIS_OF_BASIS: corner bases.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 13 theorems of this file are kept.   *)

needs "FLT/iharacorner.ml";;
needs "Algebra/flatness.ml";;
needs "Library/linear_algebra.ml";;

(* ------------------------------------------------------------------------- *)
(* The corner ring. ihara_corner_ring B e is the ring with the carrier IMAGE *)
(* (ring_mul B e) (ring_carrier B), the zero, negation, addition and         *)
(* multiplication of B, and the unit e. For e idempotent in B its carrier is *)
(* also the set of x with e x = x (IHARA_CORNER_RING_CARRIER_ALT) and the    *)
(* ring axioms hold (IHARA_CORNER_RING, through ring_tybij). The corner      *)
(* IMAGE (s e) of a B-module (V,s) is a module over it with the same action  *)
(* (IHARA_CORNER_RING_MODULE). The corner ring is defined for any idempotent *)
(* e.                                                                        *)
(* ------------------------------------------------------------------------- *)

let ihara_corner_ring = new_definition
 `ihara_corner_ring (B:A ring) e =
        ring(IMAGE (ring_mul B e) (ring_carrier B),ring_0 B,e,ring_neg B,
             ring_add B,ring_mul B)`;;

let IHARA_CORNER_RING_CARRIER_ALT = prove
 (`!(B:A ring) e.
        e IN ring_carrier B /\ ring_mul B e e = e
        ==> IMAGE (ring_mul B e) (ring_carrier B) =
            {x | x IN ring_carrier B /\ ring_mul B e x = x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 SUBST1_TAC
      ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC];
    STRIP_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]]);;

let IHARA_CORNER_RING = prove
 (`!(B:A ring) e.
        e IN ring_carrier B /\ ring_mul B e e = e
        ==> ring_carrier(ihara_corner_ring B e) =
              IMAGE (ring_mul B e) (ring_carrier B) /\
            ring_0(ihara_corner_ring B e) = ring_0 B /\
            ring_1(ihara_corner_ring B e) = e /\
            ring_neg(ihara_corner_ring B e) = ring_neg B /\
            ring_add(ihara_corner_ring B e) = ring_add B /\
            ring_mul(ihara_corner_ring B e) = ring_mul B`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE
   (ISPEC(rand(rand(snd(strip_forall(concl ihara_corner_ring)))))
   (CONJUNCT2 ring_tybij)))) THEN
  REWRITE_TAC[GSYM ihara_corner_ring] THEN ANTS_TAC THENL
   [ALL_TAC;
    SIMP_TAC[ring_carrier; ring_0; ring_1; ring_neg; ring_add; ring_mul]] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP IHARA_CORNER_RING_CARRIER_ALT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; RING_MUL_RZERO;
               RING_MUL_RNEG; RING_ADD_LDISTRIB; RING_MUL_ASSOC;
               RING_ADD_ASSOC; RING_ADD_LZERO; RING_ADD_LNEG] THEN
  ASM_MESON_TAC[RING_ADD_SYM; RING_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Free corners. Let a ring B act on an O-module (V,so) compatibly with O,   *)
(* and e be an idempotent of B. The corner C = IMAGE (s e) V is an           *)
(* O-submodule, s e maps V onto C and fixes C, and the inclusion of C is     *)
(* O-linear (IHARA_CORNER_SUBMODULE_RETRACT). So C is a retract of V; if V   *)
(* has a finite O-basis it is projective (isomorphic to a free module),      *)
(* hence so is C, which is also finitely generated as an image of V; over a  *)
(* local ring O, PROJECTIVE_MODULE_LOCAL_FREE (Algebra/flatness.ml) gives a  *)
(* finite basis of C (IHARA_FREE_CORNER_SUBMODULE).                          *)
(* ------------------------------------------------------------------------- *)

let IHARA_CORNER_SUBMODULE_RETRACT = prove
 (`!(r:R ring) (B:A ring) h (V:M group) so sb e.
        ring_homomorphism(r,B) h /\ module r (V,so) /\ module B (V,sb) /\
        (!c x. c IN ring_carrier r /\ x IN group_carrier V
               ==> sb (h c) x = so c x) /\
        e IN ring_carrier B /\ ring_mul B e e = e
        ==> module r (subgroup_generated V (ihara_corner_submodule (V,sb) e),
                      so) /\
            group_carrier(subgroup_generated V
                            (ihara_corner_submodule (V,sb) e)) =
            ihara_corner_submodule (V,sb) e /\
            (!x. x IN ihara_corner_submodule (V,sb) e ==> sb e x = x) /\
            module_epimorphism r
              ((V,so),
               (subgroup_generated V (ihara_corner_submodule (V,sb) e),so))
              (sb e) /\
            module_homomorphism r
              ((subgroup_generated V (ihara_corner_submodule (V,sb) e),so),
               (V,so))
              (\x. x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `C = ihara_corner_submodule (V:M group,sb:A->M->M) e` THEN
  SUBGOAL_THEN `submodule (r:R ring) (V:M group,so:R->M->M) C`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC IHARA_CORNER_SUBMODULE_SUBMODULE THEN
    MAP_EVERY EXISTS_TAC [`B:A ring`; `h:R->A`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN C ==> (sb:A->M->M) e x = x` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN
    REWRITE_TAC[ihara_corner_submodule; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:M` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `(sb:A->M->M) (ring_mul B e e) y` THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL (ASSUME
       `module (B:A ring) (V:M group,sb)`)) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE ((sb:A->M->M) e) (group_carrier V) = C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[ihara_corner_submodule]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (V:M group) C) = C`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC(ISPECL [`r:R ring`; `V:M group`; `so:R->M->M`]
      SUBMODULE_IMP_SUBGROUP) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `group_homomorphism (V:M group,subgroup_generated V C)
        ((sb:A->M->M) e)`
    ASSUME_TAC THENL
     [REWRITE_TAC[group_homomorphism] THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SUBSET_REFL] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID (ASSUME
         `module (B:A ring) (V:M group,sb)`)) THEN
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `x:M` THEN DISCH_TAC THEN
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_INV (ASSUME
         `module (B:A ring) (V:M group,sb)`)) THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`x:M`; `y:M`] THEN STRIP_TAC THEN
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_MUL (ASSUME
         `module (B:A ring) (V:M group,sb)`)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[module_epimorphism; module_homomorphism;
                    group_epimorphism] THEN
    MAP_EVERY X_GEN_TAC [`c:R`; `x:M`] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC IHARA_TOWER_SMUL_COMMUTE THEN
    MAP_EVERY EXISTS_TAC [`r:R ring`; `B:A ring`; `h:R->A`;
                          `V:M group`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED]]);;

let IHARA_FREE_CORNER_SUBMODULE = prove
 (`!(r:R ring) (B:A ring) h (V:M group) so sb e.
        ring_homomorphism(r,B) h /\ module r (V,so) /\ module B (V,sb) /\
        (!c x. c IN ring_carrier r /\ x IN group_carrier V
               ==> sb (h c) x = so c x) /\
        e IN ring_carrier B /\ ring_mul B e e = e /\ local_ring r /\
        (?b. FINITE b /\ module_basis r (V,so) b)
        ==> ?b. FINITE b /\
                module_basis r
                  (subgroup_generated V (ihara_corner_submodule (V,sb) e),so)
                  b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `bv:M->bool` STRIP_ASSUME_TAC)))))))) THEN
  MP_TAC(ISPECL [`r:R ring`; `B:A ring`; `h:R->A`; `V:M group`;
                 `so:R->M->M`; `sb:A->M->M`; `e:A`]
    IHARA_CORNER_SUBMODULE_RETRACT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C = ihara_corner_submodule (V:M group,sb:A->M->M) e` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC PROJECTIVE_MODULE_LOCAL_FREE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:R ring`; `(V:M group,so:R->M->M)`]
      FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
    EXISTS_TAC `(sb:A->M->M) e` THEN
    ASM_REWRITE_TAC[finitely_generated_module] THEN
    EXISTS_TAC `bv:M->bool` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `module_basis (r:R ring) (V:M group,so:R->M->M) bv`)) THEN
    ASM_SIMP_TAC[module_basis; module_independent];
    MATCH_MP_TAC(ISPECL
     [`r:R ring`; `(subgroup_generated (V:M group) C,so:R->M->M)`;
      `(V:M group,so:R->M->M)`] PROJECTIVE_MODULE_RETRACT) THEN
    MAP_EVERY EXISTS_TAC [`\x:M. x`; `(sb:A->M->M) e`] THEN
    ASM_REWRITE_TAC[FST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`r:R ring`; `free_module (r:R ring) (bv:M->bool)`]
        PROJECTIVE_MODULE_ISOMORPHIC) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; PROJECTIVE_MODULE_FREE_MODULE;
                   ISOMORPHIC_MODULE_FREE_MODULE_BASIS];
      FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        REWRITE_RULE[module_epimorphism] o check (fun th ->
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "module_epimorphism")) (concl th)))]]);;

(* ------------------------------------------------------------------------- *)
(* The corner ring over O. For h : O -> B, the map c |-> e h(c) is a ring    *)
(* homomorphism into the corner ring, the additive group of the corner ring  *)
(* is the subgroup e B of B, and its O-action agrees there with c . x = h(c) *)
(* x (IHARA_CORNER_RING_ALGEBRA_MODULE), so the identity is an O-module      *)
(* isomorphism between the corner e B of the O-module B and the corner ring  *)
(* as an O-algebra module (IHARA_MODULE_ISOMORPHISM_ACTION_EQ,               *)
(* IHARA_CORNER_RING_ALGEBRA_MODULE_DATA). Hence the corner ring of a finite *)
(* O-algebra is finite (IHARA_FINITE_CORNER_RING), and over a local ring O   *)
(* it has a finite basis when B has one (IHARA_FREE_CORNER_RING, by the free *)
(* corners above).                                                           *)
(* ------------------------------------------------------------------------- *)

let IHARA_CORNER_RING_ALGEBRA_MODULE = prove
 (`!(r:R ring) (B:A ring) h e.
        ring_homomorphism(r,B) h /\ e IN ring_carrier B /\ ring_mul B e e = e
        ==> ring_homomorphism(r,ihara_corner_ring B e)
              (\c. ring_mul B e (h c)) /\
            FST(algebra_module (r,ihara_corner_ring B e)
                               (\c. ring_mul B e (h c))) =
            subgroup_generated (ring_additive_group B)
              (ihara_corner_submodule (ring_additive_group B,ring_mul B) e) /\
            (!a x. a IN ring_carrier r /\
                   x IN ihara_corner_submodule
                          (ring_additive_group B,ring_mul B) e
                   ==> SND(algebra_module (r,ihara_corner_ring B e)
                                          (\c. ring_mul B e (h c))) a x =
                       ring_mul B (h a) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:A ring`; `e:A`] IHARA_CORNER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r ==> (h:R->A) c IN ring_carrier B`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[ring_homomorphism] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:R` THEN
      DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(r:R ring,B:A ring) h`); RING_MUL_RZERO];
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(r:R ring,B:A ring) h`); RING_MUL_RID];
      X_GEN_TAC `c:R` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
        (ASSUME `ring_homomorphism(r:R ring,B:A ring) h`); RING_MUL_RNEG];
      MAP_EVERY X_GEN_TAC [`c:R`; `d:R`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism(r:R ring,B:A ring) h`); RING_ADD_LDISTRIB];
      MAP_EVERY X_GEN_TAC [`c:R`; `d:R`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(r:R ring,B:A ring) h`)] THEN
      SUBGOAL_THEN `(h:R->A) c IN ring_carrier B /\ h d IN ring_carrier B`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ring_mul B e e:A = e` THEN RING_TAC THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[algebra_module] THEN REWRITE_TAC[GROUPS_EQ] THEN
    SUBGOAL_THEN
     `ihara_corner_submodule (ring_additive_group B,ring_mul B) e subgroup_of
      ring_additive_group (B:A ring)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`B:A ring`; `ring_additive_group(B:A ring)`;
                           `ring_mul(B:A ring)`] SUBMODULE_IMP_SUBGROUP) THEN
      MATCH_MP_TAC IHARA_CORNER_SUBMODULE_SUBMODULE THEN
      MAP_EVERY EXISTS_TAC [`B:A ring`; `I:A->A`] THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM; GSYM ring_module;
                      MODULE_RING_MODULE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[ihara_corner_submodule; RING_ADDITIVE_GROUP];
    REWRITE_TAC[algebra_module; ihara_corner_submodule; RING_ADDITIVE_GROUP;
                IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:R` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:R->A) c IN ring_carrier B` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul B e e:A = e` THEN RING_TAC THEN
    ASM_REWRITE_TAC[]]);;

let IHARA_MODULE_ISOMORPHISM_ACTION_EQ = prove
 (`!(r:R ring) (G:M group) e e'.
        module r (G,e) /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier G ==> e a x = e' a x)
        ==> module r (G,e') /\
            module_isomorphism r ((G,e),(G,e')) (\x. x)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`r:R ring`; `G:M group`; `e:R->M->M`; `e':R->M->M`]
      MODULE_EQ) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[module_isomorphism; module_homomorphism;
                 GROUP_ISOMORPHISM_ID; GROUP_HOMOMORPHISM_ID]]);;
