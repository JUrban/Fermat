(* ========================================================================= *)
(* The residue field of a valuation ring of the field l of the models.       *)
(*                                                                           *)
(* The setting is that of FLT/mg_x0moduli_base.ml: k algebraically           *)
(* closed, h : k -> l, t in l transcendental over k, l algebraic over K0 =   *)
(* k(t). A valuation ring v of l over k in whose maximal ideal some t - h j0 *)
(* lies has the residue field k: every x in v is h c modulo the maximal      *)
(* ideal (X0_MODEL_VALUATION_RESIDUE_FIELD), so the residue ring is          *)
(* isomorphic to k by an isomorphism that splits h                           *)
(* (X0_MODEL_VALUATION_RESIDUE_ISOMORPHISM).                                 *)
(*                                                                           *)
(* The proof: x is algebraic over K0, so K0[x] is a finite extension of K0   *)
(* (FINITE_SIMPLE_ALGEBRAIC_EXTENSION) and a subfield of l; v cuts out a     *)
(* place of it (CURVE_PLACE_PREIMAGE), of degree one because k is            *)
(* algebraically closed (CURVE_PLACE_RATIONAL_ALGCLOSED); the value of x at  *)
(* that place is c (CURVE_EVAL_EXISTS).                                      *)
(*                                                                           *)
(* Numeral priorities: num, real, int from the top, pinned after the needs   *)
(* line; the interface is restored at the end.                               *)
(* ========================================================================= *)

let mg_x0moduli_resfield_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0moduli_red.ml";;

let mg_x0moduli_resfield_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A valuation ring over a field k of constants, each of whose elements is a *)
(* constant modulo the maximal ideal, has residue ring isomorphic to k by an *)
(* isomorphism that splits                                                   *)
(* the constants.                                                            *)
(* ------------------------------------------------------------------------- *)

let VALUATION_RESIDUE_ISOMORPHISM_EXISTS = prove
 (`!(k:A ring) (l:B ring) h v m.
        field k /\ ring_homomorphism (k,l) h /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        (!x. x IN v ==> ?c. c IN ring_carrier k /\ ring_sub l x (h c) IN m)
        ==> ?e. ring_isomorphism
                 (quotient_ring (subring_generated l v) m,k) e /\
                !c. c IN ring_carrier k
                    ==> e (ring_coset (subring_generated l v) m (h c)) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,quotient_ring (subring_generated l v) m)
     (ring_coset (subring_generated l v) m o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated (l:B ring) v` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (k,quotient_ring (subring_generated l v) m)
     (ring_coset (subring_generated l v) m o (h:A->B))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[RING_ISOMORPHISM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
         [ring_homomorphism]) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; o_THM] THEN
      X_GEN_TAC `a:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `a:B` o check (fun th ->
        is_forall(concl th) &&
        is_exists(rand(snd(dest_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `c:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `quotient_ring (subring_generated (l:B ring) v) m`;
        `ring_coset (subring_generated (l:B ring) v) m o (h:A->B)`]
       FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ring_isomorphism] THEN
  REWRITE_TAC[RING_ISOMORPHISMS_ISOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:(B->bool)->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:A` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:A` &&
    is_imp(snd(dest_forall(concl th))) &&
    is_eq(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Every element of a valuation ring of l over k is a constant modulo the    *)
(* maximal ideal: the residue field is k.                                    *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_VALUATION_RESIDUE_FIELD = prove
 (`!(k:A ring) (l:B ring) h t v m j0.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        j0 IN ring_carrier k /\ ring_sub l t (h j0) IN m
        ==> !x. x IN v
                ==> ?c. c IN ring_carrier k /\ ring_sub l x (h c) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN v` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET v` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `transcendental_over (k,l) (h:A->B) t` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [transcendental_over] th)) THEN
  ABBREV_TAC
   `K0 = subfield_generated l ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k))`
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `K0:B ring`]
    CURVE_SUBFIELD_GENERATED_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_over (K0,l) (I:B->B) x` ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension (K0:B ring,l) (I:B->B)` THEN
    REWRITE_TAC[algebraic_extension] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `K0:B ring`; `l:B ring`; `x:B`]
    FINITE_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  ABBREV_TAC
   `A = subring_generated l ((x:B) INSERT ring_carrier (K0:B ring))` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field (A:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (K0:B ring,A) (I:B->B)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ABBREV_TAC `sA = ring_carrier (A:B ring)` THEN
  SUBGOAL_THEN `(x:B) IN sA` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["sA"; "A"] THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    ASM_SIMP_TAC[IN_INSERT; INSERT_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sA:B->bool) subfield_of l /\
    finite_extension (K0,subfield_generated l sA) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["sA"; "A"] THEN
      REWRITE_TAC[subfield_of; SUBRING_SUBRING_GENERATED;
                  SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN ASM_SIMP_TAC[SUBFIELD_GENERATED_EQ_SUBRING_GENERATED] THEN
      SUBGOAL_THEN `subring_generated l (sA:B->bool) = A` SUBST1_TAC THENL
       [MAP_EVERY EXPAND_TAC ["sA"; "A"] THEN
        REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (subfield_generated l (sA:B->bool)) = sA /\
    field (subfield_generated l sA) /\ sA subring_of l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; FIELD_SUBFIELD_GENERATED;
                 SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier K0 ==> y IN sA` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o check (fun th ->
      can (find_term ((=) `sA:B->bool`)) (concl th))) THEN
    REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; I_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN sA /\
                (!c. c IN ring_carrier k ==> (h:A->B) c IN sA)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (subfield_generated l (sA:B->bool))
     ((t:B) INSERT IMAGE (h:A->B) (ring_carrier k)) = K0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`;
      `sA:B->bool`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,subfield_generated l sA) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  ABBREV_TAC `z:B = ring_sub l t (h(j0:A))` THEN
  SUBGOAL_THEN `(z:B) IN sA /\ z IN v /\ z IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "z" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `(m:B->bool) SUBSET v` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z:B = ring_0 l)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    SUBGOAL_THEN `(h:A->B) j0 IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) (h(j0:A))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAIC_OVER_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv l (z:B) IN v)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `(z:B) IN m` THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated (l:B ring) sA`; `l:B ring`; `v:B->bool`;
    `m:B->bool`] VALUATION_SUBRING_PREIMAGE) THEN
  ASM_REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[field_extension; RING_MONOMORPHISM_SUBFIELD_INCLUSION];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) sA`; `l:B ring`; `h:A->B`;
    `I:B->B`; `t:B`; `v:B->bool`] CURVE_PLACE_PREIMAGE) THEN
  ASM_REWRITE_TAC[I_THM; RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_inv l (z:B)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `sA:B->bool`; `z:B`]
      RING_INV_SUBFIELD_GENERATED_FIELD) THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) sA`; `h:A->B`; `t:B`;
    `{y:B | y IN sA /\ y IN v}`] CURVE_PLACE_RATIONAL_ALGCLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subfield_generated (l:B ring) sA`; `h:A->B`;
    `{y:B | y IN sA /\ y IN v}`; `{y:B | y IN sA /\ y IN m}`; `x:B`]
   CURVE_EVAL_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN
  REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subring_generated (l:B ring) v`; `m:B->bool`; `x:B`;
                 `(h:A->B) c`] IN_RING_IDEAL_SUB_SYM) THEN
  ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* So the residue ring of such a valuation ring is k, by an isomorphism      *)
(* that splits h.                                                            *)
(* ------------------------------------------------------------------------- *)

let X0_MODEL_VALUATION_RESIDUE_ISOMORPHISM = prove
 (`!(k:A ring) (l:B ring) h t v m j0.
        algebraically_closed_field k /\
        field_extension (k,l) h /\ transcendental_over (k,l) h t /\
        algebraic_extension
         (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        IMAGE h (ring_carrier k) SUBSET v /\
        j0 IN ring_carrier k /\ ring_sub l t (h j0) IN m
        ==> ?e. ring_isomorphism
                 (quotient_ring (subring_generated l v) m,k) e /\
                !c. c IN ring_carrier k
                    ==> e (ring_coset (subring_generated l v) m (h c)) = c`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VALUATION_RESIDUE_ISOMORPHISM_EXISTS THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN CONJ_TAC THENL
   [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC X0_MODEL_VALUATION_RESIDUE_FIELD THEN
    MAP_EVERY EXISTS_TAC [`t:B`; `j0:A`] THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_x0moduli_resfield_saved_interface;;
type_invention_error := mg_x0moduli_resfield_saved_tie;;
