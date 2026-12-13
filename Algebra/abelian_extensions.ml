(* ========================================================================= *)
(* Abelian extensions inside a Galois extension.                             *)
(*                                                                           *)
(* For a Galois extension l of k (possibly infinite), the finite abelian     *)
(* subextensions abelian_galois_subfields(k,l) h are the finite Galois       *)
(* subfields e with abelian Galois group. They contain k                     *)
(* (ABELIAN_GALOIS_SUBFIELDS_BASE) and are closed under composita            *)
(* (ABELIAN_GALOIS_SUBFIELDS_COMPOSITUM), so their union                     *)
(* maximal_abelian_subfield(k,l) h is a subfield; it is Galois over k with   *)
(* abelian Galois group and contains every intermediate field that is Galois *)
(* over k with abelian Galois group (MAXIMAL_ABELIAN_SUBFIELD). Two elements *)
(* of a Galois group commute on any finite subextension whose own group is   *)
(* abelian (GALOIS_GROUP_COMMUTE_ON_ABELIAN_SUBFIELD); the finite Galois     *)
(* subfields of the maximal abelian extension are finite abelian             *)
(* subextensions (FINITE_GALOIS_SUBFIELDS_MAXIMAL_ABELIAN); and for a finite *)
(* Galois e the fixed field of the derived subgroup of Gal(e/k) is a finite  *)
(* abelian subextension over which e has Galois group the derived subgroup   *)
(* (ABELIAN_GALOIS_SUBFIELDS_FIXED_FIELD_DERIVED). A finite subextension and *)
(* a finite Galois subextension lie in a common finite Galois subextension   *)
(* (FINITE_GALOIS_SUBFIELDS_ENVELOPE). These subextensions depend on the     *)
(* embedding of k only through its values (FINITE_GALOIS_SUBFIELDS_EQ,       *)
(* ABELIAN_GALOIS_SUBFIELDS_EQ, MAXIMAL_ABELIAN_SUBFIELD_EQ), and an         *)
(* isomorphism h of the top field carries the finite abelian subextensions   *)
(* to those of the image (ABELIAN_GALOIS_SUBFIELDS_TRANSPORT,                *)
(* ABELIAN_GALOIS_SUBFIELDS_TRANSPORT_INV) and the maximal abelian extension *)
(* to the maximal abelian extension (MAXIMAL_ABELIAN_SUBFIELD_TRANSPORT).    *)
(* When k has n n-th roots of unity, adjoining an n-th root of an element of *)
(* k gives a finite abelian subextension                                     *)
(* (KUMMER_ROOT_ABELIAN_GALOIS_SUBFIELDS), so such roots lie in the maximal  *)
(* abelian extension (KUMMER_ROOT_IN_MAXIMAL_ABELIAN_SUBFIELD).              *)
(* ========================================================================= *)

needs "Multivariate/infinite_galois.ml";;

(* ------------------------------------------------------------------------- *)
(* Elements of a Galois group commute on a finite subextension whose own     *)
(* Galois group is abelian.                                                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_COMMUTE_ON_ABELIAN_SUBFIELD = prove
 (`!(h:A->B) k l e f g x.
        galois_extension(k,l) h /\ e IN finite_galois_subfields(k,l) h /\
        abelian_group(galois_group(k,subfield_generated l e) h) /\
        f IN group_carrier(galois_group(k,l) h) /\
        g IN group_carrier(galois_group(k,l) h) /\ x IN e
        ==> f(g x) = g(f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
  ASM_REWRITE_TAC[group_epimorphism; group_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\y:B. if y IN e then f y else y`; `\y:B. if y IN e then g y else y`]) THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`f:B->B`; `g:B->B`] th) THEN
                          MP_TAC(SPECL [`g:B->B`; `f:B->B`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GALOIS_GROUP] THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* A finite Galois subfield of an intermediate field is one of the top       *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED = prove
 (`!(h:A->B) k l s e.
        s subfield_of l /\ e SUBSET s
        ==> (e IN finite_galois_subfields(k,subfield_generated l s) h <=>
             e IN finite_galois_subfields(k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
  ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ] THEN
  ASM_CASES_TAC `(e:B->bool) subfield_of l` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`]);;

let SUBFIELD_GENERATED_SUBFIELD_GENERATED_SUBSET = prove
 (`!(l:B ring) X e.
        field l /\ e subfield_of l /\
        e SUBSET ring_carrier(subfield_generated l X)
        ==> subfield_generated (subfield_generated l X) e =
            subfield_generated l e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `subfield_generated l (X:B->bool) =
                subfield_generated l (ring_carrier(subfield_generated l X))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SUBFIELD_SUBFIELD_GENERATED] THEN
  AP_TERM_TAC THEN ASM SET_TAC[]);;

let FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_GEN = prove
 (`!(h:A->B) k l X e.
        field l /\ e SUBSET ring_carrier(subfield_generated l X)
        ==> (e IN finite_galois_subfields(k,subfield_generated l X) h <=>
             e IN finite_galois_subfields(k,l) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `subfield_generated l (X:B->bool) =
                subfield_generated l (ring_carrier(subfield_generated l X))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The finite abelian subextensions.                                         *)
(* ------------------------------------------------------------------------- *)

let abelian_galois_subfields = new_definition
 `abelian_galois_subfields (k:A ring,l:B ring) (h:A->B) =
        {e | e IN finite_galois_subfields(k,l) h /\
             abelian_group(galois_group(k,subfield_generated l e) h)}`;;

let IN_ABELIAN_GALOIS_SUBFIELDS = prove
 (`!(h:A->B) k l e.
        e IN abelian_galois_subfields(k,l) h <=>
        e IN finite_galois_subfields(k,l) h /\
        abelian_group(galois_group(k,subfield_generated l e) h)`,
  REWRITE_TAC[abelian_galois_subfields; IN_ELIM_THM]);;

let ABELIAN_GALOIS_SUBFIELDS_BASE = prove
 (`!(h:A->B) k l.
        field_extension(k,l) h
        ==> IMAGE h (ring_carrier k) IN abelian_galois_subfields(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS;
                  SUBSET_REFL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TRIVIAL_IMP_ABELIAN_GROUP THEN
    MATCH_MP_TAC TRIVIAL_GALOIS_GROUP THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; SUBSET_REFL]]);;

let ABELIAN_GALOIS_SUBFIELDS_COMPOSITUM = prove
 (`!(h:A->B) k l e1 e2.
        field l /\
        e1 IN abelian_galois_subfields(k,l) h /\
        e2 IN abelian_galois_subfields(k,l) h
        ==> ring_carrier(subfield_generated l (e1 UNION e2)) IN
            abelian_galois_subfields(k,l) h`,
  REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e1:B->bool`; `e2:B->bool`]
    GALOIS_EXTENSION_COMPOSITUM) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(e1:B->bool) UNION e2`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o
      check (fun th -> concl th = `(e1:B->bool) subfield_of l`)) THEN
    UNDISCH_TAC `IMAGE (h:A->B) (ring_carrier k) SUBSET e1` THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[abelian_group] THEN
  MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
  REWRITE_TAC[GALOIS_GROUP] THEN
  MATCH_MP_TAC GALOIS_GROUP_EQ_ON_GENERATORS THEN
  MAP_EVERY EXISTS_TAC
   [`h:A->B`; `k:A ring`; `subfield_generated l ((e1:B->bool) UNION e2)`;
    `(e1:B->bool) UNION e2`] THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN `(e1:B->bool) SUBSET ring_carrier l /\ e2 SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e1:B->bool) SUBSET ring_carrier(subfield_generated l (e1 UNION e2)) /\
    e2 SUBSET ring_carrier(subfield_generated l (e1 UNION e2))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(e1:B->bool) UNION e2`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (h:A->B) (ring_carrier k) UNION e1 UNION e2 = e1 UNION e2`
    SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT]];
    ASM_MESON_TAC[GROUP_MUL; el 3 (CONJUNCTS GALOIS_GROUP)];
    ASM_MESON_TAC[GROUP_MUL; el 3 (CONJUNCTS GALOIS_GROUP)];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_UNION; o_THM] THEN CONJ_TAC THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC GALOIS_GROUP_COMMUTE_ON_ABELIAN_SUBFIELD THEN
  MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`;
    `subfield_generated l ((e1:B->bool) UNION e2)`] THENL
   [EXISTS_TAC `e1:B->bool`; EXISTS_TAC `e2:B->bool`] THEN
  ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED_GEN;
               SUBFIELD_GENERATED_SUBFIELD_GENERATED_SUBSET] THEN
  ASM_REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS]);;

(* ------------------------------------------------------------------------- *)
(* The maximal abelian extension.                                            *)
(* ------------------------------------------------------------------------- *)

let maximal_abelian_subfield = new_definition
 `maximal_abelian_subfield (k:A ring,l:B ring) (h:A->B) =
        UNIONS(abelian_galois_subfields(k,l) h)`;;

let MAXIMAL_ABELIAN_SUBFIELD = prove
 (`!(h:A->B) k l.
        galois_extension(k,l) h
        ==> maximal_abelian_subfield(k,l) h subfield_of l /\
            IMAGE h (ring_carrier k) SUBSET maximal_abelian_subfield(k,l) h /\
            galois_extension
             (k,subfield_generated l (maximal_abelian_subfield(k,l) h)) h /\
            abelian_group
             (galois_group
               (k,subfield_generated l (maximal_abelian_subfield(k,l) h)) h) /\
            !s. s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s /\
                galois_extension(k,subfield_generated l s) h /\
                abelian_group(galois_group(k,subfield_generated l s) h)
                ==> s SUBSET maximal_abelian_subfield(k,l) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN abelian_galois_subfields(k,l) (h:A->B)
        ==> e subfield_of l /\ e SUBSET ring_carrier l /\
            IMAGE h (ring_carrier k) SUBSET e`
  ASSUME_TAC THENL
   [SIMP_TAC[IN_ABELIAN_GALOIS_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS;
             SUBFIELD_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `maximal_abelian_subfield(k,l) (h:A->B) subfield_of l`
  ASSUME_TAC THENL
   [REWRITE_TAC[maximal_abelian_subfield] THEN
    MATCH_MP_TAC SUBFIELD_OF_UNIONS_DIRECTED THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      ASM_MESON_TAC[ABELIAN_GALOIS_SUBFIELDS_BASE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`e1:B->bool`; `e2:B->bool`] THEN STRIP_TAC THEN
    EXISTS_TAC
     `ring_carrier(subfield_generated l ((e1:B->bool) UNION e2))` THEN
    ASM_SIMP_TAC[ABELIAN_GALOIS_SUBFIELDS_COMPOSITUM] THEN
    MP_TAC(ISPECL [`l:B ring`; `(e1:B->bool) UNION e2`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    SUBGOAL_THEN
     `(e1:B->bool) SUBSET ring_carrier l /\ e2 SUBSET ring_carrier l`
    MP_TAC THENL [ASM_MESON_TAC[]; SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (h:A->B) (ring_carrier k) SUBSET maximal_abelian_subfield(k,l) h`
  ASSUME_TAC THENL
   [REWRITE_TAC[maximal_abelian_subfield] THEN
    MATCH_MP_TAC(SET_RULE `(s:B->bool) IN u ==> s SUBSET UNIONS u`) THEN
    ASM_SIMP_TAC[ABELIAN_GALOIS_SUBFIELDS_BASE];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!x. x IN maximal_abelian_subfield(k,l) (h:A->B)
        ==> ?e. e IN abelian_galois_subfields(k,l) h /\
                e SUBSET maximal_abelian_subfield(k,l) h /\ x IN e`
  ASSUME_TAC THENL
   [REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension
     (k,subfield_generated l (maximal_abelian_subfield(k,l) h)) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_EXTENSION_UNION_FINITE_GALOIS_SUBFIELDS THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[IN_ABELIAN_GALOIS_SUBFIELDS];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[abelian_group; el 3 (CONJUNCTS GALOIS_GROUP)] THEN
    MAP_EVERY X_GEN_TAC [`f:B->B`; `g:B->B`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN maximal_abelian_subfield(k,l) (h:A->B)` THENL
     [FIRST_ASSUM(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC o
        C MP (ASSUME `(y:B) IN maximal_abelian_subfield(k,l) (h:A->B)`) o
        SPEC `y:B` o check (fun th ->
          can (term_match [] `!x:B. x IN maximal_abelian_subfield(k,l) (h:A->B)
             ==> ?e:B->bool. P x e`) (concl th))) THEN
      MATCH_MP_TAC GALOIS_GROUP_COMMUTE_ON_ABELIAN_SUBFIELD THEN
      MAP_EVERY EXISTS_TAC
       [`h:A->B`; `k:A ring`;
        `subfield_generated l (maximal_abelian_subfield(k,l) (h:A->B))`;
        `e:B->bool`] THEN
      ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_ABELIAN_GALOIS_SUBFIELDS] o
        check (fun th -> concl th =
          `(e:B->bool) IN abelian_galois_subfields(k,l) (h:A->B)`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(e:B->bool) subfield_of l` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_FINITE_GALOIS_SUBFIELDS]; ALL_TAC] THEN
      ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
      ASM_SIMP_TAC[SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`];
      SUBGOAL_THEN
       `!z:B->B. z IN group_carrier(galois_group(k,subfield_generated l
                   (maximal_abelian_subfield(k,l) (h:A->B))) h) ==> z y = y`
      (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; permutes] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]]; ALL_TAC] THEN
  X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (s:B->bool)`;
                 `x:B`] FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET s /\ e subfield_of l` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th = `(e:B->bool) IN
        finite_galois_subfields(k,subfield_generated l s) (h:A->B)`)) THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN
  EXISTS_TAC `e:B->bool` THEN ASM_REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`galois_group(k,subfield_generated l (s:B->bool)) (h:A->B)`;
    `galois_group(k,subfield_generated l (e:B->bool)) (h:A->B)`;
    `\f:B->B y. if y IN e then f y else y`]
    ABELIAN_GROUP_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (s:B->bool)`;
                 `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`]);;

(* ------------------------------------------------------------------------- *)
(* The finite Galois subfields of the maximal abelian extension are finite   *)
(* abelian subextensions.                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELDS_MAXIMAL_ABELIAN = prove
 (`!(h:A->B) k l e.
        galois_extension(k,l) h /\
        e IN finite_galois_subfields
              (k,subfield_generated l (maximal_abelian_subfield(k,l) h)) h
        ==> e SUBSET maximal_abelian_subfield(k,l) h /\
            e IN abelian_galois_subfields(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    MAXIMAL_ABELIAN_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = maximal_abelian_subfield(k,l) (h:A->B)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET m` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS] o
      check (fun th -> concl th = `(e:B->bool) IN finite_galois_subfields
        (k,subfield_generated l m) (h:A->B)`)) THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
    ASM_REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS]] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(e:B->bool) subfield_of l` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_SUBFIELDS_SUBFIELD_GENERATED;
                  IN_FINITE_GALOIS_SUBFIELDS];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`galois_group(k,subfield_generated l (m:B->bool)) (h:A->B)`;
    `galois_group(k,subfield_generated l (e:B->bool)) (h:A->B)`;
    `\f:B->B y. if y IN e then f y else y`]
    ABELIAN_GROUP_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `subfield_generated l (m:B->bool)`;
                 `e:B->bool`] GALOIS_GROUP_RESTRICTION_FINITE_GALOIS) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED;
               SET_RULE `(e:B->bool) SUBSET s ==> s INTER e = e`]);;

(* ------------------------------------------------------------------------- *)
(* The fixed field of the derived subgroup of a finite Galois extension is   *)
(* a finite abelian subextension, with Galois group over it the derived      *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GALOIS_SUBFIELDS_FIXED_FIELD_DERIVED = prove
 (`!(h:A->B) k l e.
        field l /\ e IN finite_galois_subfields(k,l) h
        ==> fixed_field (subfield_generated l e)
              (derived_subgroup(galois_group(k,subfield_generated l e) h))
            IN abelian_galois_subfields(k,l) h /\
            fixed_field (subfield_generated l e)
              (derived_subgroup(galois_group(k,subfield_generated l e) h))
            SUBSET e /\
            group_carrier
             (galois_group
               (subfield_generated (subfield_generated l e)
                 (fixed_field (subfield_generated l e)
                   (derived_subgroup
                     (galois_group(k,subfield_generated l e) h))),
                subfield_generated l e) I) =
            derived_subgroup(galois_group(k,subfield_generated l e) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  ABBREV_TAC `E = subfield_generated l (e:B->bool)` THEN
  ABBREV_TAC `G = galois_group(k,E) (h:A->B)` THEN
  ABBREV_TAC `D = derived_subgroup(G:(B->B)group)` THEN
  ABBREV_TAC `kd = fixed_field E (D:(B->B)->bool)` THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `E:B ring`; `D:(B->B)->bool`]
    GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "D" THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[SUBGROUP_DERIVED_SUBGROUP];
    STRIP_TAC] THEN
  SUBGOAL_THEN `(kd:B->bool) SUBSET e /\ kd subfield_of l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(kd:B->bool) subfield_of E` THEN EXPAND_TAC "E" THEN
    ASM_SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_SUBFIELD_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS] THEN
  SUBGOAL_THEN `subfield_generated l (kd:B->bool) = subfield_generated E kd`
  SUBST1_TAC THENL
   [EXPAND_TAC "E" THEN
    ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBFIELD_GENERATED] THEN
    AP_TERM_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:(B->B)->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [UNDISCH_TAC `derived_subgroup (G:(B->B)group) = D` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[NORMAL_SUBGROUP_DERIVED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `E:B ring`; `kd:B->bool`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[FINITE_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_ABELIANNESS) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP_DERIVED_SUBGROUP] THEN
  UNDISCH_TAC `derived_subgroup (G:(B->B)group) = D` THEN
  SIMP_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* A finite subextension and a finite Galois subextension lie in a common    *)
(* finite Galois subextension.                                               *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELDS_ENVELOPE = prove
 (`!(h:A->B) k l s e.
        galois_extension(k,l) h /\
        s subfield_of l /\ IMAGE h (ring_carrier k) SUBSET s /\
        finite_extension(k,subfield_generated l s) h /\
        e IN finite_galois_subfields(k,l) h
        ==> ?E. E IN finite_galois_subfields(k,l) h /\
                s SUBSET E /\ e SUBSET E`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `s:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `e1:B->bool`; `e:B->bool`]
    FINITE_GALOIS_SUBFIELDS_UPPER_BOUND) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `E:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `s:B->bool`)) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_MESON_TAC[IN_FINITE_GALOIS_SUBFIELDS; UNION_SUBSET; SUBSET_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* The finite Galois and finite abelian subextensions, and so the maximal    *)
(* abelian extension, depend on the embedding of k only through its values.  *)
(* ------------------------------------------------------------------------- *)

let FINITE_GALOIS_SUBFIELDS_EQ = prove
 (`!(f:A->B) f' k l.
        (!x. x IN ring_carrier k ==> f' x = f x)
        ==> finite_galois_subfields (k,l) f' = finite_galois_subfields (k,l)
          f`,
  SUBGOAL_THEN
   `!(f:A->B) f' k l e.
        (!x. x IN ring_carrier k ==> f' x = f x) /\
        e IN finite_galois_subfields (k,l) f
        ==> e IN finite_galois_subfields (k,l) f'`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `IMAGE (f':A->B) (ring_carrier k) = IMAGE f (ring_carrier k)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `algebraic_extension(k,subfield_generated l e) (f:A->B) /\
      algebraic_extension(k,subfield_generated l e) (f':A->B)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[galois_extension; normal_extension]; DISCH_TAC] THEN
      MATCH_MP_TAC ALGEBRAIC_EXTENSION_EQ THEN EXISTS_TAC `f:A->B` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:A->B`; `f':A->B`; `k:A ring`; `k:A ring`;
                     `subfield_generated l (e:B->bool)`]
        FINITE_EXTENSION_EQ_IMAGE) THEN
      ASM_SMT_TAC[ALGEBRAIC_EXTENSION_ALT];
      MP_TAC(ISPECL [`f:A->B`; `k:A ring`; `subfield_generated l (e:B->bool)`]
        GALOIS_EXTENSION_EQ_FIXED_FIELD) THEN
      MP_TAC(ISPECL [`f':A->B`; `k:A ring`;
                     `subfield_generated l (e:B->bool)`]
        GALOIS_EXTENSION_EQ_FIXED_FIELD) THEN
      MP_TAC(ISPECL [`f':A->B`; `f:A->B`; `k:A ring`; `k:A ring`;
                     `subfield_generated l (e:B->bool)`]
        GALOIS_GROUP_EQ_IMAGE) THEN
      ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION] THEN
    ASM_MESON_TAC[]]);;

let ABELIAN_GALOIS_SUBFIELDS_EQ = prove
 (`!(f:A->B) f' k l.
        (!x. x IN ring_carrier k ==> f' x = f x)
        ==> abelian_galois_subfields (k,l) f' = abelian_galois_subfields (k,l)
          f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abelian_galois_subfields] THEN
  ASM_SIMP_TAC[FINITE_GALOIS_SUBFIELDS_EQ] THEN
  SUBGOAL_THEN
   `!e. galois_group(k,subfield_generated l e) (f':A->B) =
        galois_group(k,subfield_generated l e) f`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN ASM SET_TAC[]);;

let MAXIMAL_ABELIAN_SUBFIELD_EQ = prove
 (`!(f:A->B) f' k l.
        (!x. x IN ring_carrier k ==> f' x = f x)
        ==> maximal_abelian_subfield (k,l) f' = maximal_abelian_subfield (k,l)
          f`,
  SIMP_TAC[maximal_abelian_subfield; ABELIAN_GALOIS_SUBFIELDS_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Transport along an isomorphism h of the top field: subfields, the finite  *)
(* abelian subextensions (both ways) and the maximal abelian extension.      *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_GENERATED_TRANSPORT_ISOMORPHISMS = prove
 (`!(c:B ring) (c':C ring) h h' s.
        field c /\ ring_isomorphisms(c,c') (h,h') /\ s subfield_of c
        ==> IMAGE h s subfield_of c' /\
            ring_carrier(subfield_generated c s) = s /\
            ring_carrier(subfield_generated c' (IMAGE h s)) = IMAGE h s /\
            ring_isomorphisms (subfield_generated c s,
                               subfield_generated c' (IMAGE h s)) (h,h')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (h:B->C) s subfield_of c'` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
    ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM;
                  RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms]) THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  MATCH_MP_TAC RING_ISOMORPHISMS_BETWEEN_SUBRINGS THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; SUBSET_REFL] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier c` (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBSET]);;

let ABELIAN_GALOIS_SUBFIELDS_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e.
        field c /\ ring_isomorphisms(c,c') (h,h') /\
        e IN abelian_galois_subfields (k,c) j
        ==> IMAGE h e IN abelian_galois_subfields (k,c') (h o j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_SUBFIELDS_TRANSPORT]; ALL_TAC] THEN
  SUBGOAL_THEN `field(c':C ring) /\ ring_homomorphism(c:B ring,c') h`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(c:B ring) isomorphic_ring (c':C ring)` MP_TAC THENL
       [REWRITE_TAC[isomorphic_ring] THEN
        ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM];
        DISCH_THEN(fun th ->
          ASM_MESON_TAC[MATCH_MP ISOMORPHIC_RING_FIELDNESS th])];
      ASM_SMT_TAC[ring_isomorphisms]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  MP_TAC(ISPECL [`j:A->B`; `h:B->C`; `k:A ring`;
                 `subfield_generated c (e:B->bool)`; `c':C ring`]
    GALOIS_EXTENSION_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_ABELIANNESS o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let ABELIAN_GALOIS_SUBFIELDS_TRANSPORT_INV = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h' e'.
        field_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h') /\
        e' IN abelian_galois_subfields (k,c') (h o j)
        ==> IMAGE h' e' IN abelian_galois_subfields (k,c) j /\
            IMAGE h (IMAGE h' e') = e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c':C ring)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(c:B ring) isomorphic_ring (c':C ring)` MP_TAC THENL
     [REWRITE_TAC[isomorphic_ring] THEN
      ASM_MESON_TAC[RING_ISOMORPHISMS_IMP_ISOMORPHISM];
      DISCH_THEN(fun th ->
        ASM_MESON_TAC[field_extension; MATCH_MP ISOMORPHIC_RING_FIELDNESS
          th])];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "ring_isomorphisms" with Failure _ -> false)) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `(e':C->bool) SUBSET ring_carrier c'` MP_TAC THENL
     [UNDISCH_TAC
       `(e':C->bool) IN abelian_galois_subfields (k:A ring,c') ((h:B->C) o j)`
         THEN
      SIMP_TAC[IN_ABELIAN_GALOIS_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS;
               SUBFIELD_OF_IMP_SUBSET];
      REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(SET_RULE
       `(!y:C. y IN s ==> (f:B->C)((g:C->B) y) = y)
        ==> s = IMAGE f (IMAGE g s)`) THEN
      ASM_SIMP_TAC[]]] THEN
  MP_TAC(ISPECL [`k:A ring`; `c':C ring`; `c:B ring`; `(h:B->C) o (j:A->B)`;
                 `h':C->B`; `h:B->C`; `e':C->bool`]
    ABELIAN_GALOIS_SUBFIELDS_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISMS_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ABELIAN_GALOIS_SUBFIELDS_EQ THEN
  REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER]);;

let MAXIMAL_ABELIAN_SUBFIELD_TRANSPORT = prove
 (`!(k:A ring) (c:B ring) (c':C ring) j h h'.
        field_extension(k,c) j /\ ring_isomorphisms(c,c') (h,h')
        ==> IMAGE h (maximal_abelian_subfield (k,c) j) =
            maximal_abelian_subfield (k,c') (h o j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[maximal_abelian_subfield; IMAGE_UNIONS] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[ABELIAN_GALOIS_SUBFIELDS_TRANSPORT; field_extension];
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN
    ASM_MESON_TAC[ABELIAN_GALOIS_SUBFIELDS_TRANSPORT_INV]]);;

(* ------------------------------------------------------------------------- *)
(* Kummer extensions: when k has n n-th roots of unity, adjoining an n-th    *)
(* root of an element of k gives a finite abelian subextension.              *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOT_ABELIAN_GALOIS_SUBFIELDS = prove
 (`!(k:A ring) (c:B ring) j n y.
        galois_extension(k,c) j /\
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} HAS_SIZE n /\
        y IN ring_carrier c /\ ring_pow c y n IN IMAGE j (ring_carrier k)
        ==> ring_carrier
              (subfield_generated c (y INSERT IMAGE j (ring_carrier k))) IN
            abelian_galois_subfields(k,c) j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field_extension(k:A ring,c:B ring) j /\ field c`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  ABBREV_TAC `s = (y:B) INSERT IMAGE (j:A->B) (ring_carrier k)` THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `subfield_generated c (s:B->bool)`;
                 `y:B`; `n:num`] KUMMER_EXTENSION_ABELIAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED;
                    SUBFIELD_GENERATED_IDEMPOT] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN SET_TAC[];
      MP_TAC(ISPECL [`c:B ring`; `s:B->bool`]
        SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      EXPAND_TAC "s" THEN ASM SET_TAC[]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[IN_ABELIAN_GALOIS_SUBFIELDS; IN_FINITE_GALOIS_SUBFIELDS;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  MP_TAC(ISPECL [`c:B ring`; `s:B->bool`]
    SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
  UNDISCH_TAC `(s:B->bool) SUBSET ring_carrier c` THEN
  UNDISCH_TAC `(y:B) INSERT IMAGE (j:A->B) (ring_carrier k) = s` THEN
  SET_TAC[]);;

let KUMMER_ROOT_IN_MAXIMAL_ABELIAN_SUBFIELD = prove
 (`!(k:A ring) (c:B ring) j n y.
        galois_extension(k,c) j /\
        {x | x IN ring_carrier k /\ ring_pow k x n = ring_1 k} HAS_SIZE n /\
        y IN ring_carrier c /\ ring_pow c y n IN IMAGE j (ring_carrier k)
        ==> y IN maximal_abelian_subfield(k,c) j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:B ring`; `j:A->B`; `n:num`; `y:B`]
    KUMMER_ROOT_ABELIAN_GALOIS_SUBFIELDS) THEN
  ASM_REWRITE_TAC[maximal_abelian_subfield; IN_UNIONS] THEN DISCH_TAC THEN
  EXISTS_TAC `ring_carrier(subfield_generated c
               ((y:B) INSERT IMAGE (j:A->B) (ring_carrier k)))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
  ASM_REWRITE_TAC[IN_INSERT]);;
