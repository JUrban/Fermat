(* ========================================================================= *)
(* Galois theory over an algebraic closure and over the fixed field of a     *)
(* finite group: general lemmas.                                             *)
(*                                                                           *)
(* An isomorphism of a field onto itself that fixes the base gives an        *)
(* element of the Galois group; an element of the Galois                     *)
(* group of l over k extends to an algebraic closure of l; a separable       *)
(* element of an algebraic closure that is fixed by the Galois group lies    *)
(* in the base, and so do all values of a homomorphism from a separable      *)
(* extension when they are fixed and the base goes to the base; two          *)
(* embeddings of an intermediate field into an algebraic closure that        *)
(* agree on the base are conjugate under the Galois group; two homomorphisms *)
(* from a field that agree on the fixed field of a finite group of           *)
(* automorphisms differ by an element of the group.                          *)
(* The minimal polynomial of an element depends on                           *)
(* the embedding of the base only through its values on the base; an         *)
(* element separable over a base stays separable over a larger base in       *)
(* a larger field; the image of a generated subfield under a monomorphism    *)
(* lies in the image of another one as soon as the generators do.            *)
(*                                                                           *)
(* The proofs: the uniqueness of the algebraic closure for the extensions;   *)
(* the orbit of an element under the Galois group of a normal extension is   *)
(* the set of the roots of its minimal polynomial, and a separable           *)
(* polynomial has as many roots as its degree; Artin's theorem and the       *)
(* bijection between the Galois group of a normal extension and the          *)
(* extensions of a homomorphism for the last statement.                      *)
(*                                                                           *)
(* Numeral priorities: num, real, int from the top, pinned after the needs   *)
(* line; the interface is restored at the end.                               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/galois.ml";;

let mg_mod_galois_saved_interface = !the_interface;;
let mg_mod_galois_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* An isomorphism of l onto itself that fixes the image of k, made the       *)
(* identity outside l, is an element of the Galois group.                    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_RESTRICTED_ISOMORPHISM = prove
 (`!(h:A->B) k l e.
        ring_isomorphism (l,l) e /\
        (!x. x IN ring_carrier k ==> e (h x) = h x) /\
        IMAGE h (ring_carrier k) SUBSET ring_carrier l
        ==> (\x. if x IN ring_carrier l then e x else x) IN
            group_carrier (galois_group (k,l) h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESTRICT_PERMUTES_EQ] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN EXISTS_TAC `e:B->B` THEN
    ASM_REWRITE_TAC[ring_automorphism] THEN SIMP_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B) x IN ring_carrier l`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* An element f of the Galois group of l over k extends to an algebraic      *)
(* closure m of l: an element of the Galois group of m over k that           *)
(* restricts to f.                                                           *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_EXTEND_ALGEBRAIC_CLOSURE = prove
 (`!(h:A->B) (j:B->C) k l m f.
        ring_homomorphism (k,l) h /\
        algebraic_extension (l,m) j /\ algebraically_closed_field m /\
        f IN group_carrier (galois_group (k,l) h)
        ==> ?f'. f' IN group_carrier (galois_group (k,m) (j o h)) /\
                 !x. x IN ring_carrier l ==> f' (j x) = j (f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `algebraic_extension (l:B ring,m:C ring) ((j:B->C) o (f:B->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAIC_EXTENSION_ISOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `m:C ring`; `m:C ring`; `j:B->C`; `(j:B->C) o (f:B->B)`]
   ALGEBRAIC_CLOSURE_UNIQUE_EXPLICIT) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x. if x IN ring_carrier m then (e:C->C) x else x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_RESTRICTED_ISOMORPHISM THEN
    ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) x IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(j:B->C) x IN ring_carrier m`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A separable element of an algebraic closure l of k that every element of  *)
(* the Galois group fixes lies in the image of k: its conjugates are the     *)
(* roots of its minimal polynomial, and a separable polynomial has as many   *)
(* roots as its degree.                                                      *)
(* ------------------------------------------------------------------------- *)

let SEPARABLE_ELEMENT_FIXED_IN_BASE = prove
 (`!(h:A->B) k l x.
        algebraic_extension (k,l) h /\ algebraically_closed_field l /\
        x IN ring_carrier l /\ separable_element (k,l) h x /\
        (!f. f IN group_carrier (galois_group (k,l) h) ==> f x = x)
        ==> x IN IMAGE h (ring_carrier k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) x` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    MINIMAL_POLYNOMIAL_DEG_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`;
    `minimal_polynomial (k,l) (h:A->B) x`]
   POLY_SEPARABLE_ROOT_COUNT_EQ) THEN
  ASM_REWRITE_TAC[GSYM separable_element] THEN
  DISCH_THEN(SUBST1_TAC o SYM o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    GALOIS_GROUP_ORBIT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{(f:B->B) x | f IN group_carrier (galois_group (k,l) (h:A->B))} = {x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[GALOIS_GROUP_I; I_THM];
    REWRITE_TAC[CARD_SING]]);;

(* ------------------------------------------------------------------------- *)
(* The minimal polynomial of an element depends on the embedding of the      *)
(* base only through its values on the base.                                 *)
(* ------------------------------------------------------------------------- *)

let MINIMAL_POLYNOMIAL_EQ = prove
 (`!(h:A->B) h' k l x.
        field_extension (k,l) h /\ algebraic_over (k,l) h x /\
        (!a. a IN ring_carrier k ==> h' a = h a)
        ==> minimal_polynomial (k,l) h' x = minimal_polynomial (k,l) h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MATCH_MP_TAC MINIMAL_POLYNOMIAL_UNIQUE THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_EQ THEN EXISTS_TAC `h:A->B` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALGEBRAIC_OVER_EQ THEN EXISTS_TAC `h:A->B` THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `(:1)` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element x of l separable over k stays separable over a larger base:    *)
(* for a monomorphism w of l into m and a field k' in m whose image          *)
(* contains that of k, the image of x is separable over k'.                  *)
(* ------------------------------------------------------------------------- *)

let SEPARABLE_ELEMENT_LARGER_BASE = prove
 (`!(f:A->B) (w:B->D) (h:C->D) k l k' m x.
        field_extension (k,l) f /\ ring_monomorphism (l,m) w /\
        field_extension (k',m) h /\
        IMAGE (w o f) (ring_carrier k) SUBSET IMAGE h (ring_carrier k') /\
        x IN ring_carrier l /\ separable_element (k,l) f x
        ==> separable_element (k',m) h (w x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (m:D ring) /\ ring_monomorphism (k,l) (f:A->B) /\
    ring_monomorphism (k',m) (h:C->D)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,l) (f:A->B) /\ ring_homomorphism (l,m) (w:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(w:B->D) o (f:A->B)`; `h:C->D`; `k:A ring`; `k':C ring`; `m:D ring`]
   RING_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field_extension (k:A ring,k':C ring) e` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC SEPARABLE_ELEMENT_INTERMEDIATE THEN
  MAP_EVERY EXISTS_TAC [`e:A->C`; `k:A ring`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(w:B->D) o (f:A->B)`; `(h:C->D) o (e:A->C)`; `k:A ring`; `m:D ring`;
    `(w:B->D) x`] MINIMAL_POLYNOMIAL_EQ) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[field_extension];
      MATCH_MP_TAC SEPARABLE_ELEMENT_IMP_ALGEBRAIC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[SEPARABLE_ELEMENT_MONOMORPHIC_IMAGE]];
    DISCH_THEN(fun th -> REWRITE_TAC[separable_element; th]) THEN
    REWRITE_TAC[GSYM separable_element] THEN
    ASM_SIMP_TAC[SEPARABLE_ELEMENT_MONOMORPHIC_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* The image of the subfield generated by s under a monomorphism w lies      *)
(* in the image of a field k' under another monomorphism as soon as the      *)
(* image of s does.                                                          *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_GENERATED_IMAGE_SUBSET = prove
 (`!(w:B->D) (h:C->D) l k' m s.
        field l /\ field k' /\
        ring_monomorphism (l,m) w /\ ring_monomorphism (k',m) h /\
        s SUBSET ring_carrier l /\
        IMAGE w s SUBSET IMAGE h (ring_carrier k')
        ==> IMAGE w (ring_carrier (subfield_generated l s)) SUBSET
            IMAGE h (ring_carrier k')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `m:D ring`; `w:B->D`; `s:B->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
  EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism w from a separable extension l of kx into an algebraic     *)
(* closure m of k' that carries kx into the image of k' and whose values     *)
(* are fixed by the Galois group of m over k' has all its values in the      *)
(* image of k'.                                                              *)
(* ------------------------------------------------------------------------- *)

let SEPARABLE_HOMOMORPHISM_FIXED_IMAGE_IN_BASE = prove
 (`!(w:B->D) (h:C->D) kx l k' m.
        separable_extension (kx,l) I /\ ring_homomorphism (l,m) w /\
        algebraic_extension (k',m) h /\ algebraically_closed_field m /\
        IMAGE w (ring_carrier kx) SUBSET IMAGE h (ring_carrier k') /\
        (!f y. f IN group_carrier (galois_group (k',m) h) /\
               y IN ring_carrier l
               ==> f (w y) = w y)
        ==> IMAGE w (ring_carrier l) SUBSET IMAGE h (ring_carrier k')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SEPARABLE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (m:D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l:B ring,m:D ring) w` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC SEPARABLE_ELEMENT_FIXED_IN_BASE THEN
  EXISTS_TAC `m:D ring` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MP_TAC(ISPECL
     [`I:B->B`; `w:B->D`; `h:C->D`; `kx:B ring`; `l:B ring`; `k':C ring`;
      `m:D ring`; `y:B`] SEPARABLE_ELEMENT_LARGER_BASE) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[separable_extension]]);;

(* ------------------------------------------------------------------------- *)
(* Two embeddings e, e' of a field d over k into an algebraic closure l      *)
(* of k that agree on k are conjugate under the Galois group of l over k.    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_CONJUGATE_EMBEDDINGS = prove
 (`!(h:A->B) (c:A->D) (e:D->B) (e':D->B) k l d.
        algebraic_extension (k,l) h /\ algebraically_closed_field l /\
        field_extension (k,d) c /\
        ring_homomorphism (d,l) e /\ ring_homomorphism (d,l) e' /\
        (!x. x IN ring_carrier k ==> e (c x) = h x) /\
        (!x. x IN ring_carrier k ==> e' (c x) = h x)
        ==> ?f. f IN group_carrier (galois_group (k,l) h) /\
                !y. y IN ring_carrier d ==> e' y = f (e y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (d:D ring) /\
    ring_monomorphism (k,d) (c:A->D) /\ ring_monomorphism (k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (d:D ring,l:B ring) e /\ field_extension (d,l) (e':D->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN CONJ_TAC THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_extension (d:D ring,l:B ring) e /\
    algebraic_extension (d,l) (e':D->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:A->D`; `e:D->B`; `k:A ring`; `d:D ring`; `l:B ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ);
      MP_TAC(ISPECL [`c:A->D`; `e':D->B`; `k:A ring`; `d:D ring`; `l:B ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ)] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> r`) THEN
    MATCH_MP_TAC ALGEBRAIC_EXTENSION_EQ THEN EXISTS_TAC `h:A->B` THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`d:D ring`; `l:B ring`; `l:B ring`; `e:D->B`; `e':D->B`]
   ALGEBRAIC_CLOSURE_UNIQUE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x. if x IN ring_carrier l then (t:B->B) x else x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_RESTRICTED_ISOMORPHISM THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:A->D) x IN ring_carrier d` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER];
        ASM_MESON_TAC[]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    X_GEN_TAC `y:D` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e:D->B) y IN ring_carrier l`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Two homomorphisms j, j' from a field l into an integral domain that agree *)
(* on the fixed field of a finite group gr of automorphisms of l differ by   *)
(* an element of gr (Artin's theorem and the extensions of a homomorphism    *)
(* from a normal extension).                                                 *)
(* ------------------------------------------------------------------------- *)

let FIXED_FIELD_CONJUGATE_EMBEDDINGS = prove
 (`!(l:B ring) (m:C ring) gr (j:B->C) (j':B->C).
        field l /\ FINITE gr /\
        gr subgroup_of symmetric_group (ring_carrier l) /\
        (!f. f IN gr ==> ring_automorphism l f) /\
        integral_domain m /\
        ring_homomorphism (l,m) j /\ ring_homomorphism (l,m) j' /\
        (!x. x IN fixed_field l gr ==> j' x = j x)
        ==> ?f. f IN gr /\ !x. x IN ring_carrier l ==> j' x = j (f x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `gr:(B->B)->bool`] ARTIN_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fixed_field l (gr:(B->B)->bool) subfield_of l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
    ASM_SMT_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC
   `kb = subfield_generated l (fixed_field l (gr:(B->B)->bool))` THEN
  SUBGOAL_THEN `ring_carrier kb = fixed_field l (gr:(B->B)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "kb" THEN ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `j:B->C`; `kb:B ring`; `l:B ring`; `m:C ring`]
   GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_NORMAL) THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION] THEN
  REWRITE_TAC[BIJ; SURJ] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION (ring_carrier l) (j':B->C)` o
    CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
    ASM_REWRITE_TAC[I_THM; o_THM] THEN
    ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B`) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_galois_saved_interface;;
type_invention_error := mg_mod_galois_saved_tie;;
