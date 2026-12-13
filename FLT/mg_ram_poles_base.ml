(* ========================================================================= *)
(* Places of a function field at the poles of a function x and embeddings    *)
(* into a field of Laurent series: if a field l, finite over k(x), has at    *)
(* least [l : k(x)] embeddings into k((q)) over one embedding of k(x) that   *)
(* sends x to a series with a pole, then every place of l at which x has a   *)
(* pole is the place of one of these embeddings: the set of the elements     *)
(* whose images are power series (CURVE_POLE_PLACES_LAURENT_EMBEDDINGS).     *)
(*                                                                           *)
(* The count gives more than it asks for: with degree many extensions into   *)
(* a field m' that lies in an algebraically closed field m, the extension    *)
(* is separable and every extension into m is one of them                    *)
(* (RING_HOMOMORPHISM_EXTENSIONS_EXHAUST). The normal closure of the image   *)
(* then lies in the image of m' and is finite and Galois over the base       *)
(* (FINITE_EXTENSION_GALOIS_CLOSURE_IN_IMAGE). For m' the Laurent series     *)
(* and m an algebraic closure, the closure carries the place of the power    *)
(* series, read through the inverse of the embedding                         *)
(* (RING_MONOMORPHISM_INVERSE_ON_SUBFIELD), and in a Galois cover of the     *)
(* line the places over a point are the restrictions of one place along      *)
(* the embeddings over the line.                                             *)
(* ========================================================================= *)

let mg_ram_poles_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/riemannsurface.ml";;
needs "FLT/curvegaloiscover.ml";;
needs "FLT/modcurve_jfibres.ml";;
needs "FLT/curvenorm.ml";;
type_invention_error := true;;

let mg_ram_poles_base_saved_interface = !the_interface;;
prioritize_real();; prioritize_num();; prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The sign of a product with a positive factor.                             *)
(* ------------------------------------------------------------------------- *)

let INT_MUL_SIGN_POS = prove
 (`!b c:int. &0 < b
             ==> (b * c < &0 <=> c < &0) /\ (&0 < b * c <=> &0 < c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`b:int`; `c:int`] INT_LT_MUL) THEN
  MP_TAC(SPECL [`b:int`; `--c:int`] INT_LT_MUL) THEN
  ASM_REWRITE_TAC[INT_MUL_RNEG] THEN
  ASM_CASES_TAC `c:int = &0` THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_LT_REFL; INT_NEG_0] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A finite extension l of k with at least [l : k] extensions of g0: k ->    *)
(* m' to l, where m' lies in an algebraically closed field m by j: these     *)
(* are finitely many, there is one, l is separable over k, and every         *)
(* extension of j o g0 to l with values in m is j o f for one of them.       *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_EXTENSIONS_EXHAUST = prove
 (`!(h:A->B) (g0:A->C) (j:C->D) k l m' m.
        finite_extension (k,l) h /\ ring_homomorphism (k,m') g0 /\
        ring_monomorphism (m',m) j /\ algebraically_closed_field m /\
        extension_degree (k,l) h <=
        CARD(ring_homomorphism_extensions (k,l,m') (h,g0))
        ==> FINITE(ring_homomorphism_extensions (k,l,m') (h,g0)) /\
            ~(ring_homomorphism_extensions (k,l,m') (h,g0) = {}) /\
            separable_extension (k,l) h /\
            (!e. ring_homomorphism (l,m) e /\
                 (!x. x IN ring_carrier k ==> e(h x) = j(g0 x))
                 ==> ?f. f IN ring_homomorphism_extensions (k,l,m') (h,g0) /\
                         !y. y IN ring_carrier l ==> e y = j(f y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism (k,m) ((j:C->D) o (g0:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `m':C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `(j:C->D) o (g0:A->C)`; `k:A ring`; `l:B ring`;
                 `m:D ring`] HAS_SIZE_SEPARABLE_DEGREE) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    SEPARABLE_DEGREE_LE_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ext = ring_homomorphism_extensions (k:A ring,l:B ring,m':C ring)
                                       (h,g0)` THEN
  ABBREV_TAC
   `xs = ring_homomorphism_extensions (k:A ring,l:B ring,m:D ring)
                                      (h,(j:C->D) o (g0:A->C))` THEN
  DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:B->C. f IN ext
             ==> ring_homomorphism (l,m') f /\
                 (!x. x IN ring_carrier k ==> f((h:A->B) x) = (g0:A->C) x) /\
                 (!y. ~(y IN ring_carrier l) ==> f y = ARB)`
  (LABEL_TAC "extf") THENL
   [EXPAND_TAC "ext" THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM;
                IN_EXTENSIONAL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\f:B->C. RESTRICTION (ring_carrier l) ((j:C->D) o f)) ext
    SUBSET xs`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `f:B->C` THEN
    DISCH_TAC THEN EXPAND_TAC "xs" THEN
    MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
    ASM_REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `m':C ring` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f f':B->C.
        f IN ext /\ f' IN ext /\
        RESTRICTION (ring_carrier l) ((j:C->D) o f) =
        RESTRICTION (ring_carrier l) (j o f')
        ==> f = f'`
  (LABEL_TAC "inj") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `ring_monomorphism (m',m) (j:C->D)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `im = IMAGE (\f:B->C. RESTRICTION (ring_carrier l) ((j:C->D) o f))
               ext` THEN
  SUBGOAL_THEN `FINITE(im:(B->D)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\f:B->C. RESTRICTION (ring_carrier (l:B ring)) ((j:C->D) o f)`;
    `ext:(B->C)->bool`] FINITE_IMAGE_INJ_EQ) THEN
  MP_TAC(ISPECL
   [`\f:B->C. RESTRICTION (ring_carrier (l:B ring)) ((j:C->D) o f)`;
    `ext:(B->C)->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`im:(B->D)->bool`; `xs:(B->D)->bool`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `CARD(ext:(B->C)->bool) = separable_degree (k,l) (h:A->B) /\
    separable_degree (k,l) h = extension_degree (k,l) h`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`CARD(ext:(B->C)->bool) <= separable_degree (k,l) (h:A->B)`;
      `separable_degree (k,l) (h:A->B) <= extension_degree (k,l) h`;
      `extension_degree (k,l) (h:A->B) <= CARD(ext:(B->C)->bool)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e':B->D. e' IN xs
              ==> ?f:B->C. f IN ext /\
                           e' = RESTRICTION (ring_carrier l) ((j:C->D) o f)`
  (LABEL_TAC "onto") THENL
   [SUBGOAL_THEN `im:(B->D)->bool = xs` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "im" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `extension_degree (k,l) (h:A->B) <= CARD(ext:(B->C)->bool)` THEN
    FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[CARD_CLAUSES; LE] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      SEPARABLE_DEGREE_EQ_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    X_GEN_TAC `e:B->D` THEN STRIP_TAC THEN
    USE_THEN "onto"
     (MP_TAC o SPEC `RESTRICTION (ring_carrier l) (e:B->D)`) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "xs" THEN
      MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->C` THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Under the same count the normal closure of the image of l in m lies in    *)
(* the image of m' and is finite and Galois over k: it is generated by the   *)
(* images of l under the extensions, all of which pass through m', and by    *)
(* separable elements.                                                       *)
(* ------------------------------------------------------------------------- *)

let FINITE_EXTENSION_GALOIS_CLOSURE_IN_IMAGE = prove
 (`!(h:A->B) (g0:A->C) (j:C->D) k l m' m f0.
        finite_extension (k,l) h /\ ring_homomorphism (k,m') g0 /\
        ring_monomorphism (m',m) j /\ algebraically_closed_field m /\
        extension_degree (k,l) h <=
        CARD(ring_homomorphism_extensions (k,l,m') (h,g0)) /\
        field m' /\ f0 IN ring_homomorphism_extensions (k,l,m') (h,g0)
        ==> ?t. t subfield_of m /\
                t SUBSET IMAGE j (ring_carrier m') /\
                (!e. ring_homomorphism (l,m) e /\
                     (!x. x IN ring_carrier k ==> e(h x) = j(g0 x))
                     ==> IMAGE e (ring_carrier l) SUBSET t) /\
                finite_extension (k,subfield_generated m t) ((j o f0) o h) /\
                galois_extension (k,subfield_generated m t) ((j o f0) o h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `g0:A->C`; `j:C->D`; `k:A ring`; `l:B ring`;
                 `m':C ring`; `m:D ring`]
    RING_HOMOMORPHISM_EXTENSIONS_EXHAUST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ext = ring_homomorphism_extensions (k:A ring,l:B ring,m':C ring)
                                       (h,g0)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "exh")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (m',m) (j:C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->C. f IN ext
             ==> ring_homomorphism (l,m') f /\
                 (!x. x IN ring_carrier k ==> f((h:A->B) x) = (g0:A->C) x)`
  (LABEL_TAC "extf") THENL
   [EXPAND_TAC "ext" THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->C. f IN ext
             ==> ring_homomorphism (l,m) ((j:C->D) o f) /\
                 ring_monomorphism (l,m) (j o f) /\
                 (!x. x IN ring_carrier k
                      ==> (j o f) ((h:A->B) x) = j((g0:A->C) x))`
  (LABEL_TAC "extj") THENL
   [X_GEN_TAC `f:B->C` THEN DISCH_TAC THEN
    USE_THEN "extf" (MP_TAC o SPEC `f:B->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ r ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `m':C ring` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ASM_SIMP_TAC[o_THM]];
    ALL_TAC] THEN
  USE_THEN "extj" (MP_TAC o SPEC `f0:B->C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f0g"))) THEN
  MP_TAC(ISPECL [`h:A->B`; `(j:C->D) o (f0:B->C)`; `k:A ring`; `l:B ring`;
                 `m:D ring`] FINITE_EXTENSION_NORMAL_CLOSURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "f0g" (fun th -> SIMP_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:D->bool` MP_TAC) THEN
  ABBREV_TAC
   `nn = subfield_generated (m:D ring)
          (IMAGE (((j:C->D) o (f0:B->C)) o (h:A->B)) (ring_carrier k)
           UNION s)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sfin") (CONJUNCTS_THEN2
   (LABEL_TAC "sel") (CONJUNCTS_THEN2 (LABEL_TAC "clos")
     (CONJUNCTS_THEN2 (LABEL_TAC "nfin") (LABEL_TAC "nnorm"))))) THEN
  EXISTS_TAC `ring_carrier (nn:D ring)` THEN
  SUBGOAL_THEN `subfield_generated m (ring_carrier nn) = (nn:D ring)`
  SUBST1_TAC THENL
   [EXPAND_TAC "nn" THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "nn" THEN MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    EXPAND_TAC "nn" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN X_GEN_TAC `x:A` THEN
        DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:D` THEN DISCH_TAC THEN
        USE_THEN "sel" (MP_TAC o SPEC `z:D`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:B->D` (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC)))) THEN
        USE_THEN "exh" (MP_TAC o SPEC `e:B->D`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `f:B->C` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `(f:B->C) y0` THEN ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
      EXISTS_TAC `m':C ring` THEN ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[galois_extension] THEN
  MP_TAC(ISPECL [`((j:C->D) o (f0:B->C)) o (h:A->B)`; `k:A ring`;
                 `m:D ring`; `s:D->bool`]
    SEPARABLE_EXTENSION_GENERATED_BY_SEPARABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:D` THEN DISCH_TAC THEN
    USE_THEN "sel" (MP_TAC o SPEC `z:D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B->D` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y0:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))))) THEN
    USE_THEN "exh" (MP_TAC o SPEC `e:B->D`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B->C` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "extj" (MP_TAC o SPEC `f:B->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:D ring`; `((j:C->D) o (f:B->C)) o (h:A->B)`;
      `((j:C->D) o (f0:B->C)) o (h:A->B)`; `(j:C->D) ((f:B->C) y0)`]
     SEPARABLE_ELEMENT_EQ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        GEN_REWRITE_TAC (BINOP_CONV) [o_THM] THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`m':C ring`] THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `(j:C->D) o (f:B->C)`; `k:A ring`; `l:B ring`;
                   `m:D ring`; `y0:B`]
      SEPARABLE_ELEMENT_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "sep" MP_TAC THEN REWRITE_TAC[separable_extension] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN MP_TAC(MATCH_MP SEPARABLE_IMP_FIELD_EXTENSION th)) THEN
  REWRITE_TAC[field_extension] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED o
             CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A monomorphism j of r into r' has an inverse on every subfield t of r'    *)
(* inside its image, and that inverse is a homomorphism of the field of t    *)
(* into r.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RING_MONOMORPHISM_INVERSE_ON_SUBFIELD = prove
 (`!(j:A->B) r r' t.
        ring_monomorphism (r,r') j /\ t subfield_of r' /\
        t SUBSET IMAGE j (ring_carrier r)
        ==> ?j'. ring_homomorphism (subfield_generated r' t,r) j' /\
                 (!y. y IN ring_carrier r /\ j y IN t ==> j'(j y) = y) /\
                 (!z. z IN t ==> j' z IN ring_carrier r /\ j(j' z) = z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `j' = \z:B. @y:A. y IN ring_carrier r /\ (j:A->B) y = z` THEN
  SUBGOAL_THEN `!y:A. y IN ring_carrier r ==> (j':B->A) ((j:A->B) y) = y`
  (LABEL_TAC "inva") THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN EXPAND_TAC "j'" THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `y':A` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_monomorphism (r,r') (j:A->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN t ==> (j':B->A) z IN ring_carrier r /\ (j:A->B) (j' z) = z`
  (LABEL_TAC "invb") THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?y:A. y IN ring_carrier r /\ z = (j:A->B) y`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(t:B->bool) SUBSET IMAGE (j:A->B) (ring_carrier r)` THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `j':B->A` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ring_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_1];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_neg r' (x:B) = (j:A->B) (ring_neg r ((j':B->A) x))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_NEG]; ASM_SIMP_TAC[RING_NEG]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add r' (x:B) y =
      (j:A->B) (ring_add r ((j':B->A) x) (j' y))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]; ASM_SIMP_TAC[RING_ADD]];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul r' (x:B) y =
      (j:A->B) (ring_mul r ((j':B->A) x) (j' y))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]; ASM_SIMP_TAC[RING_MUL]]]);;

(* ------------------------------------------------------------------------- *)
(* The places at the poles of x, with an algebraic closure m of the field    *)
(* of Laurent series given. The closure nn of the image of l is Galois       *)
(* over the image of k(x); the inverse jv of jm on nn gives its place W0     *)
(* of the power series; 1/x has a zero at W0 and at the place w, and the     *)
(* places of l over that zero are the restrictions of W0 along the           *)
(* embeddings of l into nn over k(1/x) = k(x), which are jm o ps.            *)
(* ------------------------------------------------------------------------- *)

let mgrpb_lz = inst [`:((1->num)->A)#((1->num)->A)->bool`,`:Z`];;

let CURVE_POLE_PLACES_LAURENT_EMBEDDINGS_GEN = prove
 (`!(k:A ring) (m:C ring) jm.
        algebraic_extension (laurent_field k,m) jm /\
        algebraically_closed_field m
        ==> !(l:B ring) h x g0.
                algebraically_closed_field k /\ field_extension (k,l) h /\
                x IN ring_carrier l /\
                finite_extension
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I /\
                ring_homomorphism
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),
                  laurent_field k) g0 /\
                (!c. c IN ring_carrier k ==> g0 (h c) = laurent_const k c) /\
                laurent_ord k (g0 x) < &0 /\
                extension_degree
                 (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                 I <=
                CARD (ring_homomorphism_extensions
                       (subfield_generated l
                         (x INSERT IMAGE h (ring_carrier k)),l,
                        laurent_field k) (I,g0))
                ==> !w. curve_place (k,l) h w /\ curve_ord l w x < &0
                        ==> ?ps. ps IN ring_homomorphism_extensions
                                        (subfield_generated l
                                          (x INSERT IMAGE h (ring_carrier k)),
                                         l,laurent_field k) (I,g0) /\
                                 w = {y | y IN ring_carrier l /\
                                          (y = ring_0 l \/
                                           &0 <= laurent_ord k (ps y))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kx = subfield_generated (l:B ring)
          (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  ABBREV_TAC
   `ext = ring_homomorphism_extensions
           (kx:B ring,l:B ring,laurent_field (k:A ring)) (I,g0)` THEN
  STRIP_TAC THEN X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (m:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring) /\ ring_homomorphism (k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (laurent_field (k:A ring)) /\
    ring_homomorphism (k,laurent_field k) (laurent_const k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD; LAURENT_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (laurent_field (k:A ring),m:C ring) jm`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord (l:B ring) w x < &0` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0; INT_LT_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field (kx:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier kx /\
    (!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier kx) /\
    IMAGE h (ring_carrier k) SUBSET ring_carrier l /\
    ring_inv l x IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; SUBSET; FORALL_IN_IMAGE] THEN
    EXPAND_TAC "kx" THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    TRY(MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN) THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; mgrpb_lz `g0:B->Z`; mgrpb_lz `jm:Z->C`; `kx:B ring`;
    `l:B ring`; `laurent_field (k:A ring)`; `m:C ring`]
   RING_HOMOMORPHISM_EXTENSIONS_EXHAUST) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "extfin") (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "exh")))) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC (mgrpb_lz `ps0:B->Z`)) THEN
  SUBGOAL_THEN
   `!ps. ps IN ext
         ==> ring_homomorphism (l:B ring,laurent_field (k:A ring)) ps /\
             (!y. y IN ring_carrier kx ==> ps y = g0 y)`
  (LABEL_TAC "extf") THENL
   [EXPAND_TAC "ext" THEN
    REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; I_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; mgrpb_lz `g0:B->Z`; mgrpb_lz `jm:Z->C`; `kx:B ring`;
    `l:B ring`; `laurent_field (k:A ring)`; `m:C ring`;
    mgrpb_lz `ps0:B->Z`] FINITE_EXTENSION_GALOIS_CLOSURE_IN_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM; I_O_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "tim") (CONJUNCTS_THEN2 (LABEL_TAC "clos")
     MP_TAC)))) THEN
  ABBREV_TAC (mgrpb_lz `jj:B->C = (jm:Z->C) o (ps0:B->Z)`) THEN
  ABBREV_TAC `nn = subfield_generated (m:C ring) t` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nfin") (LABEL_TAC "ngal")) THEN
  SUBGOAL_THEN `field (nn:C ring)` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `t = ring_carrier (nn:C ring)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "nn" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!e:B->C. ring_homomorphism (l,m) e /\
              IMAGE e (ring_carrier l) SUBSET ring_carrier nn
              ==> ring_homomorphism (l,nn) e) /\
    (!e:B->C. ring_homomorphism (l,nn) e ==> ring_homomorphism (l,m) e)`
  (CONJUNCTS_THEN2 (LABEL_TAC "into1") (LABEL_TAC "into2")) THENL
   [CONJ_TAC THEN GEN_TAC THEN EXPAND_TAC "nn" THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz `ring_homomorphism (l:B ring,m:C ring) (jj:B->C) /\
        (!y. y IN ring_carrier (kx:B ring)
             ==> jj y = (jm:Z->C) (g0 y))`)
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "jj" THEN REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "clos" (MP_TAC o SPEC `jj:B->C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l:B ring,nn:C ring) jj /\
    ring_monomorphism (l,nn) jj`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "into1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  ABBREV_TAC `hm:A->C = jm o laurent_const (k:A ring)` THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:A ring,m:C ring) hm /\
    (!c. c IN ring_carrier k ==> (jj:B->C) ((h:A->B) c) = hm c)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hm" THEN REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,nn:C ring) hm` ASSUME_TAC THENL
   [REWRITE_TAC[field_extension] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(jj:B->C) o (h:A->B)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [mgrpb_lz `jm:Z->C`; `laurent_field (k:A ring)`;
                 `m:C ring`; `ring_carrier (nn:C ring)`]
    RING_MONOMORPHISM_INVERSE_ON_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN (mgrpb_lz `jv:C->Z`) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv1") (LABEL_TAC "inv2")))) THEN
  SUBGOAL_THEN
   (mgrpb_lz `!y:B. y IN ring_carrier l
              ==> (jv:C->Z) ((jj:B->C) y) = (ps0:B->Z) y`)
  (LABEL_TAC "invjj") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN (mgrpb_lz `(jj:B->C) y = (jm:Z->C) ((ps0:B->Z) y)`)
    ASSUME_TAC THENL
     [EXPAND_TAC "jj" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
    USE_THEN "inv1" (MP_TAC o SPEC (mgrpb_lz `(ps0:B->Z) y`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> jv ((hm:A->C) c) = laurent_const (k:A ring) c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(hm:A->C) c IN ring_carrier nn` MP_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    EXPAND_TAC "hm" THEN REWRITE_TAC[o_THM] THEN DISCH_TAC THEN
    USE_THEN "inv1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpb_lz `(jj:B->C) x IN ring_carrier nn /\ ~(jj x = ring_0 nn) /\
        (jv:C->Z) (jj x) = (g0:B->Z) x`)
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPECL [`l:B ring`; `nn:C ring`; `jj:B->C`; `x:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `nn:C ring`; `hm:A->C`; mgrpb_lz `jv:C->Z`;
                 `(jj:B->C) x`]
    LAURENT_EMBEDDING_CURVE_PLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `W0 = {y:C | y IN ring_carrier nn /\
                (y = ring_0 nn \/
                 &0 <= laurent_ord (k:A ring) (jv y))}` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ordrel")))) THEN
  SUBGOAL_THEN `curve_ord (nn:C ring) W0 ((jj:B->C) x) < &0`
  ASSUME_TAC THENL
   [USE_THEN "ordrel" (MP_TAC o SPEC `(jj:B->C) x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&d:int`; `curve_ord (nn:C ring) W0 ((jj:B->C) x)`]
      INT_MUL_SIGN_POS) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
    UNDISCH_TAC `laurent_ord (k:A ring) (g0 (x:B)) < &0` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `t1 = (jj:B->C) (ring_inv l x)` THEN
  SUBGOAL_THEN `(t1:C) IN ring_carrier nn` ASSUME_TAC THENL
   [EXPAND_TAC "t1" THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < curve_ord (nn:C ring) W0
          (ring_sub nn t1 ((hm:A->C) (ring_0 k)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(hm:A->C) (ring_0 k) = ring_0 nn` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_SMT_TAC[field_extension; ring_monomorphism];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    MP_TAC(ISPECL [`l:B ring`; `nn:C ring`; `jj:B->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nn:C ring`; `hm:A->C`; `W0:C->bool`;
                   `(jj:B->C) x`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `curve_ord (nn:C ring) W0 ((jj:B->C) x) < &0` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (l:B ring)
     (ring_inv l x INSERT IMAGE (h:A->B) (ring_carrier k)) = kx`
  ASSUME_TAC THENL
   [EXPAND_TAC "kx" THEN MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:B. IMAGE (h:A->B) (ring_carrier k) SUBSET
            ring_carrier(subfield_generated l
                          (u INSERT IMAGE h (ring_carrier k)))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `x = ring_inv l (ring_inv l (x:B))`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
       [CONV_TAC SYM_CONV THEN REWRITE_TAC[RING_INV_INV_EQ] THEN
        ASM_SMT_TAC[FIELD_UNIT];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  ABBREV_TAC
   `kn = subfield_generated (nn:C ring)
          (t1 INSERT IMAGE (hm:A->C) (ring_carrier (k:A ring)))` THEN
  SUBGOAL_THEN
   `IMAGE (jj:B->C) (IMAGE (h:A->B) (ring_carrier k)) =
    IMAGE (hm:A->C) (ring_carrier k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->C) x = f' x) ==> IMAGE f s = IMAGE f' s`) THEN
    REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `nn:C ring`; `jj:B->C`;
    `ring_inv l (x:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
   SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; IMAGE_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  USE_THEN "nfin" (ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field_extension (kn:C ring,nn:C ring) I` ASSUME_TAC THENL
   [EXPAND_TAC "kn" THEN REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`jj:B->C`; `I:C->C`; `kx:B ring`; `kn:C ring`; `nn:C ring`]
    GALOIS_EXTENSION_EQ_IMAGE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `!e:B->C. ring_homomorphism (l,nn) e /\
             (!c. c IN ring_carrier k ==> e((h:A->B) c) = (hm:A->C) c) /\
             e(ring_inv l x) = t1
             ==> !y. y IN ring_carrier kx ==> e y = (jj:B->C) y`
  (LABEL_TAC "agree") THENL
   [X_GEN_TAC `e:B->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`e:B->C`; `jj:B->C`; `l:B ring`; `nn:C ring`;
      `ring_inv l (x:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
     RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e:B->C. ring_homomorphism (l,nn) e /\
             (!c. c IN ring_carrier k ==> e((h:A->B) c) = (hm:A->C) c) /\
             e(ring_inv l x) = t1
             ==> algebraic_extension (l,nn) e`
  (LABEL_TAC "alg") THENL
   [X_GEN_TAC `e:B->C` THEN DISCH_TAC THEN
    USE_THEN "agree" (MP_TAC o SPEC `e:B->C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
    MP_TAC(ISPECL [`I:B->B`; `e:B->C`; `kx:B ring`; `l:B ring`; `nn:C ring`]
      ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[field_extension] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    REWRITE_TAC[I_O_ID] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN `algebraic_extension (kx:B ring,nn:C ring) e` MP_TAC THENL
       [ALL_TAC; SIMP_TAC[th]]) THEN
    MATCH_MP_TAC ALGEBRAIC_EXTENSION_EQ THEN EXISTS_TAC `jj:B->C` THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `nn:C ring`; `h:A->B`; `hm:A->C`;
    `ring_inv l (x:B)`; `t1:C`; `ring_0 (k:A ring)`; `jj:B->C`;
    `W0:C->bool`] CURVE_GALOIS_COVER_PLACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:B->bool` o el 2 o CONJUNCTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B) (ring_0 k) = ring_0 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `curve_ord (l:B ring) w x < &0` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B->C` STRIP_ASSUME_TAC) THEN
  USE_THEN "agree" (MP_TAC o SPEC `e:B->C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "exh" (MP_TAC o SPEC `e:B->C`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "into2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (mgrpb_lz `f:B->Z`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
  ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "W0" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `(e:B->C) y IN ring_carrier nn` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `nn:C ring`; `e:B->C`; `y:B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN (mgrpb_lz `(jv:C->Z) ((e:B->C) y) = (f:B->Z) y`)
  SUBST1_TAC THENL
   [SUBGOAL_THEN (mgrpb_lz `(e:B->C) y = (jm:Z->C) ((f:B->Z) y)`)
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "inv1" (MP_TAC o SPEC (mgrpb_lz `(f:B->Z) y`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The places at the poles of x are the places of the embeddings.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_POLE_PLACES_LAURENT_EMBEDDINGS = prove
 (`!(k:A ring) (l:B ring) h x g0.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        ring_homomorphism
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),
          laurent_field k) g0 /\
        (!c. c IN ring_carrier k ==> g0 (h c) = laurent_const k c) /\
        laurent_ord k (g0 x) < &0 /\
        extension_degree
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I <=
        CARD (ring_homomorphism_extensions
               (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l,
                laurent_field k) (I,g0))
        ==> !w. curve_place (k,l) h w /\ curve_ord l w x < &0
                ==> ?ps. ps IN ring_homomorphism_extensions
                                (subfield_generated l
                                  (x INSERT IMAGE h (ring_carrier k)),l,
                                 laurent_field k) (I,g0) /\
                         w = {y | y IN ring_carrier l /\
                                  (y = ring_0 l \/
                                   &0 <= laurent_ord k (ps y))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `laurent_field (k:A ring)`
    ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP CURVE_POLE_PLACES_LAURENT_EMBEDDINGS_GEN th)) THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_ram_poles_base_saved_interface;;
type_invention_error := mg_ram_poles_base_saved_tie;;
