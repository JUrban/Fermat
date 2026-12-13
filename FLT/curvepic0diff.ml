(* ========================================================================= *)
(* Differentials of curves under correspondences and constant field          *)
(* extension. Let l be a function field of one variable over an              *)
(* algebraically closed field k of characteristic 0 (curve_over,             *)
(* curvekahler.ml).                                                          *)
(*                                                                           *)
(* For a constant field extension kE of k with function fields lE of l and   *)
(* lE' of l' and a correspondence given by ja and jb from l to l'            *)
(* (curvedifflifts.ml), base change iF of differentials from l to lE         *)
(* commutes with the trace-pullback correspondence (curvedifftrace.ml), is   *)
(* injective, sends regular differentials to regular ones, and the regular   *)
(* differentials of lE lie in the kE-span of the base change of those of l   *)
(* (CURVE_DIFFERENTIAL_CORRESPONDENCE_CONSTANT_FIELD_EXTENSION). Route: the  *)
(* four parts are local lemmas; the span part compares dimensions, the genus *)
(* being invariant under the base change (curvebcderiv.ml), with base-change *)
(* independence of a basis f.d(t0) (curvebcplaces.ml). No new constants.     *)
(* ========================================================================= *)

needs "FLT/curvebcderiv.ml";;
needs "FLT/curvezeros.ml";;
needs "FLT/curvetracediff.ml";;
needs "FLT/curveresthm.ml";;
needs "FLT/curvedifftrace.ml";;
needs "FLT/curvedifflifts.ml";;
needs "FLT/curvemaps.ml";;
needs "FLT/curvecfext.ml";;
needs "FLT/curvebcreduction.ml";;
needs "FLT/curvebcdivisible.ml";;
needs "FLT/curvebcliesover.ml";;
needs "FLT/curveconstfieldext.ml";;

(* Pullback of f.d(t) along a commuting square of ring maps (helper of the   *)
(* main theorem).                                                            *)
let KAHLER_PULLBACK_SQUARE_SMUL_D = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) g t.
        field_extension (k,l) h /\ ring_homomorphism (k',l') h' /\
        ring_homomorphism (k,k') i /\ ring_homomorphism (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        g IN ring_carrier l /\ t IN ring_carrier l
        ==> kahler_lift (k,l) h
             (FST(kahler_module (k',l') h'),
              \a y. SND(kahler_module (k',l') h') (j a) y)
             (\z. kahler_d (k',l') h' (j z))
             (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)) =
            SND(kahler_module (k',l') h') (j g)
             (kahler_d (k',l') h' (j t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                 `h':C->D`; `i:A->C`; `j:B->D`] KAHLER_BASE_CHANGE_MAP_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]);;

(* Pullback of a regular differential a.d(x) along a map of function fields  *)
(* over a perfect field is regular at every place (helper of the main        *)
(* theorem).                                                                 *)
let CURVE_PULLBACK_D_REGULAR = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) x0 y0
    (om:(B->B)->bool) a x w.
        perfect_field k' /\
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        ring_homomorphism (k,k') i /\ ring_homomorphism (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        x0 IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
        y0 IN ring_carrier l' /\
        finite_extension
         (subfield_generated l' (y0 INSERT IMAGE h' (ring_carrier k')),l') I /\
        a IN ring_carrier l /\ x IN ring_carrier l /\
        om = SND(kahler_module (k,l) h) a (kahler_d (k,l) h x) /\
        (!v. curve_place (k,l) h v
             ==> ?f. f IN v /\
                     om = SND(kahler_module (k,l) h) f
                           (kahler_d (k,l) h (curve_uniformizer l v))) /\
        curve_place (k',l') h' w
        ==> ?f. f IN w /\
                SND(kahler_module (k',l') h') (j a)
                 (kahler_d (k',l') h' (j x)) =
                SND(kahler_module (k',l') h') f
                 (kahler_d (k',l') h' (curve_uniformizer l' w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `field_extension (k',l') (h':C->D)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k',l') (h':C->D) w`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_UNIFORMIZER o
    check (fun th -> concl th = `curve_place (k',l') (h':C->D) w`)) THEN
  ABBREV_TAC `t = curve_uniformizer l' (w:D->bool)` THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `y0:D`; `w:D->bool`;
                 `t:D`] CURVE_UNIFORMIZER_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D1:D->D` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DERIVATION_RING_MODULE] o
    check (fun th -> concl th =
      `derivation (k',l') (h':C->D) (ring_module l') D1`)) THEN
  SUBGOAL_THEN
   `!b z. b IN w /\ z IN w
          ==> ring_mul l' b ((D1:D->D) z) IN w /\
              SND(kahler_module (k',l') (h':C->D)) b (kahler_d (k',l') h' z) =
              SND(kahler_module (k',l') h') (ring_mul l' b (D1 z))
               (kahler_d (k',l') h' t)`
  (LABEL_TAC "mul") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b:D) IN ring_carrier l' /\ (z:D) IN ring_carrier l'`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `y0:D`; `w:D->bool`;
                   `t:D`; `kahler_d (k',l') (h':C->D) z`]
      CURVE_KAHLER_COEFF_SMUL_UNIFORMIZER) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER; FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC KAHLER_MODULE_MUL_SMUL THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER];
    ALL_TAC] THEN
  ASM_CASES_TAC `!f. f IN ring_carrier l ==> (j:B->D) f IN w` THENL
   [USE_THEN "mul" (MP_TAC o SPECL [`(j:B->D) a`; `(j:B->D) x`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    EXISTS_TAC `ring_mul l' ((j:B->D) a) ((D1:D->D) (j x))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `x0:B`; `w:D->bool`] CURVE_PLACE_PREIMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `c IN ring_carrier (k:A ring)` THEN
      UNDISCH_TAC `ring_homomorphism (k,k') (i:A->C)` THEN
      REWRITE_TAC[ring_homomorphism] THEN SET_TAC[];
      ASM_SMT_TAC[]];
    DISCH_TAC] THEN
  ABBREV_TAC `v = {y | y IN ring_carrier l /\ (j:B->D) y IN w}` THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `curve_place (k,l) (h:A->B) v`))
      THEN
  DISCH_THEN(X_CHOOSE_THEN `fu:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `tv = curve_uniformizer l (v:B->bool)` THEN
  SUBGOAL_THEN
   `fu IN ring_carrier l /\ (j:B->D) fu IN w /\
    tv IN ring_carrier l /\ (j:B->D) tv IN w`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(fu:B) IN v` THEN UNDISCH_TAC `(tv:B) IN v` THEN
    EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(kahler_module (k',l') h') ((j:B->D) a) (kahler_d (k',l') (h':C->D) (j
       x)) =
    SND(kahler_module (k',l') h') (j fu) (kahler_d (k',l') h' (j tv))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `a:B`; `x:B`]
      KAHLER_PULLBACK_SQUARE_SMUL_D) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `fu:B`; `tv:B`]
      KAHLER_PULLBACK_SQUARE_SMUL_D) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "mul" (MP_TAC o SPECL [`(j:B->D) fu`; `(j:B->D) tv`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `ring_mul l' ((j:B->D) fu) ((D1:D->D) (j tv))` THEN
  ASM_REWRITE_TAC[]);;

(* The correspondence maps are ja and jb with structure maps ja o h and jaE  *)
(* o hE, the base change of differentials is kahler_lift along iF, the       *)
(* regular differentials are the set form of curvekahlerrr.ml and the span   *)
(* is submodule_generated kE; the four parts (trace-pullback, injective,     *)
(* regular, span) are local lemmas with the field-extension,                 *)
(* finite-generation, sum, family and independence helpers.                  *)
let CURVE_DIFFERENTIAL_CORRESPONDENCE_CONSTANT_FIELD_EXTENSION =
  let CURVE_BASE_CHANGE_KAHLER_REGULAR = prove
 (`!k l kE lE (h:A->B) (i:A->D) (hE:D->E) (iF:B->E) x0 y0 om w.
        perfect_field kE /\
        field_extension (k,l) h /\ field_extension (kE,lE) hE /\
        ring_homomorphism (k,kE) i /\ ring_homomorphism (l,lE) iF /\
        (!c. c IN ring_carrier k ==> iF(h c) = hE(i c)) /\
        transcendental_over (k,l) h x0 /\
        finite_extension
         (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
        y0 IN ring_carrier lE /\
        finite_extension
         (subfield_generated lE (y0 INSERT IMAGE hE (ring_carrier kE)),lE) I /\
        om IN group_carrier(FST(kahler_module (k,l) h)) /\
        (!v. curve_place (k,l) h v
             ==> ?f. f IN v /\
                     om = SND(kahler_module (k,l) h) f
                           (kahler_d (k,l) h (curve_uniformizer l v))) /\
        curve_place (kE,lE) hE w
        ==> ?f. f IN w /\
                kahler_lift (k,l) h
                 (FST(kahler_module (kE,lE) hE),
                  \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                 (\z. kahler_d (kE,lE) hE (iF z)) om =
                SND(kahler_module (kE,lE) hE) f
                 (kahler_d (kE,lE) hE (curve_uniformizer lE w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?v0. curve_place (k,l) (h:A->B) v0` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_EXISTS_FUNCTION_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `curve_place (k,l) (h:A->B) v0`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v0:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k,l) (h:A->B) v0`)) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier l /\
                curve_uniformizer l (v0:B->bool) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_lift (k:A ring,l:B ring) (h:A->B)
     (FST(kahler_module (kE,lE) hE),
      \a y. SND(kahler_module (kE,lE) hE) ((iF:B->E) a) y)
     (\z. kahler_d (kE,lE) (hE:D->E) (iF z)) (om:(B->B)->bool) =
    SND(kahler_module (kE,lE) hE) (iF a)
     (kahler_d (kE,lE) hE (iF(curve_uniformizer l (v0:B->bool))))`
  SUBST1_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) o
      check (fun th -> is_eq(concl th) && lhs(concl th) = `om:(B->B)->bool`))
          THEN
    MATCH_MP_TAC KAHLER_PULLBACK_SQUARE_SMUL_D THEN
    EXISTS_TAC `i:A->D` THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kE:D ring`; `lE:E ring`; `h:A->B`;
                 `hE:D->E`; `i:A->D`; `iF:B->E`; `x0:B`; `y0:E`;
                 `om:(B->B)->bool`; `a:B`; `curve_uniformizer l (v0:B->bool)`;
                 `w:E->bool`] CURVE_PULLBACK_D_REGULAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
    REWRITE_TAC[]]) in
  let pl_fe = prove
 (`!l m (f:X->Y). field l /\ field m /\ ring_homomorphism (l,m) f
                  ==> field_extension (l,m) f`,
  (* Library/fieldtheory.ml *)
  MATCH_ACCEPT_TAC FIELD_HOMOMORPHISM_IMP_EXTENSION) in
  let PL_PA = prove
 (`!k l l' kE lE lE' (h:A->B) (ja:B->C) (jb:B->C) (i:A->D) (hE:D->E)
   (iF:B->E) (jaE:E->G) (jbE:E->G) (iF':C->G).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?t. transcendental_over (k,l) h t /\
             finite_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        field_extension (k,l') (ja o h) /\ curve_over (k,l') (ja o h) /\
        (?t. transcendental_over (k,l') (ja o h) t /\
             finite_extension
              (subfield_generated l'
                (t INSERT IMAGE (ja o h) (ring_carrier k)),l')
              I) /\
        ring_homomorphism (l,l') ja /\ ring_homomorphism (l,l') jb /\
        (!x. x IN ring_carrier k ==> ja(h x) = jb(h x)) /\
        algebraic_extension (l,l') ja /\ algebraic_extension (l,l') jb /\
        algebraically_closed_field kE /\ field_extension (k,kE) i /\
        field_extension (kE,lE) hE /\ curve_over (kE,lE) hE /\
        (?t. transcendental_over (kE,lE) hE t /\
             finite_extension
              (subfield_generated lE (t INSERT IMAGE hE (ring_carrier kE)),
               lE)
              I) /\
        ring_homomorphism (l,lE) iF /\
        (!x. x IN ring_carrier k ==> iF(h x) = hE(i x)) /\
        subfield_generated lE
         (IMAGE hE (ring_carrier kE) UNION IMAGE iF (ring_carrier l)) = lE /\
        field_extension (kE,lE') (jaE o hE) /\
        curve_over (kE,lE') (jaE o hE) /\
        (?t. transcendental_over (kE,lE') (jaE o hE) t /\
             finite_extension
              (subfield_generated lE'
                (t INSERT IMAGE (jaE o hE) (ring_carrier kE)),lE')
              I) /\
        ring_homomorphism (l',lE') iF' /\
        (!x. x IN ring_carrier k ==> iF'(ja(h x)) = jaE(hE(i x))) /\
        subfield_generated lE'
         (IMAGE (jaE o hE) (ring_carrier kE) UNION
          IMAGE iF' (ring_carrier l')) = lE' /\
        ring_homomorphism (lE,lE') jaE /\ ring_homomorphism (lE,lE') jbE /\
        (!x. x IN ring_carrier kE ==> jaE(hE x) = jbE(hE x)) /\
        (!x. x IN ring_carrier l ==> jaE(iF x) = iF'(ja x)) /\
        (!x. x IN ring_carrier l ==> jbE(iF x) = iF'(jb x)) /\
        algebraic_extension (lE,lE') jaE /\ algebraic_extension (lE,lE') jbE
        ==> (!om. om IN group_carrier(FST(kahler_module (k,l) h))
              ==> kahler_lift (k,l) h
                   (FST(kahler_module (kE,lE) hE),
                    \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                   (\z. kahler_d (kE,lE) hE (iF z))
                   (curve_differential_trace (k,l,l') h ja
                     (kahler_lift (k,l) h
                       (FST(kahler_module (k,l') (jb o h)),
                        \a y. SND(kahler_module (k,l') (jb o h)) (jb a) y)
                       (\z. kahler_d (k,l') (jb o h) (jb z)) om)) =
                  curve_differential_trace (kE,lE,lE') hE jaE
                   (kahler_lift (kE,lE) hE
                     (FST(kahler_module (kE,lE') (jbE o hE)),
                      \a y. SND(kahler_module (kE,lE') (jbE o hE)) (jbE a) y)
                     (\z. kahler_d (kE,lE') (jbE o hE) (jbE z))
                     (kahler_lift (k,l) h
                       (FST(kahler_module (kE,lE) hE),
                        \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                       (\z. kahler_d (kE,lE) hE (iF z)) om)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (MP_TAC o ASSUME)
   [`field_extension (k:A ring,l:B ring) h`;
    `field_extension (k:A ring,l':C ring) ((ja:B->C) o (h:A->B))`;
    `field_extension (k:A ring,kE:D ring) i`;
    `field_extension (kE:D ring,lE:E ring) hE`;
    `field_extension (kE:D ring,lE':G ring) ((jaE:E->G) o (hE:D->E))`] THEN
  REWRITE_TAC[field_extension] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_char (l:B ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (kE:D ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (lE:E ring) = 0` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,l':C ring) ja /\
                field_extension (lE:E ring,lE':G ring) jaE`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[pl_fe]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (l:B ring,l':C ring) ja` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`;
      `(ja:B->C) o (h:A->B)`; `ja:B->C`] CURVE_MAP_FINITE_OF_TRANSCENDENTAL)
          THEN
    ASM_REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (lE:E ring,lE':G ring) jaE` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`kE:D ring`; `lE:E ring`; `lE':G ring`; `hE:D->E`;
      `(jaE:E->G) o (hE:D->E)`; `jaE:E->G`]
      CURVE_MAP_FINITE_OF_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `kE:D ring`; `lE:E ring`;
   `lE':G ring`; `h:A->B`; `ja:B->C`; `jb:B->C`; `i:A->D`; `hE:D->E`;
   `iF:B->E`; `jaE:E->G`; `jbE:E->G`; `iF':C->G`]
   CURVE_DIFFERENTIAL_CORRESPONDENCE_BASE_CHANGE_COMM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST (map EXISTS_TAC [`t:B`; `t':C`; `t'':E`; `t''':G`])) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; RING_CHAR_SUBFIELD_GENERATED];
    DISCH_THEN(fun th -> FIRST (map (fun c -> MATCH_MP_TAC c THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) (CONJUNCTS th)))]) in
  let PL_PB = prove
 (`!k l l' kE lE lE' (h:A->B) (ja:B->C) (jb:B->C) (i:A->D) (hE:D->E)
   (iF:B->E) (jaE:E->G) (jbE:E->G) (iF':C->G).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?t. transcendental_over (k,l) h t /\
             finite_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        field_extension (k,l') (ja o h) /\ curve_over (k,l') (ja o h) /\
        (?t. transcendental_over (k,l') (ja o h) t /\
             finite_extension
              (subfield_generated l'
                (t INSERT IMAGE (ja o h) (ring_carrier k)),l')
              I) /\
        ring_homomorphism (l,l') ja /\ ring_homomorphism (l,l') jb /\
        (!x. x IN ring_carrier k ==> ja(h x) = jb(h x)) /\
        algebraic_extension (l,l') ja /\ algebraic_extension (l,l') jb /\
        algebraically_closed_field kE /\ field_extension (k,kE) i /\
        field_extension (kE,lE) hE /\ curve_over (kE,lE) hE /\
        (?t. transcendental_over (kE,lE) hE t /\
             finite_extension
              (subfield_generated lE (t INSERT IMAGE hE (ring_carrier kE)),
               lE)
              I) /\
        ring_homomorphism (l,lE) iF /\
        (!x. x IN ring_carrier k ==> iF(h x) = hE(i x)) /\
        subfield_generated lE
         (IMAGE hE (ring_carrier kE) UNION IMAGE iF (ring_carrier l)) = lE /\
        field_extension (kE,lE') (jaE o hE) /\
        curve_over (kE,lE') (jaE o hE) /\
        (?t. transcendental_over (kE,lE') (jaE o hE) t /\
             finite_extension
              (subfield_generated lE'
                (t INSERT IMAGE (jaE o hE) (ring_carrier kE)),lE')
              I) /\
        ring_homomorphism (l',lE') iF' /\
        (!x. x IN ring_carrier k ==> iF'(ja(h x)) = jaE(hE(i x))) /\
        subfield_generated lE'
         (IMAGE (jaE o hE) (ring_carrier kE) UNION
          IMAGE iF' (ring_carrier l')) = lE' /\
        ring_homomorphism (lE,lE') jaE /\ ring_homomorphism (lE,lE') jbE /\
        (!x. x IN ring_carrier kE ==> jaE(hE x) = jbE(hE x)) /\
        (!x. x IN ring_carrier l ==> jaE(iF x) = iF'(ja x)) /\
        (!x. x IN ring_carrier l ==> jbE(iF x) = iF'(jb x)) /\
        algebraic_extension (lE,lE') jaE /\ algebraic_extension (lE,lE') jbE
        ==> (!om1 om2.
                om1 IN group_carrier(FST(kahler_module (k,l) h)) /\
                om2 IN group_carrier(FST(kahler_module (k,l) h)) /\
                kahler_lift (k,l) h
                 (FST(kahler_module (kE,lE) hE),
                  \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                 (\z. kahler_d (kE,lE) hE (iF z)) om1 =
                kahler_lift (k,l) h
                 (FST(kahler_module (kE,lE) hE),
                  \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                 (\z. kahler_d (kE,lE) hE (iF z)) om2
                ==> om1 = om2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kE:D ring`; `lE:E ring`;
    `h:A->B`; `hE:D->E`; `i:A->D`; `iF:B->E`]
    CURVE_BASE_CHANGE_KAHLER_INJECTIVE) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  MATCH_MP_TAC pl_fe THEN ASM_SMT_TAC[field_extension]) in
  let PL_PC = prove
 (`!k l l' kE lE lE' (h:A->B) (ja:B->C) (jb:B->C) (i:A->D) (hE:D->E)
   (iF:B->E) (jaE:E->G) (jbE:E->G) (iF':C->G).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?t. transcendental_over (k,l) h t /\
             finite_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        field_extension (k,l') (ja o h) /\ curve_over (k,l') (ja o h) /\
        (?t. transcendental_over (k,l') (ja o h) t /\
             finite_extension
              (subfield_generated l'
                (t INSERT IMAGE (ja o h) (ring_carrier k)),l')
              I) /\
        ring_homomorphism (l,l') ja /\ ring_homomorphism (l,l') jb /\
        (!x. x IN ring_carrier k ==> ja(h x) = jb(h x)) /\
        algebraic_extension (l,l') ja /\ algebraic_extension (l,l') jb /\
        algebraically_closed_field kE /\ field_extension (k,kE) i /\
        field_extension (kE,lE) hE /\ curve_over (kE,lE) hE /\
        (?t. transcendental_over (kE,lE) hE t /\
             finite_extension
              (subfield_generated lE (t INSERT IMAGE hE (ring_carrier kE)),
               lE)
              I) /\
        ring_homomorphism (l,lE) iF /\
        (!x. x IN ring_carrier k ==> iF(h x) = hE(i x)) /\
        subfield_generated lE
         (IMAGE hE (ring_carrier kE) UNION IMAGE iF (ring_carrier l)) = lE /\
        field_extension (kE,lE') (jaE o hE) /\
        curve_over (kE,lE') (jaE o hE) /\
        (?t. transcendental_over (kE,lE') (jaE o hE) t /\
             finite_extension
              (subfield_generated lE'
                (t INSERT IMAGE (jaE o hE) (ring_carrier kE)),lE')
              I) /\
        ring_homomorphism (l',lE') iF' /\
        (!x. x IN ring_carrier k ==> iF'(ja(h x)) = jaE(hE(i x))) /\
        subfield_generated lE'
         (IMAGE (jaE o hE) (ring_carrier kE) UNION
          IMAGE iF' (ring_carrier l')) = lE' /\
        ring_homomorphism (lE,lE') jaE /\ ring_homomorphism (lE,lE') jbE /\
        (!x. x IN ring_carrier kE ==> jaE(hE x) = jbE(hE x)) /\
        (!x. x IN ring_carrier l ==> jaE(iF x) = iF'(ja x)) /\
        (!x. x IN ring_carrier l ==> jbE(iF x) = iF'(jb x)) /\
        algebraic_extension (lE,lE') jaE /\ algebraic_extension (lE,lE') jbE
        ==> (!om. om IN group_carrier(FST(kahler_module (k,l) h)) /\
                  (!w. curve_place (k,l) h w
                       ==> ?f. f IN w /\
                               om = SND(kahler_module (k,l) h) f
                                     (kahler_d (k,l) h
                                       (curve_uniformizer l w)))
                  ==> !w. curve_place (kE,lE) hE w
                          ==> ?f. f IN w /\
                                  kahler_lift (k,l) h
                                   (FST(kahler_module (kE,lE) hE),
                                    \a y. SND(kahler_module (kE,lE) hE)
                                           (iF a) y)
                                   (\z. kahler_d (kE,lE) hE (iF z)) om =
                                  SND(kahler_module (kE,lE) hE) f
                                   (kahler_d (kE,lE) hE
                                     (curve_uniformizer lE w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kE:D ring`; `lE:E ring`; `h:A->B`;
    `i:A->D`; `hE:D->E`; `iF:B->E`; `t:B`; `t'':E`]
    CURVE_BASE_CHANGE_KAHLER_REGULAR) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  ASM_SMT_TAC[field_extension; ring_monomorphism; transcendental_over]) in
  let PL_FG = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> finitely_generated_extension (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  REWRITE_TAC[FINITELY_GENERATED_EXTENSION] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`I:B->B`;
    `subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `l:B ring`; `ring_carrier l:B->bool`]
    FINITE_EXTENSION_SUBFIELD_GENERATORS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_OF; SUBFIELD_GENERATED_REFL; SUBSET_REFL;
                 IMAGE_I; RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    REWRITE_TAC[IMAGE_I] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:B->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `(x:B) INSERT b0` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `ring_carrier(l:B ring)`)) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; INSERT_SUBSET] THEN CONJ_TAC
        THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_UNION; IN_INSERT] THEN
      ASM_MESON_TAC[transcendental_over];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
      DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION; IN_INSERT] THEN
      ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_IN_CARRIER;
                    FUN_IN_IMAGE]];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION; IN_INSERT] THEN ASM_MESON_TAC[SUBSET]]) in
  let PL_SUMD = prove
 (`!k l (h:A->B) s (c:X->B) (f:X->B) d.
        FINITE s /\
        (!x. x IN s ==> c x IN ring_carrier l /\ f x IN ring_carrier l) /\
        d IN group_carrier(FST(kahler_module (k,l) h))
        ==> group_sum (FST(kahler_module (k,l) h)) s
             (\x. SND(kahler_module (k,l) h) (c x)
                   (SND(kahler_module (k,l) h) (f x) d)) =
            SND(kahler_module (k,l) h)
             (ring_sum l s (\x. ring_mul l (c x) (f x))) d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k:A ring,l:B ring) (h:A->B))`;
                 `SND(kahler_module (k:A ring,l:B ring) (h:A->B))`;
                 `s:X->bool`; `\x. ring_mul l ((c:X->B) x) ((f:X->B) x)`;
                 `d:(B->B)->bool`] MODULE_RING_SUM_SMUL) THEN
  ASM_SIMP_TAC[KAHLER_MODULE_PAIR; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[KAHLER_MODULE_MUL_SMUL]) in
  let PL_FAM = prove
 (`!k l (h:A->B) (v:X->B) s c.
        field k /\ ring_homomorphism (k,l) h /\ FINITE s /\
        (!x y. x IN s /\ y IN s /\ v x = v y ==> x = y) /\
        ring_independent (k,l) h (IMAGE v s) /\
        (!x. x IN s ==> c x IN ring_carrier k) /\
        ring_sum l s (\x. ring_mul l (h(c x)) (v x)) = ring_0 l
        ==> !x. x IN s ==> c x = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN s ==> (@x'. x' IN s /\ (v:X->B) x' = v x) = x`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s ==> (v:X->B) x IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:B->B. ring_sum l (IMAGE (v:X->B) s) g = ring_sum l s (g o v)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `IMAGE (v:X->B) s`]
    RING_INDEPENDENT_FINITE_EQ) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\y:B. (c:X->A)(@x. x IN s /\ (v:X->B) x = y)`; `\y:B. ring_0 (k:A ring)`] o
   hd o filter (is_forall o concl) o CONJUNCTS) THEN
  ASM_SIMP_TAC[o_DEF; FORALL_IN_IMAGE; RING_0] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ring_0 (l:B ring)` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check (fun th
       ->
      is_eq(concl th) && rand(concl th) = `ring_0 (l:B ring)`)) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    ASM_SIMP_TAC[RING_MUL_LZERO]]) in
  let PL_DI = prove
 (`!k l kE lE (h:A->B) (hE:D->E) (i:A->D) (iF:B->E) t0 b.
        field_extension (k,l) h /\ field_extension (kE,lE) hE /\
        field_extension (k,kE) i /\ field_extension (l,lE) iF /\
        (!c. c IN ring_carrier k ==> iF(h c) = hE(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I) /\
        (?x. transcendental_over (kE,lE) hE x /\
             finite_extension
              (subfield_generated lE (x INSERT IMAGE hE (ring_carrier kE)),lE)
              I) /\
        subfield_generated lE
         (IMAGE hE (ring_carrier kE) UNION IMAGE iF (ring_carrier l)) = lE /\
        t0 IN ring_carrier l /\
        ~(kahler_d (kE,lE) hE (iF t0) =
          group_id(FST(kahler_module (kE,lE) hE))) /\
        FINITE b /\
        module_independent k
         (FST(kahler_module (k,l) h),
          \c y. SND(kahler_module (k,l) h) (h c) y) b /\
        (!om. om IN b
              ==> ?f. f IN ring_carrier l /\
                      om = SND(kahler_module (k,l) h) f (kahler_d (k,l) h t0))
        ==> module_independent kE
             (FST(kahler_module (kE,lE) hE),
              \c y. SND(kahler_module (kE,lE) hE) (hE c) y)
             (IMAGE (kahler_lift (k,l) h
                      (FST(kahler_module (kE,lE) hE),
                       \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                      (\z. kahler_d (kE,lE) hE (iF z))) b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `kahler_d (k:A ring,l:B ring) (h:A->B) t0`))
          (concl th))) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `sel:((B->B)->bool)->B` THEN
  DISCH_THEN(ASSUME_TAC o GEN `om:(B->B)->bool` o
    ONCE_REWRITE_RULE[EQ_SYM_EQ] o SPEC `om:(B->B)->bool`) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (kE:D ring) /\
    field (lE:E ring) /\ ring_homomorphism (k,l) (h:A->B) /\
    ring_homomorphism (kE,lE) (hE:D->E) /\
    ring_homomorphism (l,lE) (iF:B->E) /\ ring_monomorphism (l,lE) iF`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!om. om IN b ==> (sel:((B->B)->bool)->B) om IN ring_carrier l /\
                      (iF:B->E)(sel om) IN ring_carrier lE) /\
    (iF:B->E) t0 IN ring_carrier lE`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `kahler_d (k,l) (h:A->B) t0 IN group_carrier(FST(kahler_module (k,l) h)) /\
    kahler_d (kE,lE) (hE:D->E) ((iF:B->E) t0) IN
    group_carrier(FST(kahler_module (kE,lE) hE))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[KAHLER_D_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k:A ring,l:B ring) (h:A->B))`;
                 `SND(kahler_module (k:A ring,l:B ring) (h:A->B))`]
    MODULE_0_SMUL) THEN
  MP_TAC(ISPECL [`lE:E ring`;
                 `FST(kahler_module (kE:D ring,lE:E ring) (hE:D->E))`;
                 `SND(kahler_module (kE:D ring,lE:E ring) (hE:D->E))`]
    MODULE_0_SMUL) THEN
  REWRITE_TAC[KAHLER_MODULE_PAIR] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!om. om IN b
         ==> kahler_lift (k,l) (h:A->B)
              (FST(kahler_module (kE,lE) hE),
               \a y. SND(kahler_module (kE,lE) (hE:D->E)) ((iF:B->E) a) y)
              (\z. kahler_d (kE,lE) hE (iF z)) om =
             SND(kahler_module (kE,lE) hE)
              (iF((sel:((B->B)->bool)->B) om))
              (kahler_d (kE,lE) hE (iF(t0:B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `om:(B->B)->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `om:(B->B)->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `kahler_d (k:A ring,l:B ring) (h:A->B) t0`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [SYM(CONJUNCT2 th)]) THEN
    MATCH_MP_TAC KAHLER_PULLBACK_SQUARE_SMUL_D THEN
    EXISTS_TAC `i:A->D` THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN b /\ y IN b /\
          (iF:B->E)((sel:((B->B)->bool)->B) x) = iF(sel y) ==> x = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`om1:(B->B)->bool`; `om2:(B->B)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(sel:((B->B)->bool)->B) om1 = sel om2` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "ring_monomorphism" with Failure _ -> false)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM((fun th -> MP_TAC(CONJ
      (CONJUNCT2(MATCH_MP th (ASSUME `(om1:(B->B)->bool) IN b`)))
      (CONJUNCT2(MATCH_MP th (ASSUME `(om2:(B->B)->bool) IN b`))))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `kahler_d (k:A ring,l:B ring) (h:A->B) t0`))
            (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_independent (k,l) (h:A->B)
                 (IMAGE (sel:((B->B)->bool)->B) b)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IMAGE_FAMILY_INDEPENDENT THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`om1:(B->B)->bool`; `om2:(B->B)->bool`] THEN
      STRIP_TAC THEN FIRST_ASSUM((fun th -> MP_TAC(CONJ
      (CONJUNCT2(MATCH_MP th (ASSUME `(om1:(B->B)->bool) IN b`)))
      (CONJUNCT2(MATCH_MP th (ASSUME `(om2:(B->B)->bool) IN b`))))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `kahler_d (k:A ring,l:B ring) (h:A->B) t0`))
            (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `a:((B->B)->bool)->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:((B->B)->bool)->bool`;
      `a:((B->B)->bool)->A`] o CONJUNCT2 o REWRITE_RULE[module_independent] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "module_independent" with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:((B->B)->bool)->bool`;
                   `\x. (h:A->B)((a:((B->B)->bool)->A) x)`;
                   `sel:((B->B)->bool)->B`;
                   `kahler_d (k,l) (h:A->B) t0`] PL_SUMD) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      TRY(MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[]);
      REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:(B->B)->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kE:D ring`; `lE:E ring`;
                 `h:A->B`; `hE:D->E`; `i:A->D`; `iF:B->E`;
                 `IMAGE (sel:((B->B)->bool)->B) b`]
    CURVE_BASE_CHANGE_INDEPENDENT_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THEN
    FIRST [EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           EXISTS_TAC `x':E` THEN ASM_REWRITE_TAC[] THEN NO_TAC];
    REWRITE_TAC[GSYM IMAGE_o] THEN DISCH_TAC] THEN
  MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN
  ASM_SIMP_TAC[KAHLER_MODULE_RESTRICT_SCALARS; KAHLER_MODULE_SMUL] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`om1:(B->B)->bool`; `om2:(B->B)->bool`] THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT2(CONJUNCT2 th)) THEN
      STRIP_ASSUME_TAC(CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      let c = snd(strip_forall(concl th)) in
      is_imp c && is_eq(snd(dest_imp c)) && is_var(lhs(snd(dest_imp c))))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`kE:D ring`; `lE:E ring`; `hE:D->E`]
      KAHLER_MODULE_FIELD_SMUL_INJ) THEN
    EXISTS_TAC `kahler_d (kE,lE) (hE:D->E) ((iF:B->E) t0)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:((B->B)->bool)->D` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`kE:D ring`; `lE:E ring`; `hE:D->E`] PL_FAM) THEN
  EXISTS_TAC `(iF:B->E) o (sel:((B->B)->bool)->B)` THEN
  ASM_REWRITE_TAC[o_THM] THEN
  MATCH_MP_TAC(ISPECL [`kE:D ring`; `lE:E ring`; `hE:D->E`]
    KAHLER_MODULE_FIELD_SMUL_INJ) THEN
  EXISTS_TAC `kahler_d (kE,lE) (hE:D->E) ((iF:B->E) t0)` THEN
  ASM_SIMP_TAC[RING_0; RING_SUM] THEN
  MP_TAC(ISPECL [`kE:D ring`; `lE:E ring`; `hE:D->E`; `b:((B->B)->bool)->bool`;
                 `\x. (hE:D->E)((c:((B->B)->bool)->D) x)`;
                 `\x. (iF:B->E)((sel:((B->B)->bool)->B) x)`;
                 `kahler_d (kE,lE) (hE:D->E) ((iF:B->E) t0)`] PL_SUMD) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    TRY(MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `kE:D ring` THEN ASM_SIMP_TAC[]);
    REWRITE_TAC[]] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check (fun th
      ->
    is_eq(concl th) && rand(concl th) =
    `group_id(FST(kahler_module (kE:D ring,lE:E ring) (hE:D->E)))`)) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]) in
  let PL_PD = prove
 (`!k l l' kE lE lE' (h:A->B) (ja:B->C) (jb:B->C) (i:A->D) (hE:D->E)
   (iF:B->E) (jaE:E->G) (jbE:E->G) (iF':C->G).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?t. transcendental_over (k,l) h t /\
             finite_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        field_extension (k,l') (ja o h) /\ curve_over (k,l') (ja o h) /\
        (?t. transcendental_over (k,l') (ja o h) t /\
             finite_extension
              (subfield_generated l'
                (t INSERT IMAGE (ja o h) (ring_carrier k)),l')
              I) /\
        ring_homomorphism (l,l') ja /\ ring_homomorphism (l,l') jb /\
        (!x. x IN ring_carrier k ==> ja(h x) = jb(h x)) /\
        algebraic_extension (l,l') ja /\ algebraic_extension (l,l') jb /\
        algebraically_closed_field kE /\ field_extension (k,kE) i /\
        field_extension (kE,lE) hE /\ curve_over (kE,lE) hE /\
        (?t. transcendental_over (kE,lE) hE t /\
             finite_extension
              (subfield_generated lE (t INSERT IMAGE hE (ring_carrier kE)),
               lE)
              I) /\
        ring_homomorphism (l,lE) iF /\
        (!x. x IN ring_carrier k ==> iF(h x) = hE(i x)) /\
        subfield_generated lE
         (IMAGE hE (ring_carrier kE) UNION IMAGE iF (ring_carrier l)) = lE /\
        field_extension (kE,lE') (jaE o hE) /\
        curve_over (kE,lE') (jaE o hE) /\
        (?t. transcendental_over (kE,lE') (jaE o hE) t /\
             finite_extension
              (subfield_generated lE'
                (t INSERT IMAGE (jaE o hE) (ring_carrier kE)),lE')
              I) /\
        ring_homomorphism (l',lE') iF' /\
        (!x. x IN ring_carrier k ==> iF'(ja(h x)) = jaE(hE(i x))) /\
        subfield_generated lE'
         (IMAGE (jaE o hE) (ring_carrier kE) UNION
          IMAGE iF' (ring_carrier l')) = lE' /\
        ring_homomorphism (lE,lE') jaE /\ ring_homomorphism (lE,lE') jbE /\
        (!x. x IN ring_carrier kE ==> jaE(hE x) = jbE(hE x)) /\
        (!x. x IN ring_carrier l ==> jaE(iF x) = iF'(ja x)) /\
        (!x. x IN ring_carrier l ==> jbE(iF x) = iF'(jb x)) /\
        algebraic_extension (lE,lE') jaE /\ algebraic_extension (lE,lE') jbE
        ==> (!eta. eta IN group_carrier(FST(kahler_module (kE,lE) hE)) /\
                   (!w. curve_place (kE,lE) hE w
                        ==> ?f. f IN w /\
                                eta = SND(kahler_module (kE,lE) hE) f
                                       (kahler_d (kE,lE) hE
                                         (curve_uniformizer lE w)))
                   ==> eta IN
                       group_carrier(FST(submodule_generated kE
                        (FST(kahler_module (kE,lE) hE),
                         \c y. SND(kahler_module (kE,lE) hE) (hE c) y)
                        (IMAGE
                          (kahler_lift (k,l) h
                            (FST(kahler_module (kE,lE) hE),
                             \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                            (\z. kahler_d (kE,lE) hE (iF z)))
                          {om | om IN group_carrier(FST(kahler_module (k,l) h))
                              /\
                                !w. curve_place (k,l) h w
                                    ==> ?f. f IN w /\
                                            om = SND(kahler_module (k,l) h) f
                                                  (kahler_d (k,l) h
                                                    (curve_uniformizer l
                                                        w))}))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (SPEC_ALL PL_PB)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (SPEC_ALL PL_PC) o check (is_conj o concl))
      THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  X_GEN_TAC `eta:(E->E)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring) /\ field (kE:D ring) /\
      field (lE:E ring) /\
    perfect_field k /\ perfect_field kE /\ ring_homomorphism (k,l) (h:A->B) /\
    ring_homomorphism (kE,lE) (hE:D->E)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l:B ring,lE:E ring) (iF:B->E)` ASSUME_TAC THENL
   [MATCH_MP_TAC pl_fe THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_extension (k,l) (h:A->B) /\
                finitely_generated_extension (kE,lE) (hE:D->E)` STRIP_ASSUME_TAC
                    THENL
   [CONJ_TAC THEN MATCH_MP_TAC PL_FG THEN (REPEAT CONJ_TAC THEN FIRST
       [EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN NO_TAC; EXISTS_TAC `t'':E`
           THEN ASM_REWRITE_TAC[] THEN NO_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]);
               ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_canonical_divisor (k,l) (h:A->B) /\
                curve_has_canonical_divisor (kE,lE) (hE:D->E)` STRIP_ASSUME_TAC
                    THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_genus (kE,lE) (hE:D->E) = curve_genus (k,l) (h:A->B)`
      ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_BASE_CHANGE_GENUS_EQ_CANONICAL THEN
    MAP_EVERY EXISTS_TAC [`i:A->D`; `iF:B->E`] THEN (REPEAT CONJ_TAC THEN FIRST
        [EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[] THEN NO_TAC; EXISTS_TAC `t'':E`
            THEN ASM_REWRITE_TAC[] THEN NO_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]);
                ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      KAHLER_MODULE_RESTRICT_SCALARS) THEN
  MP_TAC(ISPECL [`kE:D ring`; `lE:E ring`; `hE:D->E`]
      KAHLER_MODULE_RESTRICT_SCALARS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_REGULAR_DIFFS_SUBMODULE) THEN
  MP_TAC(ISPECL [`kE:D ring`; `lE:E ring`; `hE:D->E`]
      CURVE_REGULAR_DIFFS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_REGULAR_DIFFERENTIALS_DIMENSION) THEN
  MP_TAC(ISPECL [`kE:D ring`; `lE:E ring`; `hE:D->E`]
      CURVE_REGULAR_DIFFERENTIALS_DIMENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `(FST(kahler_module (k:A ring,l:B ring)
      (h:A->B)),\c y. SND(kahler_module (k,l) h) (h c) y)`; `{om | om IN
          group_carrier(FST(kahler_module (k,l) (h:A->B))) /\ !w. curve_place
              (k,l) h w ==> ?f. f IN w /\ om = SND(kahler_module (k,l) h) f
                  (kahler_d (k,l) h (curve_uniformizer l w))}`]
                      MODULE_SUBMODULE_GENERATED) THEN
  MP_TAC(ISPECL [`kE:D ring`; `(FST(kahler_module (kE:D ring,lE:E ring)
      (hE:D->E)),\c y. SND(kahler_module (kE,lE) hE) (hE c) y)`; `{om | om IN
          group_carrier(FST(kahler_module (kE,lE) (hE:D->E))) /\ !w. curve_place
              (kE,lE) hE w ==> ?f. f IN w /\ om = SND(kahler_module (kE,lE) hE)
                  f (kahler_d (kE,lE) hE (curve_uniformizer lE w))}`]
                      MODULE_SUBMODULE_GENERATED) THEN
  ASM_SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; FST; SND] THEN REPEAT STRIP_TAC
      THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated (FST(kahler_module (k,l)
      (h:A->B))) {om | om IN group_carrier(FST(kahler_module (k,l) (h:A->B))) /\
          !w. curve_place (k,l) h w ==> ?f. f IN w /\ om = SND(kahler_module
              (k,l) h) f (kahler_d (k,l) h (curve_uniformizer l w))}) = {om | om
                  IN group_carrier(FST(kahler_module (k,l) (h:A->B))) /\ !w.
                      curve_place (k,l) h w ==> ?f. f IN w /\ om =
                          SND(kahler_module (k,l) h) f (kahler_d (k,l) h
                              (curve_uniformizer l w))} /\
    group_carrier(subgroup_generated (FST(kahler_module (kE,lE) (hE:D->E))) {om
        | om IN group_carrier(FST(kahler_module (kE,lE) (hE:D->E))) /\ !w.
            curve_place (kE,lE) hE w ==> ?f. f IN w /\ om = SND(kahler_module
                (kE,lE) hE) f (kahler_d (kE,lE) hE (curve_uniformizer lE w))}) =
                    {om | om IN group_carrier(FST(kahler_module (kE,lE)
                        (hE:D->E))) /\ !w. curve_place (kE,lE) hE w ==> ?f. f IN
                            w /\ om = SND(kahler_module (kE,lE) hE) f (kahler_d
                                (kE,lE) hE (curve_uniformizer lE w))}`
                                    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (FST(kahler_module (k,l)
      (h:A->B))) {om | om IN group_carrier(FST(kahler_module (k,l) (h:A->B))) /\
          !w. curve_place (k,l) h w ==> ?f. f IN w /\ om = SND(kahler_module
              (k,l) h) f (kahler_d (k,l) h (curve_uniformizer l w))}`;
    `\c y. SND(kahler_module (k,l) (h:A->B)) (h c) y`]
        FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:((B->B)->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `CARD(bb:((B->B)->bool)->bool) = curve_genus (k,l) (h:A->B)`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (FST(kahler_module (k,l)
       (h:A->B))) {om | om IN group_carrier(FST(kahler_module (k,l) (h:A->B)))
           /\ !w. curve_place (k,l) h w ==> ?f. f IN w /\ om = SND(kahler_module
               (k,l) h) f (kahler_d (k,l) h (curve_uniformizer l w))}`;
      `\c y. SND(kahler_module (k,l) (h:A->B)) (h c) y`;
          `bb:((B->B)->bool)->bool`] MODULE_DIMENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `bb SUBSET {om | om IN group_carrier(FST(kahler_module (k,l)
      (h:A->B))) /\ !w. curve_place (k,l) h w ==> ?f. f IN w /\ om =
          SND(kahler_module (k,l) h) f (kahler_d (k,l) h (curve_uniformizer l
              w))} /\ module_independent k (FST(kahler_module (k:A ring,l:B
                  ring) (h:A->B)),\c y. SND(kahler_module (k,l) h) (h c) y) bb`
                      STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[module_basis]) THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC(MATCH_MP
        MODULE_INDEPENDENT_IMP_SUBSET th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) && can (find_term
        (fun t -> try fst(dest_const t) = "subgroup_generated" with Failure _ ->
            false)) (concl th) && try fst(dest_const(fst(strip_comb(concl th))))
                = "module_independent" with Failure _ -> false)) THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC MODULE_INDEPENDENT_SUBGROUP_GENERATED
        THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?v0. curve_place (k,l) (h:A->B) v0` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_EXISTS_FUNCTION_FIELD THEN EXISTS_TAC `t:B` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v0:B->bool`]
      CURVE_UNIFORMIZER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v0:B->bool`]
      CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!om. om IN bb ==> ?f. f IN ring_carrier l /\
     om = SND(kahler_module (k,l) (h:A->B)) f (kahler_d (k,l) h
         (curve_uniformizer (l:B ring) (v0:B->bool)))` ASSUME_TAC THENL
   [X_GEN_TAC `om:(B->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(om:(B->B)->bool) IN {om | om IN
        group_carrier(FST(kahler_module (k,l) (h:A->B))) /\ !w. curve_place
            (k,l) h w ==> ?f. f IN w /\ om = SND(kahler_module (k,l) h) f
                (kahler_d (k,l) h (curve_uniformizer l w))}` MP_TAC THENL [ASM
                    SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v0:B->bool` o CONJUNCT2) THEN ASM_REWRITE_TAC[]
        THEN
    ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(kahler_d (k,l) (h:A->B) (curve_uniformizer (l:B ring)
      (v0:B->bool)) = group_id(FST(kahler_module (k,l) (h:A->B))))` ASSUME_TAC
          THENL
   [MATCH_MP_TAC CURVE_KAHLER_D_NONZERO_CHAR0 THEN
    MAP_EVERY EXISTS_TAC [`t:B`; `v0:B->bool`] THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; INT_OF_NUM_EQ; ARITH_EQ] THEN
    TRY(CONV_TAC INT_REDUCE_CONV) THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER);
        ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `lE:E ring`; `iF:B->E`; `curve_uniformizer (l:B
      ring) (v0:B->bool)`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!g. g IN ring_carrier l ==> kahler_lift (k,l) (h:A->B)
      (FST(kahler_module (kE,lE) (hE:D->E)),\a y. SND(kahler_module (kE,lE) hE)
          ((iF:B->E) a) y) (\z. kahler_d (kE,lE) hE (iF z)) (SND(kahler_module
              (k,l) (h:A->B)) g (kahler_d (k,l) h (curve_uniformizer (l:B ring)
                  (v0:B->bool)))) =
      SND(kahler_module (kE,lE) (hE:D->E)) ((iF:B->E) g) (kahler_d (kE,lE) hE
          (iF(curve_uniformizer (l:B ring) (v0:B->bool))))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC KAHLER_PULLBACK_SQUARE_SMUL_D THEN
    EXISTS_TAC `i:A->D` THEN ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
  SUBGOAL_THEN `~(kahler_d (kE,lE) (hE:D->E) ((iF:B->E)(curve_uniformizer (l:B
      ring) (v0:B->bool))) = group_id(FST(kahler_module (kE,lE) (hE:D->E))))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `kahler_d (k,l) (h:A->B) (curve_uniformizer (l:B ring)
        (v0:B->bool)) = group_id(FST(kahler_module (k,l) (h:A->B)))`
      (fun th -> ASM_SMT_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) && (let c =
        snd(strip_forall(concl th)) in is_imp c && is_eq(snd(dest_imp c)) &&
            is_var(lhs(snd(dest_imp c)))))) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER; GROUP_ID] THEN
    MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
        `SND(kahler_module (k,l) (h:A->B))`] MODULE_1_SMUL) THEN
    MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
        `SND(kahler_module (k,l) (h:A->B))`] MODULE_0_SMUL) THEN
    REWRITE_TAC[KAHLER_MODULE_PAIR] THEN
    DISCH_THEN(MP_TAC o SPEC `kahler_d (k,l) (h:A->B) (curve_uniformizer (l:B
        ring) (v0:B->bool))`) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPEC `kahler_d (k,l) (h:A->B) (curve_uniformizer (l:B
        ring) (v0:B->bool))`) THEN
    ASM_SIMP_TAC[KAHLER_D_IN_CARRIER] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    ASM_SIMP_TAC[RING_0; RING_1] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
                                       MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th -> concl th = `ring_homomorphism (l:B ring,lE:E ring)
          (iF:B->E)`)) THEN
    ASM_SIMP_TAC[KAHLER_MODULE_SMUL_ID; RING_0; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `kE:D ring`; `lE:E ring`; `h:A->B`;
      `hE:D->E`;
    `i:A->D`; `iF:B->E`; `curve_uniformizer (l:B ring) (v0:B->bool)`;
        `bb:((B->B)->bool)->bool`] PL_DI) THEN
  ANTS_TAC THENL [(REPEAT CONJ_TAC THEN FIRST [EXISTS_TAC `t:B` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC; EXISTS_TAC `t'':E` THEN ASM_REWRITE_TAC[]
          THEN NO_TAC; ASM_REWRITE_TAC[] THEN NO_TAC]); DISCH_TAC] THEN
  SUBGOAL_THEN `IMAGE (kahler_lift (k,l) (h:A->B) (FST(kahler_module (kE,lE)
      (hE:D->E)),\a y. SND(kahler_module (kE,lE) hE) ((iF:B->E) a) y) (\z.
          kahler_d (kE,lE) hE (iF z))) bb SUBSET {om | om IN
              group_carrier(FST(kahler_module (kE,lE) (hE:D->E))) /\ !w.
                  curve_place (kE,lE) hE w ==> ?f. f IN w /\ om =
                      SND(kahler_module (kE,lE) hE) f (kahler_d (kE,lE) hE
                          (curve_uniformizer lE w))}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `om:(B->B)->bool` THEN
       DISCH_TAC THEN
    SUBGOAL_THEN `(om:(B->B)->bool) IN {om | om IN
        group_carrier(FST(kahler_module (k,l) (h:A->B))) /\ !w. curve_place
            (k,l) h w ==> ?f. f IN w /\ om = SND(kahler_module (k,l) h) f
                (kahler_d (k,l) h (curve_uniformizer l w))}` MP_TAC THENL
     [ASM_SMT_TAC[]; REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `om:(B->B)->bool` o check (fun th ->
         is_forall(concl th) &&
        can (find_term ((=) `bb:((B->B)->bool)->bool`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
          THEN
      MP_TAC(ISPECL [`l:B ring`; `lE:E ring`; `iF:B->E`; `f:B`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[KAHLER_MODULE_SMUL; KAHLER_D_IN_CARRIER];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) && (let c
          = snd(strip_forall(concl th)) in is_imp c && is_forall(snd(dest_imp
              c))))) THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (kahler_lift (k,l) (h:A->B) (FST(kahler_module
      (kE,lE) (hE:D->E)),\a y. SND(kahler_module (kE,lE) hE) ((iF:B->E) a) y)
          (\z. kahler_d (kE,lE) hE (iF z))) bb) = CARD(bb:((B->B)->bool)->bool)`
              ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC
       THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) && (let c =
        snd(strip_forall(concl th)) in is_imp c && is_eq(snd(dest_imp c)) &&
            is_var(lhs(snd(dest_imp c)))))) THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `module_independent kE (subgroup_generated (FST(kahler_module
      (kE,lE) (hE:D->E))) {om | om IN group_carrier(FST(kahler_module (kE,lE)
          (hE:D->E))) /\ !w. curve_place (kE,lE) hE w ==> ?f. f IN w /\ om =
              SND(kahler_module (kE,lE) hE) f (kahler_d (kE,lE) hE
                  (curve_uniformizer lE w))},\c y. SND(kahler_module (kE,lE) hE)
                      (hE c) y) (IMAGE (kahler_lift (k,l) (h:A->B)
                          (FST(kahler_module (kE,lE) (hE:D->E)),\a y.
                              SND(kahler_module (kE,lE) hE) ((iF:B->E) a) y)
                                  (\z. kahler_d (kE,lE) hE (iF z))) bb)`
                                      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kE:D ring`; `FST(kahler_module (kE,lE) (hE:D->E))`; `\c y.
       SND(kahler_module (kE,lE) (hE:D->E)) ((hE:D->E) c) y`;
      `{om | om IN group_carrier(FST(kahler_module (kE,lE) (hE:D->E))) /\ !w.
          curve_place (kE,lE) hE w ==> ?f. f IN w /\ om = SND(kahler_module
              (kE,lE) hE) f (kahler_d (kE,lE) hE (curve_uniformizer lE w))}`;
                  `IMAGE (kahler_lift (k,l) (h:A->B) (FST(kahler_module (kE,lE)
                      (hE:D->E)),\a y. SND(kahler_module (kE,lE) hE) ((iF:B->E)
                          a) y) (\z. kahler_d (kE,lE) hE (iF z))) bb`]
                              MODULE_INDEPENDENT_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `module_basis kE (subgroup_generated (FST(kahler_module (kE,lE)
      (hE:D->E))) {om | om IN group_carrier(FST(kahler_module (kE,lE)
          (hE:D->E))) /\ !w. curve_place (kE,lE) hE w ==> ?f. f IN w /\ om =
              SND(kahler_module (kE,lE) hE) f (kahler_d (kE,lE) hE
                  (curve_uniformizer lE w))},\c y. SND(kahler_module (kE,lE) hE)
                      (hE c) y) (IMAGE (kahler_lift (k,l) (h:A->B)
                          (FST(kahler_module (kE,lE) (hE:D->E)),\a y.
                              SND(kahler_module (kE,lE) hE) ((iF:B->E) a) y)
                                  (\z. kahler_d (kE,lE) hE (iF z))) bb)`
                                      ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_CARD_EQ_DIMENSION THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
  MP_TAC(ISPECL [`kE:D ring`; `(FST(kahler_module (kE:D ring,lE:E ring)
      (hE:D->E)),\c y. SND(kahler_module (kE,lE) hE) (hE c) y)`; `IMAGE
          (kahler_lift (k,l) (h:A->B) (FST(kahler_module (kE,lE) (hE:D->E)),\a
              y. SND(kahler_module (kE,lE) hE) ((iF:B->E) a) y) (\z. kahler_d
                  (kE,lE) hE (iF z))) {om | om IN
                      group_carrier(FST(kahler_module (k,l) (h:A->B))) /\ !w.
                          curve_place (k,l) h w ==> ?f. f IN w /\ om =
                              SND(kahler_module (k,l) h) f (kahler_d (k,l) h
                                  (curve_uniformizer l w))}`]
                                      CARRIER_SUBMODULE_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(eta:(E->E)->bool) IN module_span kE (FST(kahler_module (kE:D
      ring,lE:E ring) (hE:D->E)),\c y. SND(kahler_module (kE,lE) hE) (hE c) y)
          (IMAGE (kahler_lift (k,l) (h:A->B) (FST(kahler_module (kE,lE)
              (hE:D->E)),\a y. SND(kahler_module (kE,lE) hE) ((iF:B->E) a) y)
                  (\z. kahler_d (kE,lE) hE (iF z))) bb)` MP_TAC THENL
   [MP_TAC(ISPECL [`kE:D ring`; `FST(kahler_module (kE,lE) (hE:D->E))`; `\c y.
       SND(kahler_module (kE,lE) (hE:D->E)) ((hE:D->E) c) y`;
      `{om | om IN group_carrier(FST(kahler_module (kE,lE) (hE:D->E))) /\ !w.
          curve_place (kE,lE) hE w ==> ?f. f IN w /\ om = SND(kahler_module
              (kE,lE) hE) f (kahler_d (kE,lE) hE (curve_uniformizer lE w))}`;
                  `IMAGE (kahler_lift (k,l) (h:A->B) (FST(kahler_module (kE,lE)
                      (hE:D->E)),\a y. SND(kahler_module (kE,lE) hE) ((iF:B->E)
                          a) y) (\z. kahler_d (kE,lE) hE (iF z))) bb`]
                              MODULE_SPAN_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT2 o REWRITE_RULE[module_basis] o check (fun
        th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "module_basis" with
          Failure _ -> false)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:(E->E)->bool) IN s ==> x IN t`) THEN
  MATCH_MP_TAC MODULE_SPAN_MONO THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_REWRITE_TAC[]) in
  prove
 (`!k l l' kE lE lE' (h:A->B) (ja:B->C) (jb:B->C) (i:A->D) (hE:D->E)
   (iF:B->E) (jaE:E->G) (jbE:E->G) (iF':C->G).
        algebraically_closed_field k /\ ring_char k = 0 /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?t. transcendental_over (k,l) h t /\
             finite_extension
              (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l)
              I) /\
        field_extension (k,l') (ja o h) /\ curve_over (k,l') (ja o h) /\
        (?t. transcendental_over (k,l') (ja o h) t /\
             finite_extension
              (subfield_generated l'
                (t INSERT IMAGE (ja o h) (ring_carrier k)),l')
              I) /\
        ring_homomorphism (l,l') ja /\ ring_homomorphism (l,l') jb /\
        (!x. x IN ring_carrier k ==> ja(h x) = jb(h x)) /\
        algebraic_extension (l,l') ja /\ algebraic_extension (l,l') jb /\
        algebraically_closed_field kE /\ field_extension (k,kE) i /\
        field_extension (kE,lE) hE /\ curve_over (kE,lE) hE /\
        (?t. transcendental_over (kE,lE) hE t /\
             finite_extension
              (subfield_generated lE (t INSERT IMAGE hE (ring_carrier kE)),
               lE)
              I) /\
        ring_homomorphism (l,lE) iF /\
        (!x. x IN ring_carrier k ==> iF(h x) = hE(i x)) /\
        subfield_generated lE
         (IMAGE hE (ring_carrier kE) UNION IMAGE iF (ring_carrier l)) = lE /\
        field_extension (kE,lE') (jaE o hE) /\
        curve_over (kE,lE') (jaE o hE) /\
        (?t. transcendental_over (kE,lE') (jaE o hE) t /\
             finite_extension
              (subfield_generated lE'
                (t INSERT IMAGE (jaE o hE) (ring_carrier kE)),lE')
              I) /\
        ring_homomorphism (l',lE') iF' /\
        (!x. x IN ring_carrier k ==> iF'(ja(h x)) = jaE(hE(i x))) /\
        subfield_generated lE'
         (IMAGE (jaE o hE) (ring_carrier kE) UNION
          IMAGE iF' (ring_carrier l')) = lE' /\
        ring_homomorphism (lE,lE') jaE /\ ring_homomorphism (lE,lE') jbE /\
        (!x. x IN ring_carrier kE ==> jaE(hE x) = jbE(hE x)) /\
        (!x. x IN ring_carrier l ==> jaE(iF x) = iF'(ja x)) /\
        (!x. x IN ring_carrier l ==> jbE(iF x) = iF'(jb x)) /\
        algebraic_extension (lE,lE') jaE /\ algebraic_extension (lE,lE') jbE
        ==> (!om. om IN group_carrier(FST(kahler_module (k,l) h))
              ==> kahler_lift (k,l) h
                   (FST(kahler_module (kE,lE) hE),
                    \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                   (\z. kahler_d (kE,lE) hE (iF z))
                   (curve_differential_trace (k,l,l') h ja
                     (kahler_lift (k,l) h
                       (FST(kahler_module (k,l') (jb o h)),
                        \a y. SND(kahler_module (k,l') (jb o h)) (jb a) y)
                       (\z. kahler_d (k,l') (jb o h) (jb z)) om)) =
                  curve_differential_trace (kE,lE,lE') hE jaE
                   (kahler_lift (kE,lE) hE
                     (FST(kahler_module (kE,lE') (jbE o hE)),
                      \a y. SND(kahler_module (kE,lE') (jbE o hE)) (jbE a) y)
                     (\z. kahler_d (kE,lE') (jbE o hE) (jbE z))
                     (kahler_lift (k,l) h
                       (FST(kahler_module (kE,lE) hE),
                        \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                       (\z. kahler_d (kE,lE) hE (iF z)) om))) /\
            (!om1 om2.
                om1 IN group_carrier(FST(kahler_module (k,l) h)) /\
                om2 IN group_carrier(FST(kahler_module (k,l) h)) /\
                kahler_lift (k,l) h
                 (FST(kahler_module (kE,lE) hE),
                  \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                 (\z. kahler_d (kE,lE) hE (iF z)) om1 =
                kahler_lift (k,l) h
                 (FST(kahler_module (kE,lE) hE),
                  \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                 (\z. kahler_d (kE,lE) hE (iF z)) om2
                ==> om1 = om2) /\
            (!om. om IN group_carrier(FST(kahler_module (k,l) h)) /\
                  (!w. curve_place (k,l) h w
                       ==> ?f. f IN w /\
                               om = SND(kahler_module (k,l) h) f
                                     (kahler_d (k,l) h
                                       (curve_uniformizer l w)))
                  ==> !w. curve_place (kE,lE) hE w
                          ==> ?f. f IN w /\
                                  kahler_lift (k,l) h
                                   (FST(kahler_module (kE,lE) hE),
                                    \a y. SND(kahler_module (kE,lE) hE)
                                           (iF a) y)
                                   (\z. kahler_d (kE,lE) hE (iF z)) om =
                                  SND(kahler_module (kE,lE) hE) f
                                   (kahler_d (kE,lE) hE
                                     (curve_uniformizer lE w))) /\
            (!eta. eta IN group_carrier(FST(kahler_module (kE,lE) hE)) /\
                   (!w. curve_place (kE,lE) hE w
                        ==> ?f. f IN w /\
                                eta = SND(kahler_module (kE,lE) hE) f
                                       (kahler_d (kE,lE) hE
                                         (curve_uniformizer lE w)))
                   ==> eta IN
                       group_carrier(FST(submodule_generated kE
                        (FST(kahler_module (kE,lE) hE),
                         \c y. SND(kahler_module (kE,lE) hE) (hE c) y)
                        (IMAGE
                          (kahler_lift (k,l) h
                            (FST(kahler_module (kE,lE) hE),
                             \a y. SND(kahler_module (kE,lE) hE) (iF a) y)
                            (\z. kahler_d (kE,lE) hE (iF z)))
                          {om | om IN group_carrier(FST(kahler_module (k,l) h))
                              /\
                                !w. curve_place (k,l) h w
                                    ==> ?f. f IN w /\
                                            om = SND(kahler_module (k,l) h) f
                                                  (kahler_d (k,l) h
                                                    (curve_uniformizer l
                                                        w))}))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  FIRST (map (fun th -> FIRST_ASSUM(ACCEPT_TAC o MATCH_MP (SPEC_ALL th)))
             [PL_PA; PL_PB; PL_PC; PL_PD]));;
