(* ========================================================================= *)
(* q-expansions of differentials along an algebra map into Laurent series:   *)
(* the definitions is_qexpansion_diff_along and qexpansion_diff_along and    *)
(* their six basic facts. The fields are k, f, l with field_extension (k,f)  *)
(* h and field_extension (k,l) g; the Laurent series over l are              *)
(* laurent_field l; the algebra map is a ring homomorphism sigmaq from f     *)
(* with sigmaq(h a) = laurent_const l (g a) on k; theta is laurent_theta;    *)
(* the Kahler module of f over k is kahler_module (k,f) h with D = kahler_d  *)
(* (k,f) h. The map phi is a homomorphism of the additive groups             *)
(* (k-linearity then follows from the f-clause); the choice-defined          *)
(* qexpansion_diff_along is the zero map when no such phi exists; equality   *)
(* of linear maps is equality on the Kahler carrier. The map of Kahler       *)
(* differentials along j : f -> f' (k acts on f' by j o h) is the            *)
(* kahler_lift of z |-> d(j z) into Omega(f'/k) as an f-module through j, as *)
(* in KAHLER_PULLBACK_SMUL_D (FLT/curvepullbackdiff.ml) and                  *)
(* KAHLER_BASE_CHANGE_MAP_GEN.                                               *)
(* Existence is the universal property of the Kahler module (KAHLER_LIFT,    *)
(* KAHLER_MODULE_UNIVERSAL) for the derivation theta o sigmaq into           *)
(* laurent_field l as an f-module through sigmaq                             *)
(* (QEXPANSION_DIFF_ALONG_DERIVATION).                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 7 theorems of this file are kept.    *)

needs "FLT/modcurve_diffqexp.ml";;

let is_qexpansion_diff_along = new_definition
 `is_qexpansion_diff_along (k:A ring,f:B ring) (h:A->B) (l:D ring)
          sigmaq phiq <=>
        group_homomorphism (FST(kahler_module (k,f) h),
                            ring_additive_group(laurent_field l)) phiq /\
        (!x. x IN ring_carrier f
             ==> phiq(kahler_d (k,f) h x) = laurent_theta l (sigmaq x)) /\
        (!c w. c IN ring_carrier f /\
               w IN group_carrier(FST(kahler_module (k,f) h))
               ==> phiq(SND(kahler_module (k,f) h) c w) =
                   ring_mul (laurent_field l) (sigmaq c) (phiq w))`;;

let qexpansion_diff_along = new_definition
 `qexpansion_diff_along (k:A ring,f:B ring) (h:A->B) (l:D ring) sigmaq =
        if ?phiq. is_qexpansion_diff_along (k,f) h l sigmaq phiq
        then @phiq. is_qexpansion_diff_along (k,f) h l sigmaq phiq
        else \w. ring_0 (laurent_field l)`;;

(* ------------------------------------------------------------------------- *)
(* laurent_field l as an f-module through sigmaq, theta o sigmaq a           *)
(* derivation into it, and the defining property as a module map             *)
(* ------------------------------------------------------------------------- *)

let QEXPANSION_DIFF_ALONG_DERIVATION = prove
 (`!k f l (h:A->B) (g:A->D) sigmaq.
        field_extension (k,f) h /\ field_extension (k,l) g /\
        ring_homomorphism (f,laurent_field l) sigmaq /\
        (!a. a IN ring_carrier k ==> sigmaq(h a) = laurent_const l (g a))
        ==> module f (ring_additive_group(laurent_field l),
                      \c. ring_mul (laurent_field l) (sigmaq c)) /\
            derivation (k,f) h
             (ring_additive_group(laurent_field l),
              \c. ring_mul (laurent_field l) (sigmaq c))
             (\x. laurent_theta l (sigmaq x)) /\
            (!phiq. is_qexpansion_diff_along (k,f) h l sigmaq phiq <=>
                   module_homomorphism f
                    (kahler_module (k,f) h,
                     (ring_additive_group(laurent_field l),
                      \c. ring_mul (laurent_field l) (sigmaq c))) phiq /\
                   (!x. x IN ring_carrier f
                        ==> phiq(kahler_d (k,f) h x) =
                            laurent_theta l (sigmaq x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,f:B ring) h /\
                ring_homomorphism(k:A ring,l:D ring) g /\ field l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; field_extension];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `laurent_field(l:D ring)` THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    MP_TAC(ISPEC `l:D ring` LAURENT_THETA_DERIVATION) THEN
    ASM_REWRITE_TAC[derivation; ring_module; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier f ==> sigmaq x IN ring_carrier(laurent_field l)) /\
      (!x y. x IN ring_carrier f /\ y IN ring_carrier (f:B ring)
             ==> sigmaq(ring_add f x y) =
                 ring_add (laurent_field(l:D ring)) (sigmaq x) (sigmaq y) /\
                 sigmaq(ring_mul f x y) =
                 ring_mul (laurent_field l) (sigmaq x) (sigmaq y))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
        `ring_homomorphism(f:B ring,laurent_field(l:D ring)) sigmaq` THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    REPEAT STRIP_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    GEN_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    REWRITE_TAC[is_qexpansion_diff_along] THEN BETA_TAC THEN
    REWRITE_TAC[CONJ_ACI]]);;

let IS_QEXPANSION_DIFF_ALONG_QEXPANSION_DIFF_ALONG = prove
 (`!k f l (h:A->B) (g:A->D) sigmaq.
        field_extension (k,f) h /\ field_extension (k,l) g /\
        ring_homomorphism (f,laurent_field l) sigmaq /\
        (!a. a IN ring_carrier k ==> sigmaq(h a) = laurent_const l (g a))
        ==> is_qexpansion_diff_along (k,f) h l sigmaq
             (qexpansion_diff_along (k,f) h l sigmaq)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP QEXPANSION_DIFF_ALONG_DERIVATION) THEN
  SUBGOAL_THEN
   `?phiq. is_qexpansion_diff_along (k:A ring,f:B ring) h (l:D ring)
             sigmaq phiq`
  ASSUME_TAC THENL
   [EXISTS_TAC
     `kahler_lift (k:A ring,f:B ring) h
       (ring_additive_group(laurent_field(l:D ring)),
        \c:B. ring_mul (laurent_field l) (sigmaq c))
       (\x:B. laurent_theta l (sigmaq x))` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:B ring`; `h:A->B`;
      `(ring_additive_group(laurent_field(l:D ring)),
        \c:B. ring_mul (laurent_field l) (sigmaq c))`;
      `\x:B. laurent_theta (l:D ring) (sigmaq x)`] KAHLER_LIFT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; SIMP_TAC[]];
    REWRITE_TAC[qexpansion_diff_along] THEN COND_CASES_TAC THENL
     [CONV_TAC SELECT_CONV THEN FIRST_ASSUM ACCEPT_TAC; ASM_SMT_TAC[]]]);;

let QEXPANSION_DIFF_ALONG_D = prove
 (`!k f l (h:A->B) (g:A->D) sigmaq x.
        field_extension (k,f) h /\ field_extension (k,l) g /\
        ring_homomorphism (f,laurent_field l) sigmaq /\
        (!a. a IN ring_carrier k ==> sigmaq(h a) = laurent_const l (g a)) /\
        x IN ring_carrier f
        ==> qexpansion_diff_along (k,f) h l sigmaq (kahler_d (k,f) h x) =
            laurent_theta l (sigmaq x)`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                         (a /\ b /\ c /\ d) ==> e ==> f`] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP IS_QEXPANSION_DIFF_ALONG_QEXPANSION_DIFF_ALONG) THEN
  SIMP_TAC[is_qexpansion_diff_along]);;

let QEXPANSION_DIFF_ALONG_SMUL = prove
 (`!k f l (h:A->B) (g:A->D) sigmaq c w.
        field_extension (k,f) h /\ field_extension (k,l) g /\
        ring_homomorphism (f,laurent_field l) sigmaq /\
        (!a. a IN ring_carrier k ==> sigmaq(h a) = laurent_const l (g a)) /\
        c IN ring_carrier f /\ w IN group_carrier(FST(kahler_module (k,f) h))
        ==> qexpansion_diff_along (k,f) h l sigmaq
             (SND(kahler_module (k,f) h) c w) =
            ring_mul (laurent_field l) (sigmaq c)
             (qexpansion_diff_along (k,f) h l sigmaq w)`,
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                         (a /\ b /\ c /\ d) ==> e ==> f`] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP IS_QEXPANSION_DIFF_ALONG_QEXPANSION_DIFF_ALONG) THEN
  SIMP_TAC[is_qexpansion_diff_along]);;
