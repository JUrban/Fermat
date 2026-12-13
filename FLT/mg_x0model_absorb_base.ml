(* ========================================================================= *)
(* ABSORPTION BY POWERS IN VALUATION RINGS AND REGULAR PROLONGATIONS.        *)
(*                                                                           *)
(* Let v be a valuation subring of a field k in which every nonzero element  *)
(* divides a power of every nonzero element of the maximal ideal (a          *)
(* valuation of rank at most one). Then                                      *)
(*                                                                           *)
(*  - for c not 0 and d outside v the powers of 1/d absorb 1/c: some         *)
(*    (1/d)^n * (1/c) lies in v (VALUATION_SUBRING_POW_ABSORB);              *)
(*  - for a regular prolongation (w,r) of v to a field l (FLT/               *)
(*    curveprolong.ml), an element e of w that is not 0 with residue 0 and   *)
(*    any f of l that is not 0: some e^n * f lies in w (REGULAR_             *)
(*    PROLONGATION_POW_ABSORB).                                              *)
(*                                                                           *)
(* The valuation subrings of an algebraic extension of the rationals have    *)
(* that property (X0NQ_VALUATION_DIVIDES_POW, from ALGEBRAIC_VALUATION_      *)
(* SUBRING_DIVIDES_POW of FLT/valuation_dim.ml).                             *)
(*                                                                           *)
(* The file has no premise. Its lemmas are used by the cusp law of the model *)
(* of X_0(N q) and by the description of the Gauss prolongation of the       *)
(* function field of X_0(N q) as a localized modular ring. It pins the       *)
(* numeral priorities after its needs lines and restores the interface and   *)
(* the type invention flag at its end.                                       *)
(* ========================================================================= *)

let mg_x0model_absorb_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Permutation/morelist.ml";;
needs "Multivariate/realanalysis.ml";;
needs "FLT/modcurve_coeffsmul.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_fibres.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/valuation_dim.ml";;
type_invention_error := true;;

let mg_x0model_absorb_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The map from the rationals of an algebraic extension.                     *)
(* ------------------------------------------------------------------------- *)

(* The map from the rationals is a ring homomorphism.                        *)
let X0NQ_HQ_HOMOMORPHISM = prove
 (`!(k0:B ring) (hq:real->B).
        algebraic_extension(rational_field,k0) hq
        ==> ring_homomorphism(rational_field,k0) hq`,
  MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
            FIELD_EXTENSION_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Absorption in a valuation ring and in a regular prolongation.             *)
(* ------------------------------------------------------------------------- *)

(* In a valuation subring v in which every nonzero element divides a         *)
(* power of every nonzero non-unit, the powers of 1/d, d outside v,          *)
(* absorb every 1/c.                                                         *)
let RING_DIV_CANCEL_LEMMA = RING_RULE
 `!r (c:A) z ic.
      c IN ring_carrier r /\ z IN ring_carrier r /\ ic IN ring_carrier r /\
      ring_mul r c ic = ring_1 r
      ==> ring_mul r (ring_mul r c z) ic = z`;;

let VALUATION_SUBRING_POW_ABSORB = prove
 (`!(k:A ring) v c d.
        valuation_subring k v /\
        (!x y. x IN v /\ ~(x = ring_0 k) /\
               y IN v /\ ~(y = ring_0 k) /\ ~(ring_inv k y IN v)
               ==> ?n. ring_divides (subring_generated k v) x
                                    (ring_pow k y n)) /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        d IN ring_carrier k /\ ~(d IN v)
        ==> ?n. ring_mul k (ring_pow k (ring_inv k d) n) (ring_inv k c) IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (d:A) IN v /\ ~(ring_inv k d = ring_0 k) /\
    ring_inv k (ring_inv k d) = d /\ ring_inv k c IN ring_carrier k /\
    ring_mul k c (ring_inv k c) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INV_EQ_0; RING_INV; FIELD_MUL_RINV] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[];
      MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(c:A) IN v` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`c:A`; `ring_inv k (d:A)`] o check (fun th ->
      can (find_term ((=) `ring_divides:A ring->A->A->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[ring_divides; CONJUNCT2 SUBRING_GENERATED] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o
      CONJUNCT2) THEN
    SUBGOAL_THEN
     `ring_mul k (ring_mul k (c:A) z) (ring_inv k c) = z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_DIV_CANCEL_LEMMA THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    EXISTS_TAC `0` THEN ASM_SIMP_TAC[ring_pow; RING_MUL_LID] THEN
    ASM_MESON_TAC[]]);;

(* For a regular prolongation (w,r) of such a valuation subring v: if e      *)
(* lies in the maximal ideal of w (r e = 0) and is not 0, some e^n f lies    *)
(* in w.                                                                     *)
let RING_SCALE_POW_LEMMA = RING_RULE
 `!r (a:A) d en hic hc f.
      a IN ring_carrier r /\ d IN ring_carrier r /\ en IN ring_carrier r /\
      hic IN ring_carrier r /\ hc IN ring_carrier r /\ f IN ring_carrier r /\
      ring_mul r a d = ring_1 r /\ ring_mul r hic hc = ring_1 r
      ==> ring_mul r (ring_mul r a hic)
                     (ring_mul r (ring_mul r d en) (ring_mul r hc f)) =
          ring_mul r en f`;;

let REGULAR_PROLONGATION_POW_ABSORB = prove
 (`!k l (h:A->B) v (fb:C ring) s w r e f.
        field_extension (k,l) h /\ valuation_subring k v /\
        (!x y. x IN v /\ ~(x = ring_0 k) /\
               y IN v /\ ~(y = ring_0 k) /\ ~(ring_inv k y IN v)
               ==> ?n. ring_divides (subring_generated k v) x
                                    (ring_pow k y n)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        e IN w /\ ~(e = ring_0 l) /\ r e = ring_0 fb /\
        f IN ring_carrier l /\ ~(f = ring_0 l)
        ==> ?n. ring_mul l (ring_pow l e n) f IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CHART_FIBRE_REGPRO_RING) THEN
  SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k /\ (h:A->B) a IN w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`] CHART_FIBRE_REGPRO_CONST) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [ring_monomorphism]) THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let cl = CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] th) in
    MP_TAC(SPEC `f:B` (last cl)) THEN MP_TAC(SPEC `e:B` (last cl))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~((d:A) IN v)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((r:B->C)(ring_mul l (h(d:A)) e) = ring_0 fb)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~((r:B->C)(ring_mul l (h(ring_0 k:A)) f) = ring_0 fb)` THEN
    SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ASM_SIMP_TAC[RING_MUL_LZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; IN_SUBRING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `c:A`; `d:A`]
    VALUATION_SUBRING_POW_ABSORB) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) d IN ring_carrier l /\ h c IN ring_carrier l /\
    h(ring_inv k d) IN ring_carrier l /\ h(ring_inv k c) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B)(ring_inv k d)) (h d) = ring_1 l /\
    ring_mul l (h(ring_inv k c)) (h c) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1; RING_INV;
                  FIELD_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (e:B) n) f =
    ring_mul l
     (h(ring_mul k (ring_pow k (ring_inv k (d:A)) n) (ring_inv k c)))
     (ring_mul l (ring_pow l (ring_mul l (h d) e) n) (ring_mul l (h c) f))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(h:A->B)(ring_mul k (ring_pow k (ring_inv k d) n) (ring_inv k c)) =
      ring_mul l (ring_pow l (h(ring_inv k d)) n) (h(ring_inv k c))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW;
                    RING_INV];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SCALE_POW_LEMMA THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_MUL_POW; RING_POW_ONE];
    MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* Algebraic extensions of the rationals.                                    *)
(* ------------------------------------------------------------------------- *)

(* In a valuation subring of an algebraic extension of the rationals every   *)
(* nonzero element divides a power of every nonzero element of the maximal   *)
(* ideal (ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW in the form that           *)
(* REGULAR_PROLONGATION_POW_ABSORB takes).                                   *)
let X0NQ_VALUATION_DIVIDES_POW = prove
 (`!(k0:B ring) (hq:real->B) v m.
        field k0 /\ algebraic_extension(rational_field,k0) hq /\
        valuation_subring k0 v /\ maximal_ideal (subring_generated k0 v) m
        ==> !x y. x IN v /\ ~(x = ring_0 k0) /\
                  y IN v /\ ~(y = ring_0 k0) /\ ~(ring_inv k0 y IN v)
                  ==> ?n. ring_divides (subring_generated k0 v) x
                                       (ring_pow k0 y n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP X0NQ_HQ_HOMOMORPHISM) THEN
  MATCH_MP_TAC ALGEBRAIC_VALUATION_SUBRING_DIVIDES_POW THEN
  EXISTS_TAC `m:B->bool` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    REWRITE_TAC[algebraic_extension] THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_MESON_TAC[ALGEBRAIC_EXTENSION_RATIONAL_PRIME_SUBFIELD];
    MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

the_interface := mg_x0model_absorb_base_saved_interface;;
type_invention_error := mg_x0model_absorb_base_saved_tie;;
