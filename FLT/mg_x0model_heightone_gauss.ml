(* ========================================================================= *)
(* Primes of height one over q of the j-integral closure of X_0(N q): Gauss  *)
(* lemmas for Laurent series.                                                *)
(*                                                                           *)
(* A Laurent series with coefficients in a subring one of which is 1 has     *)
(* nonzero coefficientwise reduction (LAURENT_COEFFMAP_PRIMITIVE_NONZERO);   *)
(* the Gauss lemma for series over a valuation ring v with a reduction that  *)
(* kills the nonunits: if c y = x for series x, y over v and y has nonzero   *)
(* reduction, then the constant c lies in v                                  *)
(* (LAURENT_INTEGRAL_COEFFS_GAUSS_CONST).                                    *)
(*                                                                           *)
(* A nonzero function of the field over Kf is a constant of Kf times a       *)
(* quotient of two series over v INTER Kf that each have a coefficient 1     *)
(* (NODE_FIELD_OVER_PRIMITIVE_FRACTION). A function over Kf in the localized *)
(* ring of v is a quotient x / z of series over v INTER Kf, z with a         *)
(* coefficient 1 (MODULAR_LOCALIZED_OVER_PRIMITIVE_FRACTION): the constant   *)
(* lies in v by the Gauss lemma.                                             *)
(*                                                                           *)
(* The needs lines stand in the order of a fresh load. The file pins the     *)
(* numeral priorities after its needs lines and restores the interface and   *)
(* the type invention flag at its end.                                       *)
(* ========================================================================= *)

let mg_x0model_heightone_gauss_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* Priorities and flag as mg_x0model_heightone_unit.ml set them here. *)
let mg_x0model_heightone_gauss_saved_tie_1 = !type_invention_error;;
type_invention_error := false;;
needs "FLT/riemannsurface.ml";;
needs "FLT/modcurve_x0degree.ml";;
needs "FLT/integralfinite.ml";;
needs "FLT/modcurve_nodeordgen.ml";;
needs "Library/agm.ml";;
needs "FLT/modcurve_heckeprime.ml";;
(* Priorities and flag as mg_x0model_heightone_unit.ml set them here. *)
type_invention_error := false;;
needs "FLT/ratfuncreduction.ml";;
(* Priorities and flag as mg_x0model_heightone_unit.ml set them here. *)
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
(* Priorities and flag as mg_x0model_heightone_unit.ml set them here. *)
type_invention_error := mg_x0model_heightone_gauss_saved_tie_1;;
type_invention_error := false;;
needs "FLT/mg_x0node_gauss_base.ml";;
type_invention_error := true;;

let mg_x0model_heightone_gauss_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A Laurent series with coefficients in a subring v of l one of which is    *)
(* 1 has nonzero coefficientwise reduction.                                  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_PRIMITIVE_NONZERO = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) y i.
        field l /\ field k /\ v subring_of l /\
        ring_homomorphism(subring_generated l v,k) red /\
        y IN laurent_integral_coeffs l v /\
        laurent_coeff l i y = ring_1 l
        ==> ~(laurent_coeffmap (l,k) red y = ring_0(laurent_field k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT2) THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `k:C ring`; `red:B->C`]
    RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `laurent_coeff (k:C ring) i`) THEN
  ASM_SIMP_TAC[LRF_COEFF_0; FIELD_NONTRIVIAL]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss lemma for Laurent series over a valuation ring v of l whose     *)
(* reduction red kills the nonunits of v. If c y = x for a constant c of l   *)
(* and series x, y with coefficients in v, and the reduction of y is not 0,  *)
(* then c lies in                                                            *)
(* v. (Otherwise 1 / c is a nonunit of v and y = (1 / c) x reduces to 0.)    *)
(* ------------------------------------------------------------------------- *)

let LAURENT_INTEGRAL_COEFFS_GAUSS_CONST = prove
 (`!(l:B ring) (k:C ring) v (red:B->C) c x y.
        field k /\ valuation_subring l v /\
        ring_homomorphism(subring_generated l v,k) red /\
        (!t. t IN v /\ ~(ring_inv l t IN v) ==> red t = ring_0 k) /\
        c IN ring_carrier l /\
        x IN laurent_integral_coeffs l v /\
        y IN laurent_integral_coeffs l v /\
        ~(laurent_coeffmap (l,k) red y = ring_0(laurent_field k)) /\
        ring_mul (laurent_field l) (laurent_const l c) y = x
        ==> c IN v`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk vs rh rk cc xi yi nz eq" THEN
  USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "val"))) THEN
  REMOVE_THEN "nz" MP_TAC THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(c:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((c:B) IN v)` THEN
    ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (c:B) IN v` ASSUME_TAC THENL
   [REMOVE_THEN "val" (MP_TAC o SPEC `c:B`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(red:B->C)(ring_inv l c) = ring_0 k` ASSUME_TAC THENL
   [USE_THEN "rk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv l (ring_inv l (c:B)) = c` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "xi" (MP_TAC o
    REWRITE_RULE[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]) THEN
  USE_THEN "yi" (MP_TAC o
    REWRITE_RULE[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]) THEN
  REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yv")) THEN
  ASM_SIMP_TAC[LAURENT_COEFF_CONST_MUL] THEN
  DISCH_THEN(LABEL_TAC "xv" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:B ring`; `k:C ring`; `v:B->bool`; `red:B->C`;
                 `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:C ring` THEN
  ASM_SIMP_TAC[RING_0; LRF_COEFF_0] THEN X_GEN_TAC `i:int` THEN
  SUBGOAL_THEN
   `laurent_coeff l i (y:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) subring_of l` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeff l i (y:((1->num)->B)#((1->num)->B)->bool) =
    ring_mul l (ring_inv l c) (ring_mul l c (laurent_coeff l i y))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP VALUATION_SUBRING_REDUCTION_CLAUSES
   (CONJ (ASSUME `valuation_subring (l:B ring) v`)
         (ASSUME `ring_homomorphism (subring_generated (l:B ring) v,
                                      (k:C ring)) red`))) THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[el 7 (CONJUNCTS th); el 3 (CONJUNCTS th);
                 RING_MUL_LZERO]));;

(* ------------------------------------------------------------------------- *)
(* Two identities of commutative rings for the proofs below.                 *)
(* ------------------------------------------------------------------------- *)

let mg_x0hg_fraction_identity = RING_RULE
 `!r (f:A) a b d y z.
     f IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
     d IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
     ring_mul r a b = ring_1 r /\
     ring_mul r f (ring_mul r b z) = ring_mul r d y
     ==> ring_mul r f z = ring_mul r (ring_mul r a d) y`;;

let mg_x0hg_cross_identity = RING_RULE
 `!r (f:A) s t c y z.
     f IN ring_carrier r /\ s IN ring_carrier r /\ t IN ring_carrier r /\
     c IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
     ring_mul r f s = t /\ ring_mul r f z = ring_mul r c y
     ==> ring_mul r c (ring_mul r y s) = ring_mul r t z`;;

(* ------------------------------------------------------------------------- *)
(* v a valuation ring of k0 whose trace on the subfield Kf is a discrete     *)
(* valuation ring. A function f, not 0, of the field generated over Kf by j  *)
(* and j(q^n) is a constant c of Kf times a quotient y / z of two series     *)
(* with coefficients in v INTER Kf that each have a coefficient 1.           *)
(* ------------------------------------------------------------------------- *)

let NODE_FIELD_OVER_PRIMITIVE_FRACTION = prove
 (`!(k0:B ring) (hq:real->B) n v Kf f.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(n = 0) /\
        valuation_subring k0 v /\ Kf subfield_of k0 /\
        DVR(subring_generated k0 (coeff_subring v Kf)) /\
        f IN node_field_over k0 n Kf /\ ~(f = ring_0(laurent_field k0))
        ==> ?c y z. c IN Kf /\
                    y IN laurent_integral_coeffs k0 (coeff_subring v Kf) /\
                    z IN laurent_integral_coeffs k0 (coeff_subring v Kf) /\
                    (?i. laurent_coeff k0 i y = ring_1 k0) /\
                    (?i. laurent_coeff k0 i z = ring_1 k0) /\
                    ring_mul (laurent_field k0) f z =
                    ring_mul (laurent_field k0) (laurent_const k0 c) y`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk hq nz vs kf dvr fl fn" THEN
  USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  USE_THEN "kf" (ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN `coeff_subring v Kf subring_of (k0:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[coeff_subring; SUBRING_OF_INTER]; ALL_TAC] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  INTRO_TAC "ch cc cf" THEN
  SUBGOAL_THEN
   `(!a:B. a IN coeff_subring v Kf ==> a IN Kf /\ a IN ring_carrier k0) /\
    (!u. u IN laurent_integral_coeffs k0 (coeff_subring v Kf)
         ==> u IN ring_carrier(laurent_field (k0:B ring)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "sub") (LABEL_TAC "car")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `a:B` THEN REWRITE_TAC[coeff_subring; IN_INTER] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(Kf:B->bool) subring_of k0` THEN
      REWRITE_TAC[subring_of; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field k0)`
  (LABEL_TAC "fc") THENL
   [USE_THEN "fl" MP_TAC THEN REWRITE_TAC[node_field_over] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`; `v:B->bool`;
                 `Kf:B->bool`; `f:((1->num)->B)#((1->num)->B)->bool`]
    NODE_FIELD_OVER_INTEGRAL_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `z0:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "y0i") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "z0i") (CONJUNCTS_THEN2 (K ALL_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "z0n") (LABEL_TAC "e0")))))))) THEN
  SUBGOAL_THEN
   `~(y0:((1->num)->B)#((1->num)->B)->bool = ring_0(laurent_field k0))`
  ASSUME_TAC THENL
   [REMOVE_THEN "e0" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `coeff_subring (v:B->bool) Kf`;
                 `y0:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_INTEGRAL_COEFFS_PRIMITIVE_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cy:B`
   (X_CHOOSE_THEN `y1:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "cyi") (CONJUNCTS_THEN2 (LABEL_TAC "cyn")
       (CONJUNCTS_THEN2 (LABEL_TAC "y1i") (CONJUNCTS_THEN2
         (SUBST_ALL_TAC o SYM) (CONJUNCTS_THEN2 (K ALL_TAC)
           (LABEL_TAC "y1c")))))))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `coeff_subring (v:B->bool) Kf`;
                 `z0:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_INTEGRAL_COEFFS_PRIMITIVE_PART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cz:B`
   (X_CHOOSE_THEN `z1:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "czi") (CONJUNCTS_THEN2 (LABEL_TAC "czn")
       (CONJUNCTS_THEN2 (LABEL_TAC "z1i") (CONJUNCTS_THEN2
         (SUBST_ALL_TAC o SYM) (CONJUNCTS_THEN2 (K ALL_TAC)
           (LABEL_TAC "z1c")))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k0 (ring_inv k0 cz) (cy:B)`;
    `y1:((1->num)->B)#((1->num)->B)->bool`;
    `z1:((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cy IN Kf /\ cy IN ring_carrier k0 /\
    cz IN Kf /\ (cz:B) IN ring_carrier k0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k0 (ring_mul k0 (ring_inv k0 cz) (cy:B)) =
    ring_mul (laurent_field k0) (laurent_const k0 (ring_inv k0 cz))
                                (laurent_const k0 cy) /\
    ring_mul (laurent_field k0) (laurent_const k0 (ring_inv k0 cz))
                                (laurent_const k0 cz) =
    ring_1(laurent_field k0)`
  (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [USE_THEN "ch" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV;
                   FIELD_MUL_LINV; MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  MATCH_MP_TAC mg_x0hg_fraction_identity THEN
  EXISTS_TAC `laurent_const k0 (cz:B)` THEN
  ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* A function f of the field over Kf that lies in the localized ring of v    *)
(* (f s = r with r, s in the modular ring of v and the reduction of s not 0) *)
(* is a quotient x / z of two series with coefficients in v INTER Kf, z with *)
(* a coefficient 1: f z = c y as above, c y s = r z, and c lies in v by the  *)
(* Gauss lemma for series. The reduction red kills the nonunits of v.        *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LOCALIZED_OVER_PRIMITIVE_FRACTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) n v (red:B->A) Kf f.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(n = 0) /\
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        (!t. t IN v /\ ~(ring_inv k0 t IN v) ==> red t = ring_0 k) /\
        Kf subfield_of k0 /\
        DVR(subring_generated k0 (coeff_subring v Kf)) /\
        f IN node_field_over k0 n Kf /\
        f IN modular_localized (k0,k) v red n
        ==> ?x z. x IN laurent_integral_coeffs k0 (coeff_subring v Kf) /\
                  z IN laurent_integral_coeffs k0 (coeff_subring v Kf) /\
                  (?i. laurent_coeff k0 i z = ring_1 k0) /\
                  ring_mul (laurent_field k0) f z = x`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk hq nz vs fr rh rk kf dvr fl fm" THEN
  USE_THEN "vs" (MP_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  USE_THEN "kf" (ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN `coeff_subring v Kf subring_of (k0:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[coeff_subring; SUBRING_OF_INTER]; ALL_TAC] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  INTRO_TAC "ch cc cf" THEN
  MP_TAC(ISPECL [`k0:B ring`; `coeff_subring (v:B->bool) Kf`]
    LAURENT_INTEGRAL_COEFFS_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ls") THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`]
    LAURENT_INTEGRAL_COEFFS_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "lv") THEN
  ASM_CASES_TAC
   `f:((1->num)->B)#((1->num)->B)->bool = ring_0(laurent_field k0)` THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_0(laurent_field (k0:B ring))`;
      `ring_1(laurent_field (k0:B ring))`] THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; RING_MUL_LZERO; RING_1] THEN
    EXISTS_TAC `&0:int` THEN
    USE_THEN "ch" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `n:num`; `v:B->bool`;
                 `Kf:B->bool`; `f:((1->num)->B)#((1->num)->B)->bool`]
    NODE_FIELD_OVER_PRIMITIVE_FRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B`
   (X_CHOOSE_THEN `y1:((1->num)->B)#((1->num)->B)->bool`
    (X_CHOOSE_THEN `z1:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "ck") (CONJUNCTS_THEN2 (LABEL_TAC "y1i")
       (CONJUNCTS_THEN2 (LABEL_TAC "z1i") (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `iy:int` (LABEL_TAC "y1c"))
         (CONJUNCTS_THEN2 (LABEL_TAC "z1c") (LABEL_TAC "fz"))))))))) THEN
  USE_THEN "fm" (MP_TAC o REWRITE_RULE
   [MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc")
   (X_CHOOSE_THEN `r0:((1->num)->B)#((1->num)->B)->bool`
    (X_CHOOSE_THEN `s0:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "rm") (CONJUNCTS_THEN2 (LABEL_TAC "sm")
       (CONJUNCTS_THEN2 (LABEL_TAC "sn") (LABEL_TAC "es"))))))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `n:num`]
    MODULAR_RING_SUBSET_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "mr") THEN
  SUBGOAL_THEN
   `!u. u IN laurent_integral_coeffs k0 (coeff_subring v Kf)
        ==> u IN laurent_integral_coeffs (k0:B ring) v`
  (LABEL_TAC "mono") THENL
   [REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM; coeff_subring;
                IN_INTER] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r0:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs k0 v /\
    (s0:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs k0 v /\
    (y1:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs k0 v /\
    (z1:((1->num)->B)#((1->num)->B)->bool) IN laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN laurent_integral_coeffs k0 v
        ==> u IN ring_carrier(laurent_field (k0:B ring))`
  (LABEL_TAC "car") THENL
   [SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier k0` ASSUME_TAC THENL
   [UNDISCH_TAC `(Kf:B->bool) subring_of k0` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `c:B`;
    `ring_mul (laurent_field k0)
       (r0:((1->num)->B)#((1->num)->B)->bool) z1`;
    `ring_mul (laurent_field k0)
       (y1:((1->num)->B)#((1->num)->B)->bool) s0`]
   LAURENT_INTEGRAL_COEFFS_GAUSS_CONST) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                     `y1:((1->num)->B)#((1->num)->B)->bool`;
                     `s0:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_COEFFMAP_INTEGRAL_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                     `y1:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_COEFFMAP_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                     `s0:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_COEFFMAP_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN] THEN
      MATCH_MP_TAC LAURENT_COEFFMAP_PRIMITIVE_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`v:B->bool`; `iy:int`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC mg_x0hg_cross_identity THEN
      EXISTS_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (laurent_field k0) (laurent_const k0 (c:B))
       (y1:((1->num)->B)#((1->num)->B)->bool)`;
    `z1:((1->num)->B)#((1->num)->B)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0] THEN
  ASM_REWRITE_TAC[coeff_subring; IN_INTER]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_heightone_gauss_saved_interface;;
type_invention_error := mg_x0model_heightone_gauss_saved_tie;;
