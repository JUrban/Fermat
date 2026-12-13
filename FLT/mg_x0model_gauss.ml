(* ========================================================================= *)
(* THE GAUSS PROLONGATION OF THE FUNCTION FIELD OF X_0(N).                   *)
(*                                                                           *)
(* Let k0 be a field with a valuation ring v and residue field k through     *)
(* red: v -> k (onto, with kernel the nonunits of v). The function field of  *)
(* X_0(N) over k0 is x0_function_field k0 N, the field generated inside the  *)
(* Laurent series over k0 by the constants, j(q) and j(q^N). Its localized   *)
(* modular ring modular_localized (k0,k) v red N (the quotients r / s of     *)
(* polynomials in j(q), j(q^N) over v, the reduction of s not 0; FLT/        *)
(* modcurve_charpred.ml) with the reduction modular_red_loc_hom (k0,k) v     *)
(* red N (r / s goes to the quotient of the reductions of the coefficients)  *)
(* is a regular prolongation of v (FLT/curveprolong.ml) with residue         *)
(* field x0_function_field k N and the constants through red:                *)
(*                                                                           *)
(*   X0N_GAUSS_REGULAR_PROLONGATION                                          *)
(*                                                                           *)
(* under the two inputs of the theorems on the localized ring: the equation  *)
(* of the level (integer coefficients c, monic of degree dedekind_psi N in   *)
(* its first variable, satisfied by j(q) and j(q^N) over the rationals) and  *)
(* the degree dedekind_psi N of x0_function_field k N over k(j). For a       *)
(* valuation over a prime that does not divide N this is the valuation of    *)
(* the good reduction of X_0(N): the Gauss valuation of the q-expansions.    *)
(*                                                                           *)
(* The seven clauses of a regular prolongation:                              *)
(*  - a valuation subring: MEM_OR_INV_MEM_MODULAR_LOCALIZED of FLT/          *)
(*    modcurve_charpredinv.ml (f or 1/f lies in the localized ring);         *)
(*  - its constants are those of v (X0N_GAUSS_CONSTANTS);                    *)
(*  - the reduction is a ring homomorphism onto the function field over k    *)
(*    (LAURENT_RED_LOC_HOMOMORPHISM, MODULAR_RED_LOC_HOM_MEM, EXISTS_        *)
(*    MODULAR_RED_LOC_HOM_EQ) whose kernel is the set of the nonunits        *)
(*    (X0N_GAUSS_KERNEL) and which is red on the constants;                  *)
(*  - every function that is not 0 is a constant times a unit                *)
(*    (X0N_GAUSS_SCALING: MODULAR_RING_FRACTION and MODULAR_RING_CONTENT_    *)
(*    FACTOR of FLT/modcurve_charpredinv.ml).                                *)
(* X0N_GAUSS_FACTS and X0N_GAUSS_FRACTIONS collect what the tree has on the  *)
(* two rings in the form used here.                                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_gauss_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_charpredinv.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "100/perfect.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fmbasics.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gluedata.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/integralfinite.ml";;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/curvealgcompositum.ml";;
type_invention_error := true;;

let mg_x0model_gauss_saved_interface = !the_interface;;
prioritize_num();;
(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism on a subring w of r with values in a subfield of r'   *)
(* is a ring homomorphism between the subring and the subfield, when w lies  *)
(* in a subfield of r that is taken as the ambient ring.                     *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUBRING_OF_SUBFIELDS_GENERATED = prove
 (`!(r:A ring) s (r':B ring) s' w f.
        w subring_of r /\ w SUBSET ring_carrier(subfield_generated r s) /\
        ring_homomorphism(subring_generated r w,r') f /\
        IMAGE f w SUBSET ring_carrier(subfield_generated r' s')
        ==> ring_homomorphism
             (subring_generated (subfield_generated r s) w,
              subfield_generated r' s') f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A->bool) subring_of subfield_generated r s`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBRING_OF_SUBFIELD_GENERATED_EQ]; ALL_TAC] THEN
  UNDISCH_TAC `ring_homomorphism(subring_generated r w,r') (f:A->B)` THEN
  REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED;
              CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

(* ========================================================================= *)
(* 1. THE LOCALIZED MODULAR RING AND ITS REDUCTION.                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The rings: the modular ring lies in the series over v, the localized      *)
(* ring is a subring of the series field inside the function field of the    *)
(* level, the reduction is a ring homomorphism into the function field over  *)
(* the residue field, multiplicative on the modular ring and the reduction   *)
(* map of v on the constants.                                                *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_FACTS = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) N.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(N = 0)
        ==> field k0 /\ v subring_of k0 /\
            field(laurent_field k0) /\ field(laurent_field k) /\
            modular_ring k0 v N subring_of laurent_field k0 /\
            modular_ring k0 v N SUBSET laurent_integral_coeffs k0 v /\
            modular_localized (k0,k) v red N subring_of laurent_field k0 /\
            modular_localized (k0,k) v red N SUBSET
            ring_carrier(x0_function_field k0 N) /\
            ring_homomorphism
             (subring_generated (laurent_field k0)
                (modular_localized (k0,k) v red N),laurent_field k)
             (modular_red_loc_hom (k0,k) v red N) /\
            (!f. f IN modular_localized (k0,k) v red N
                 ==> modular_red_loc_hom (k0,k) v red N f IN
                     ring_carrier(x0_function_field k N)) /\
            (!x. x IN modular_ring k0 v N
                 ==> x IN ring_carrier(laurent_field k0) /\
                     laurent_coeffmap (k0,k) red x IN
                     ring_carrier(laurent_field k)) /\
            (!x y. x IN modular_ring k0 v N /\ y IN modular_ring k0 v N
                   ==> laurent_coeffmap (k0,k) red
                         (ring_mul (laurent_field k0) x y) =
                       ring_mul (laurent_field k)
                         (laurent_coeffmap (k0,k) red x)
                         (laurent_coeffmap (k0,k) red y)) /\
            (!a. a IN v
                 ==> laurent_const k0 a IN modular_ring k0 v N /\
                     laurent_coeffmap (k0,k) red (laurent_const k0 a) =
                     laurent_const k (red a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `modular_ring (k0:B ring) v N subring_of laurent_field k0 /\
    modular_ring k0 v N SUBSET laurent_integral_coeffs k0 v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_RING_SUBSET_INTEGRAL_COEFFS] THEN
    REWRITE_TAC[MODULAR_RING; SUBRING_SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `modular_localized (k0,k) v (red:B->A) N subring_of laurent_field k0`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_LOCALIZED] THEN
    MATCH_MP_TAC LAURENT_LOCALIZED_AT_KER_SUBRING THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_LOCALIZED_SUBSET_X0_FUNCTION_FIELD THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MODULAR_LOCALIZED; MODULAR_RED_LOC_HOM] THEN
    MATCH_MP_TAC LAURENT_RED_LOC_HOMOMORPHISM THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_RED_LOC_HOM_MEM THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[LAURENT_COEFFMAP_INTEGRAL; SUBSET; subring_of];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_MUL THEN
    EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[MODULAR_RING] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      REWRITE_TAC[IN_UNION; IN_INSERT; IN_IMAGE] THEN
      MP_TAC(ISPEC `k0:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[subring_of; SUBSET];
      MATCH_MP_TAC LAURENT_COEFFMAP_INTEGRAL_CONST THEN
      EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Fractions: an element of the localized ring is a quotient r / s of        *)
(* elements of the modular ring with nonzero reduction of s, every such      *)
(* quotient lies in the localized ring and its reduction is the quotient of  *)
(* the reductions; on the modular ring the reduction is that of the          *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_FRACTIONS = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) N.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(N = 0)
        ==> (!f. f IN modular_localized (k0,k) v red N
                 ==> ?r s. r IN modular_ring k0 v N /\
                           s IN modular_ring k0 v N /\
                           ~(laurent_coeffmap (k0,k) red s =
                             ring_0(laurent_field k)) /\
                           ring_mul (laurent_field k0) f s = r) /\
            (!f r s. f IN ring_carrier(laurent_field k0) /\
                     r IN modular_ring k0 v N /\
                     s IN modular_ring k0 v N /\
                     ~(laurent_coeffmap (k0,k) red s =
                       ring_0(laurent_field k)) /\
                     ring_mul (laurent_field k0) f s = r
                     ==> f IN modular_localized (k0,k) v red N /\
                         ring_mul (laurent_field k)
                           (modular_red_loc_hom (k0,k) v red N f)
                           (laurent_coeffmap (k0,k) red s) =
                         laurent_coeffmap (k0,k) red r) /\
            (!r. r IN modular_ring k0 v N
                 ==> r IN modular_localized (k0,k) v red N /\
                     modular_red_loc_hom (k0,k) v red N r =
                     laurent_coeffmap (k0,k) red r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP X0N_GAUSS_FACTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER; IN_ELIM_THM] THEN
    MESON_TAC[];
    MAP_EVERY X_GEN_TAC
     [`f:((1->num)->B)#((1->num)->B)->bool`;
      `r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:((1->num)->B)#((1->num)->B)->bool) IN
      modular_localized (k0,k) v (red:B->A) N`
    ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_LOCALIZED; LAURENT_LOCALIZED_AT_KER;
                  IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
      `modular_ring (k0:B ring) v N`;
      `f:((1->num)->B)#((1->num)->B)->bool`;
      `r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`] LAURENT_RED_LOC_SPEC) THEN
    ASM_REWRITE_TAC[GSYM MODULAR_LOCALIZED; GSYM MODULAR_RED_LOC_HOM];
    DISCH_THEN(LABEL_TAC "fr") THEN
    X_GEN_TAC `r:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
      LAURENT_COEFFMAP_INTEGRAL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(r:((1->num)->B)#((1->num)->B)->bool) IN
      modular_localized (k0,k) v (red:B->A) N`
    ASSUME_TAC THENL
     [USE_THEN "fr" (MP_TAC o SPECL
       [`r:((1->num)->B)#((1->num)->B)->bool`;
        `r:((1->num)->B)#((1->num)->B)->bool`;
        `ring_1 (laurent_field (k0:B ring))`]) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID] THEN
      ASM_MESON_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULAR_RED_LOC_HOM_EQ_COEFF_RED THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The constants of the localized ring are those of v.                       *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_CONSTANTS = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) N x.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(N = 0) /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        x IN ring_carrier k0
        ==> (laurent_const k0 x IN modular_localized (k0,k) v red N <=>
             x IN v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (LABEL_TAC "mr"))) THEN
  EQ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  DISCH_TAC THEN ASM_CASES_TAC `(x:B) IN v` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ex" (MP_TAC o SPEC `laurent_const (k0:B ring) x`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(x:B = ring_0 k0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k0 (x:B) IN v /\ (red:B->A) (ring_inv k0 x) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `valuation_subring k0 (v:B->bool)` THEN
      REWRITE_TAC[valuation_subring] THEN
      DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc") (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k0) (laurent_const k0 (ring_inv k0 (x:B)))
      (laurent_const k0 x) = ring_1 (laurent_field k0)`
  ASSUME_TAC THENL
   [USE_THEN "hc" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)] THEN
      MP_TAC(SPECL [`ring_inv k0 (x:B)`; `x:B`]
        (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s = ring_mul (laurent_field k0) (laurent_const k0 (ring_inv k0 (x:B))) r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_field (k0:B ring)`; `laurent_const (k0:B ring) x`;
      `laurent_const k0 (ring_inv k0 (x:B))`;
      `s:((1->num)->B)#((1->num)->B)->bool`;
      `r:((1->num)->B)#((1->num)->B)->bool`]
     (RING_RULE
      `!(L:X ring) a y s r.
          a IN ring_carrier L /\ y IN ring_carrier L /\
          s IN ring_carrier L /\ r IN ring_carrier L /\
          ring_mul L y a = ring_1 L /\ ring_mul L a s = r
          ==> s = ring_mul L y r`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k0,k) (red:B->A) s = ring_0 (laurent_field k)`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the reduction on the localized ring is the set of its       *)
(* nonunits.                                                                 *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_KERNEL = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) N x.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(N = 0) /\
        x IN modular_localized (k0,k) v red N
        ==> (modular_red_loc_hom (k0,k) v red N x =
             ring_0 (laurent_field k) <=>
             x = ring_0 (laurent_field k0) \/
             ~(ring_inv (laurent_field k0) x IN
               modular_localized (k0,k) v red N))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "hom" (el 8 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (LABEL_TAC "mr"))) THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field k0)
       (modular_localized (k0,k) v (red:B->A) N)) =
    modular_localized (k0,k) v red N`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field k0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `modular_localized (k0,k) v (red:B->A) N subring_of laurent_field k0` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN modular_localized (k0,k) v (red:B->A) N
        ==> modular_red_loc_hom (k0,k) v red N y IN
            ring_carrier(laurent_field k)`
  (LABEL_TAC "rc") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hom" (fun th -> MATCH_MP_TAC(MATCH_MP
     (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `x:((1->num)->B)#((1->num)->B)->bool = ring_0 (laurent_field k0)`
  THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "hom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_inv (laurent_field k0) x IN ring_carrier(laurent_field (k0:B ring)) /\
    ring_mul (laurent_field k0) x (ring_inv (laurent_field k0) x) =
    ring_1 (laurent_field k0) /\
    ring_mul (laurent_field k0) (ring_inv (laurent_field k0) x) x =
    ring_1 (laurent_field k0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; FIELD_MUL_LINV]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o SPECL
     [`x:((1->num)->B)#((1->num)->B)->bool`;
      `ring_inv (laurent_field k0)
         (x:((1->num)->B)#((1->num)->B)->bool)`] o
     MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    USE_THEN "hom" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL];
    DISCH_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC)) THEN
    USE_THEN "fr" (MP_TAC o SPECL
     [`x:((1->num)->B)#((1->num)->B)->bool`;
      `r:((1->num)->B)#((1->num)->B)->bool`;
      `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `laurent_coeffmap (k0,k) (red:B->A) r = ring_0 (laurent_field k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "fr" (MP_TAC o SPECL
       [`ring_inv (laurent_field k0)
           (x:((1->num)->B)#((1->num)->B)->bool)`;
        `s:((1->num)->B)#((1->num)->B)->bool`;
        `r:((1->num)->B)#((1->num)->B)->bool`]) THEN
      ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`laurent_field (k0:B ring)`;
        `ring_inv (laurent_field k0)
           (x:((1->num)->B)#((1->num)->B)->bool)`;
        `x:((1->num)->B)#((1->num)->B)->bool`;
        `s:((1->num)->B)#((1->num)->B)->bool`;
        `r:((1->num)->B)#((1->num)->B)->bool`]
       (RING_RULE
        `!(L:X ring) y x s r.
            y IN ring_carrier L /\ x IN ring_carrier L /\
            s IN ring_carrier L /\ r IN ring_carrier L /\
            ring_mul L y x = ring_1 L /\ ring_mul L x s = r
            ==> ring_mul L y r = s`)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[FIELD_MUL_EQ_0]]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling: every function of the level that is not 0 is a constant times a  *)
(* unit of the localized ring (the content of an element of the modular      *)
(* ring is a constant of v).                                                 *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_SCALING = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) N (c:num->num->int) mm f.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(N = 0) /\
        (!a b. mm < a \/ mm < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c mm (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        extension_degree
         (subfield_generated (laurent_field k)
           (IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq k}),
          subfield_generated (laurent_field k)
           (IMAGE (laurent_const k) (ring_carrier k) UNION
            {modular_jq k, laurent_qexpand k N (modular_jq k)})) I =
        dedekind_psi N /\
        f IN ring_carrier(x0_function_field k0 N) /\
        ~(f = ring_0 (laurent_field k0))
        ==> ?a. a IN ring_carrier k0 /\
                ring_mul (laurent_field k0) (laurent_const k0 a) f IN
                modular_localized (k0,k) v red N /\
                ~(modular_red_loc_hom (k0,k) v red N
                    (ring_mul (laurent_field k0) (laurent_const k0 a) f) =
                  ring_0 (laurent_field k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (LABEL_TAC "mr"))) THEN
  (* the equation of the level over k0 *)
  MP_TAC(ISPECL [`k0:B ring`; `N:num`] MODULAR_JQ_QEXPAND_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `c:num->num->int`; `mm:num`; `N:num`; `1`]
    MODULAR_JQ_PHI_QEXPAND) THEN
  ASM_SIMP_TAC[ARITH_EQ; MULT_CLAUSES; LAURENT_QEXPAND_1] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hc") (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `!a:B. a IN v ==> a IN ring_carrier k0` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) subring_of k0` THEN
    REWRITE_TAC[subring_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:((1->num)->B)#((1->num)->B)->bool) IN ring_carrier(laurent_field k0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(x0_function_field k0 N)` THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `v:B->bool`; `N:num`;
    `f:((1->num)->B)#((1->num)->B)->bool`] MODULAR_RING_FRACTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(f:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(x0_function_field k0 N)` THEN
    REWRITE_TAC[x0_function_field];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `~(r:((1->num)->B)#((1->num)->B)->bool = ring_0 (laurent_field k0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = "r")) THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`;
    `c:num->num->int`; `mm:num`; `r:((1->num)->B)#((1->num)->B)->bool`]
   MODULAR_RING_CONTENT_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B`
   (X_CHOOSE_THEN `r1:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`;
    `c:num->num->int`; `mm:num`; `s:((1->num)->B)#((1->num)->B)->bool`]
   MODULAR_RING_CONTENT_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B`
   (X_CHOOSE_THEN `s1:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(a:B = ring_0 k0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(r:((1->num)->B)#((1->num)->B)->bool = ring_0 (laurent_field k0))` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hc" (SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k0 /\ (b:B) IN ring_carrier k0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k0 (a:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k0 (b:B) (ring_inv k0 a) IN ring_carrier k0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r1:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(laurent_field k0) /\
    (s1:((1->num)->B)#((1->num)->B)->bool) IN
    ring_carrier(laurent_field k0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul k0 (b:B) (ring_inv k0 a)` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "fr" (MP_TAC o SPECL
   [`ring_mul (laurent_field k0)
       (laurent_const k0 (ring_mul k0 (b:B) (ring_inv k0 a))) f`;
    `r1:((1->num)->B)#((1->num)->B)->bool`;
    `s1:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    USE_THEN "hc" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_INV]) THEN
    MP_TAC(ISPECL
     [`laurent_field (k0:B ring)`;
      `f:((1->num)->B)#((1->num)->B)->bool`;
      `s1:((1->num)->B)#((1->num)->B)->bool`;
      `r1:((1->num)->B)#((1->num)->B)->bool`;
      `laurent_const (k0:B ring) a`;
      `laurent_const k0 (ring_inv k0 (a:B))`;
      `laurent_const (k0:B ring) b`]
     (RING_RULE
      `!(L:X ring) f s1 r1 a a' b.
          f IN ring_carrier L /\ s1 IN ring_carrier L /\
          r1 IN ring_carrier L /\ a IN ring_carrier L /\
          a' IN ring_carrier L /\ b IN ring_carrier L /\
          ring_mul L a' a = ring_1 L /\
          ring_mul L f (ring_mul L b s1) = ring_mul L a r1
          ==> ring_mul L (ring_mul L (ring_mul L b a') f) s1 = r1`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV] THEN
    CONJ_TAC THENL
     [USE_THEN "hc" (fun th ->
        REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)] THEN
        MP_TAC(SPECL [`ring_inv k0 (a:B)`; `a:B`]
          (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC
   `~(laurent_coeffmap (k0,k) (red:B->A) r1 = ring_0 (laurent_field k))` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhand(concl th)) &&
    (try fst(dest_const(fst(strip_comb(lhand(concl th))))) = "ring_mul"
     with Failure _ -> false) &&
    free_in `ring_0 (laurent_field (k:A ring))` (lhand(concl th)))) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO]);;

(* ========================================================================= *)
(* 2. THE REGULAR PROLONGATION.                                              *)
(* ========================================================================= *)

let X0N_GAUSS_REGULAR_PROLONGATION = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) N (c:num->num->int) mm.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        ~(N = 0) /\
        (!a b. mm < a \/ mm < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c mm (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        extension_degree
         (subfield_generated (laurent_field k)
           (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          x0_function_field k N) I = dedekind_psi N
        ==> regular_prolongation (k0,x0_function_field k0 N)
              (laurent_const k0) v
              (x0_function_field k N,laurent_const k o red)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (LABEL_TAC "mr"))) THEN
  (* the degree over k(j) in the form with the union of the generators *)
  SUBGOAL_THEN
   `extension_degree
     (subfield_generated (laurent_field (k:A ring))
       (IMAGE (laurent_const k) (ring_carrier k) UNION {modular_jq k}),
      subfield_generated (laurent_field k)
       (IMAGE (laurent_const k) (ring_carrier k) UNION
        {modular_jq k, laurent_qexpand k N (modular_jq k)})) I =
    dedekind_psi N`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `extension_degree
       (subfield_generated (laurent_field k)
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
        x0_function_field (k:A ring) N) I = dedekind_psi N` THEN
    REWRITE_TAC[x0_function_field;
      SET_RULE `(x:Y) INSERT IMAGE (f:X->Y) s = IMAGE f s UNION {x}`];
    ALL_TAC] THEN
  (* inverses in the function field are those of the series field *)
  SUBGOAL_THEN
   `!z. z IN ring_carrier(x0_function_field (k0:B ring) N)
        ==> ring_inv (x0_function_field k0 N) z =
            ring_inv (laurent_field k0) z`
  (LABEL_TAC "inv") THENL
   [REWRITE_TAC[x0_function_field] THEN
    ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[regular_prolongation] THEN REPEAT CONJ_TAC THENL
   [(* a valuation subring *)
    REWRITE_TAC[valuation_subring] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field] THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      REWRITE_TAC[x0_function_field; SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN
      ASM_REWRITE_TAC[GSYM x0_function_field];
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`;
        `c:num->num->int`; `mm:num`;
        `x:((1->num)->B)#((1->num)->B)->bool`]
       MEM_OR_INV_MEM_MODULAR_LOCALIZED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `(x:((1->num)->B)#((1->num)->B)->bool) IN
          ring_carrier(x0_function_field k0 N)` THEN
        REWRITE_TAC[x0_function_field];
        ASM_SIMP_TAC[]]];
    (* the constants *)
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC X0N_GAUSS_CONSTANTS THEN ASM_REWRITE_TAC[];
    (* the residue map is a ring homomorphism *)
    REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_OF_SUBFIELDS_GENERATED THEN
    ASM_REWRITE_TAC[GSYM x0_function_field] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
    (* onto *)
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`;
        `y:((1->num)->A)#((1->num)->A)->bool`]
       EXISTS_MODULAR_RED_LOC_HOM_EQ) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    (* the kernel *)
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:((1->num)->B)#((1->num)->B)->bool) IN
      ring_carrier(x0_function_field k0 N)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC X0N_GAUSS_KERNEL THEN ASM_REWRITE_TAC[];
    (* the residue map on the constants of v *)
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    ASM_SIMP_TAC[];
    (* scaling *)
    REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
    REWRITE_TAC[GSYM x0_function_field] THEN
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC X0N_GAUSS_SCALING THEN
    MAP_EVERY EXISTS_TAC [`c:num->num->int`; `mm:num`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_gauss_saved_interface;;
type_invention_error := mg_x0model_gauss_saved_tie;;
