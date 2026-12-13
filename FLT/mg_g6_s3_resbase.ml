(* ========================================================================= *)
(* The residue map of the Gauss ring of the function field of X_1(M) over a  *)
(* base: the facts that need no premise. The residue of the modular function *)
(* j is the modular function of the residue field (G6S3_RESIDUE_JQ).         *)
(* ========================================================================= *)

let mg_g6_s3_resbase_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_gauss.ml";;

let mg_g6_s3_resbase_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* j = x / t for the power series x with the integral coefficients of j; the *)
(* residue map carries x to the same series over the residue field.          *)
(* ------------------------------------------------------------------------- *)

let G6S3_RESIDUE_JQ = prove
 (`!(k:A ring) (w:A->bool) (kf:C ring) (pr:A->C).
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr)
        ==> laurent_gauss_residue (k,w) (kf,pr) (modular_jq k) =
            modular_jq kf`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] LAURENT_GAUSS_BASE_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] VALUATION_NONUNITS_CLAUSES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_carrier (subring_generated (k:A ring) w) = w`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_of_int (k:A ring) n IN w` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`subring_generated (k:A ring) w`; `n:int`] RING_OF_INT) THEN
    ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 (k:A ring) IN w /\ ring_1 k IN w`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  ABBREV_TAC `x = \m:1->num. ring_of_int (k:A ring) (modular_jnum m)` THEN
  SUBGOAL_THEN `!n. coeff n (x:(1->num)->A) IN w` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_REWRITE_TAC[COEFF]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `modular_jq (k:A ring)`;
    `x:(1->num)->A`; `poly_var (k:A ring) (one:1)`]
   LAURENT_GAUSS_RESIDUE_PRESENTATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[laurent_gauss_presentation; MODULAR_JQ] THEN
    REWRITE_TAC[COEFF_POLY_VAR] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[modular_jq; GSYM laurent_t] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(prove
       (`!f a b:B. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(b = ring_0 f)
                   ==> ring_mul f (ring_div f a b) b = a`,
        REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[LRF_EMBED]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[modular_jq; laurent_t] THEN
  SUBGOAL_THEN
   `(pr:A->C) o (x:(1->num)->A) = (\m. ring_of_int kf (modular_jnum m)) /\
    pr o poly_var k (one:1) = poly_var kf one`
  (fun th -> REWRITE_TAC[th]) THEN
  EXPAND_TAC "x" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; poly_var] THEN
  CONJ_TAC THEN X_GEN_TAC `m:1->num` THENL
   [MP_TAC(ISPECL
     [`subring_generated (k:A ring) w`; `kf:C ring`; `pr:A->C`]
     RING_HOMOMORPHISM_RING_OF_INT) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[valuation_residue_map];
      SIMP_TAC[RING_OF_INT_SUBRING_GENERATED]];
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* When the Gauss ring of a subfield of the Laurent field is a valuation     *)
(* ring, the image of its residue map is a subfield of the Laurent field     *)
(* over the residue field (the quotient by the maximal ideal).               *)
(* ------------------------------------------------------------------------- *)

let G6S3_RESIDUE_IMAGE_SUBFIELD = prove
 (`!(k:A ring) w (kf:C ring) pr s.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        valuation_subring (subfield_generated (laurent_field k) s)
          (laurent_gauss_ring (k,w)
            (subfield_generated (laurent_field k) s))
        ==> IMAGE (laurent_gauss_residue (k,w) (kf,pr))
                  (laurent_gauss_ring (k,w)
                    (subfield_generated (laurent_field k) s))
            subfield_of laurent_field kf`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `fn = subfield_generated (laurent_field (k:A ring)) s` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) fn` THEN
  ABBREV_TAC `res = laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   LAURENT_GAUSS_RESIDUE_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `s:(((1->num)->A)#((1->num)->A)->bool)->bool`]
   LAURENT_GAUSS_RING_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(w0:(((1->num)->A)#((1->num)->A)->bool)->bool) subring_of fn`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subring_generated fn
       (w0:(((1->num)->A)#((1->num)->A)->bool)->bool)) = w0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  REWRITE_TAC[subfield_of] THEN
  MP_TAC(ISPECL
   [`subring_generated fn (w0:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `laurent_field (kf:C ring)`;
    `res:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)`]
   SUBRING_RING_IMAGE) THEN
  MP_TAC(ISPECL
   [`subring_generated fn (w0:(((1->num)->A)#((1->num)->A)->bool)->bool)`;
    `laurent_field (kf:C ring)`;
    `res:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->C)#((1->num)->C)->bool)`]
   FIRST_RING_ISOMORPHISM_THEOREM) THEN
  ASM_REWRITE_TAC[ring_image; ring_kernel] THEN
  DISCH_THEN(fun iso -> DISCH_THEN(fun sub -> REWRITE_TAC[sub] THEN
    MP_TAC(MATCH_MP ISOMORPHIC_RING_FIELDNESS iso))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`fn:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `w0:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    VALUATION_NONUNITS_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]);;

the_interface := mg_g6_s3_resbase_saved_interface;;
type_invention_error := mg_g6_s3_resbase_saved_tie;;
