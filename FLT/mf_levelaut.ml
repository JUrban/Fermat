(* ========================================================================= *)
(* Level automorphisms at full level: conjugated slashes.                    *)
(*                                                                           *)
(* full_level_conj_slash k m A f: the slash of weight k by [a, b / m; m c,   *)
(* d] for A = [a, b; c, d] in SL2(Z). full_level_is_level_aut_at l n zt m    *)
(* N0 H A K aut: aut sends the images in l((q)) of the ratios f / g of       *)
(* forms for                                                                 *)
(* gammaH N0 H with integral q-expansions to the ratios of their             *)
(* conjugated slashes by A.                                                  *)
(*                                                                           *)
(* FULL_LEVEL_IS_LEVEL_AUT_AT_NEG_IFF:                                       *)
(* A and -A give the same property when 1 IN H.                              *)
(* FULL_LEVEL_VAL_NEG_NATCAST_POS_AND_MIN_NE_OF_COPRIME:                     *)
(* the residues of -q and -q - g l modulo q l.                               *)
(* The file needs FLT/modcurve_x1.ml then FLT/mf_gammah.ml.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 9 theorems of this file is kept.     *)

needs "FLT/modcurve_x1.ml";;
needs "FLT/mf_gammah.ml";;

(* ------------------------------------------------------------------------- *)
(* Negated forms and their integral q-expansions.                            *)
(* ------------------------------------------------------------------------- *)

let INT_SERIES_C_IN_CARRIER =
  let fin1 = prove
   (`!m:1->num. FINITE(monomial_vars m)`,
    GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{one}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_SING; FORALL_ONE_THM]) in
  prove
 (`!(k:A ring) (p:(1->num)->int).
        (\m. ring_of_int k (p m)) IN ring_carrier(powser_ring k (:1)) /\
        (field k ==> int_series_c k p IN ring_carrier(laurent_field k))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                RING_OF_INT; INFINITE; fin1];
    REPEAT STRIP_TAC THEN REWRITE_TAC[INT_SERIES_C] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP LRE_EMBED_HOM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;
