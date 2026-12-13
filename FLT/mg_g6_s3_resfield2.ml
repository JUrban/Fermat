(* ========================================================================= *)
(* The residue field of the Gauss valuation of the function field of X_1(M)  *)
(* over a base at q whose residue map is onto kf, in full: the residue map   *)
(* carries the Gauss ring onto the field of the q-expansions for Gamma_1(M)  *)
(* over kf (the Igusa field), with kernel the multiples of q, and the        *)
(* modular function j to the modular function jb over kf; jb is              *)
(* transcendental over kf and the Igusa field is finite over kf(jb).         *)
(*                                                                           *)
(* S3E_RESIDUE_FIELD: the eight clauses. The first six are                   *)
(* G6S3_RESIDUE_FIELD_CLAUSES of FLT/mg_g6_s3_resfield.ml (they rest on      *)
(* the theorem that the residues of the Gauss ring and the constants         *)
(* generate the Igusa field); the last two are the theorems of               *)
(* FLT/mg_g6_s3_resfin.ml, which do not use it.                              *)
(* ========================================================================= *)

let mg_g6_s3_resfield2_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_s3_resfield.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_resfin.ml";;

let mg_g6_s3_resfield2_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The residue field of the Gauss ring is a function field in the residue    *)
(* of the modular function.                                                  *)
(* ------------------------------------------------------------------------- *)

let S3E_RESIDUE_FIELD = G6S3_PROVE_HYP
 (`!(k:A ring) (h:real->A) (w:A->bool) (kf:C ring) (pr:A->C) q M.
     gauss_q_base q (k,w) (kf,pr) /\ IMAGE pr w = ring_carrier kf /\
     ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     5 <= M DIV q
     ==> let fk = x1_function_field_bar k h M
         and ig = x1_function_field_c kf M and jb = modular_jq kf
         and res = laurent_gauss_residue (k,w) (kf,pr) in
         let w0 = laurent_gauss_ring (k,w) fk in
         ring_homomorphism (subring_generated fk w0,ig) res /\
         IMAGE res w0 = ring_carrier ig /\
         (!z. z IN w0
              ==> (res z = ring_0 ig <=> z IN valuation_nonunits fk w0)) /\
         (!a. a IN w ==> res (laurent_const k a) = laurent_const kf (pr a)) /\
         res (modular_jq k) = jb /\
         field_extension (kf,ig) (laurent_const kf) /\
         transcendental_over (kf,ig) (laurent_const kf) jb /\
         finite_extension
          (subfield_generated ig
            (jb INSERT IMAGE (laurent_const kf) (ring_carrier kf)),ig) I`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN
    MP_TAC(MATCH_MP G6S3_RESIDUE_FIELD_CLAUSES th)) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    REPEAT(CONJ_TAC THENL [FIRST(map ACCEPT_TAC l); ALL_TAC])) THEN
  SUBGOAL_THEN
   `valuation_subring (k:A ring) w /\
    valuation_residue_map (k,w) (kf:C ring,pr:A->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[gauss_q_base; gauss_base]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC G6S3_X1_FIELD_C_JQ_TRANSCENDENTAL THEN
    ASM_SMT_TAC[valuation_residue_map];
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `M:num`] G6S3_X1_FIELD_C_FINITE_OVER_JQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]);;

the_interface := mg_g6_s3_resfield2_saved_interface;;
type_invention_error := mg_g6_s3_resfield2_saved_tie;;
