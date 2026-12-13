(* ========================================================================= *)
(* The residue field of the Gauss valuation of the function field of X_1(M)  *)
(* over a base at q whose residue map is onto kf: the residue map carries    *)
(* the Gauss ring onto the Igusa field over kf, with kernel the multiples of *)
(* q, and the modular function to the modular function. The proof rests on   *)
(* the theorem that the residues of the Gauss ring and the constants         *)
(* generate the Igusa field (G6_IG of FLT/mg_g6_gauss_ig.ml).                *)
(* ========================================================================= *)

let mg_g6_s3_resfield_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_g6_s3_base.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_s3_resbase.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_ig.ml";;

let mg_g6_s3_resfield_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The variant of "prove" of this file: it returns the theorem with the      *)
(* given text and would accept a theorem that carries hypotheses.            *)
(* ------------------------------------------------------------------------- *)

let G6S3_PROVE_HYP (t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ -> failwith "G6S3_PROVE_HYP: wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* The first six clauses: the residue map is a homomorphism onto the Igusa   *)
(* field with kernel the nonunits; constants; the modular function.          *)
(* ------------------------------------------------------------------------- *)

let G6S3_RESIDUE_FIELD_CLAUSES = G6S3_PROVE_HYP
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
         field_extension (kf,ig) (laurent_const kf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `valuation_subring (k:A ring) w /\
    valuation_residue_map (k,w) (kf:C ring,pr:A->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[gauss_q_base; gauss_base]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `q:num`; `M:num`] S3B_VERT_GAUSS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      let l = CONJUNCTS(GEN_REWRITE_RULE I [vertical_valuation] th) in
      ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 1 l))] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    G6S3_RESIDUE_JQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN w
        ==> laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)
              (laurent_const k a) = laurent_const kf (pr a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_CONST THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `fk = x1_function_field_bar (k:A ring) h M` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:A ring,w) fk` THEN
  ABBREV_TAC `res = laurent_gauss_residue (k:A ring,w) (kf:C ring,pr)` THEN
  MP_TAC(REWRITE_RULE[GSYM laurent_base_change; GSYM x1_function_field_bar]
   (ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
       IMAGE (laurent_coeffmap (rational_field,k) h)
             (ring_carrier (x1_function_field M))`]
     LAURENT_GAUSS_RESIDUE_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM laurent_base_change; GSYM x1_function_field_bar]
   (ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
       IMAGE (laurent_coeffmap (rational_field,k) h)
             (ring_carrier (x1_function_field M))`]
     LAURENT_GAUSS_RING_NONUNITS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[GSYM laurent_base_change; GSYM x1_function_field_bar]
   (ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `IMAGE (laurent_const (k:A ring)) (ring_carrier k) UNION
       IMAGE (laurent_coeffmap (rational_field,k) h)
             (ring_carrier (x1_function_field M))`]
     G6S3_RESIDUE_IMAGE_SUBFIELD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w0:(((1->num)->A)#((1->num)->A)->bool)->bool) subring_of fk`
  ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subring_generated fk
       (w0:(((1->num)->A)#((1->num)->A)->bool)->bool)) = w0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const (kf:C ring)) (ring_carrier kf) SUBSET
    IMAGE (res:(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->C)#((1->num)->C)->bool)) w0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_carrier (kf:C ring)`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `a:A` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `laurent_const (k:A ring) a` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const (kf:C ring)) (ring_carrier kf) UNION
    IMAGE (res:(((1->num)->A)#((1->num)->A)->bool)->
               (((1->num)->C)#((1->num)->C)->bool)) w0 =
    IMAGE res w0`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subfield_generated (laurent_field (kf:C ring))
       (IMAGE (res:(((1->num)->A)#((1->num)->A)->bool)->
                   (((1->num)->C)#((1->num)->C)->bool)) w0)) =
    IMAGE res w0`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`] G6_IG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ;
                  CONJUNCT2 SUBFIELD_GENERATED; IN_ELIM_THM; SUBSET_REFL] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:C ring`;
    `IMAGE (res:(((1->num)->A)#((1->num)->A)->bool)->
                (((1->num)->C)#((1->num)->C)->bool)) w0`]
   FIELD_EXTENSION_LAURENT_CONST_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[valuation_residue_map]);;

the_interface := mg_g6_s3_resfield_saved_interface;;
type_invention_error := mg_g6_s3_resfield_saved_tie;;
