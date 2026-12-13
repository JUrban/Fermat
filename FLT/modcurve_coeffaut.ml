(* ========================================================================= *)
(* The arithmetic Galois action on the base changes of subfields of the      *)
(* rational Laurent field.                                                   *)
(* Let l be a field                                                          *)
(* with a ring homomorphism h from the rationals and sg a ring automorphism  *)
(* of l. For a subfield f0 of laurent_field rational_field the coefficient   *)
(* map laurent_coeffmap (l,l) sg is a ring automorphism of the base change   *)
(* laurent_base_change (rational_field,l) h f0: it fixes the images of f0    *)
(* (modcurve_galdescent.ml) and maps the constants laurent_const l onto      *)
(* themselves, so it maps the generated subfield onto itself. The case f0 =  *)
(* x0_function_field_full rational_field n gives the automorphisms of the    *)
(* base changes of the full modular function fields.                         *)
(* ========================================================================= *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/modcurve_galdescent.ml";;

(* ------------------------------------------------------------------------- *)
(* The coefficient map of a ring automorphism of l is a ring automorphism of *)
(* every base change of a subfield of the rational Laurent field.            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM = prove
 (`!(l:B ring) (h:real->B) f0 (sg:B->B).
        field l /\ ring_homomorphism(rational_field,l) h /\
        ring_carrier f0 subfield_of laurent_field rational_field /\
        ring_automorphism l sg
        ==> ring_automorphism (laurent_base_change (rational_field,l) h f0)
                              (laurent_coeffmap (l,l) sg)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l:B ring,l) sg /\
                IMAGE sg (ring_carrier l) = ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_EPIMORPHISM;
                  ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(laurent_field(l:B ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(laurent_field l,laurent_field l)
                 (laurent_coeffmap (l:B ring,l) sg)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(laurent_field l,laurent_field l)
                 (laurent_coeffmap (l:B ring,l) sg)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  REWRITE_TAC[laurent_base_change] THEN
  ABBREV_TAC
   `S = IMAGE (laurent_const l) (ring_carrier l) UNION
        IMAGE (laurent_coeffmap (rational_field,l) (h:real->B))
              (ring_carrier f0)` THEN
  SUBGOAL_THEN `S SUBSET ring_carrier(laurent_field(l:B ring))` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field rational_field` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
    ASM_SMT_TAC[subfield_of; subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (laurent_coeffmap (l:B ring,l) sg) S = S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:B. x IN a ==> (f:A->A)(c x) = c((sg:B->B) x)) /\ IMAGE sg a = a /\
      (!y:D. y IN b ==> f(e y) = e y)
      ==> IMAGE f (IMAGE (c:B->A) a UNION IMAGE (e:D->A) b) =
          IMAGE c a UNION IMAGE e b`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
      MATCH_MP_TAC LAURENT_ARITHMETIC_GALOIS_COEFFEMB THEN
      EXISTS_TAC `f0:(((1->num)->real)#((1->num)->real)->bool)ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field(l:B ring)`; `laurent_field(l:B ring)`;
                 `laurent_coeffmap (l:B ring,l) sg`;
                 `S:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  UNDISCH_THEN `IMAGE (laurent_coeffmap (l:B ring,l) sg) S = S`
   (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`laurent_field(l:B ring)`;
                 `S:(((1->num)->B)#((1->num)->B)->bool)->bool`]
    RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
  DISCH_THEN(LABEL_TAC "fsub") THEN
  SUBGOAL_THEN
   `ring_homomorphism(subfield_generated (laurent_field l) S,
                      subfield_generated (laurent_field l) S)
                     (laurent_coeffmap (l:B ring,l) sg)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(laurent_field l,laurent_field l)
                 (laurent_coeffmap (l:B ring,l) sg)` THEN
    REWRITE_TAC[ring_homomorphism; CONJUNCT2 SUBFIELD_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN
    USE_THEN "fsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_automorphism; GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_epimorphism] THEN
  UNDISCH_TAC `ring_monomorphism(laurent_field l,laurent_field l)
                 (laurent_coeffmap (l:B ring,l) sg)` THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN USE_THEN "fsub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The case of the full modular function field of level n.                   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_BASE_CHANGE_X0_COEFFMAP_AUTOMORPHISM = prove
 (`!(l:B ring) (h:real->B) (n:num) (sg:B->B).
        field l /\ ring_homomorphism(rational_field,l) h /\
        ring_automorphism l sg
        ==> ring_automorphism
             (laurent_base_change (rational_field,l) h
               (x0_function_field_full rational_field n))
             (laurent_coeffmap (l,l) sg)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_BASE_CHANGE_COEFFMAP_AUTOMORPHISM THEN
  ASM_REWRITE_TAC[x0_function_field_full] THEN
  MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
  SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]);;
