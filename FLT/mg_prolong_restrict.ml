(* ========================================================================= *)
(* The restriction of a regular prolongation to a subfield.                  *)
(*                                                                           *)
(* Let (w,r) be a regular prolongation of a valuation subring v of k to a    *)
(* field l' over k with residue field fb, and let j embed a field l over     *)
(* k into l' (the constants of l' being j o h). The preimage                 *)
(*     {x | x IN ring_carrier l /\ j x IN w}                                 *)
(* with the residue map r o j satisfies every clause of a regular            *)
(* prolongation of v to l except that its residues need not fill fb          *)
(* (REGULAR_PROLONGATION_COMAP_CLAUSES); its residues form a subfield of     *)
(* fb that holds the residues of the constants of v                          *)
(* (REGULAR_PROLONGATION_COMAP_IMAGE_SUBFIELD). So it is a regular           *)
(* prolongation of v to l with the same residue field as soon as the         *)
(* residues fill fb (REGULAR_PROLONGATION_COMAP_ONTO), in particular as      *)
(* soon as they hold a set that generates fb as a field                      *)
(* (REGULAR_PROLONGATION_COMAP_GENERATED; for a subfield l of l' with the    *)
(* inclusion: REGULAR_PROLONGATION_SUBFIELD_GENERATED).                      *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_prolong_restrict_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curveprolong.ml";;
type_invention_error := true;;

let mg_prolong_restrict_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The clauses of the restriction                                            *)
(* ------------------------------------------------------------------------- *)

(* All clauses of regular_prolongation for the preimage of w along j with    *)
(* the residue map r o j, but the one on the image of the residue map.       *)
let REGULAR_PROLONGATION_COMAP_CLAUSES = prove
 (`!k l l' (h:A->B) (j:B->D) v (fb:C ring) s w r.
     field_extension (k,l) h /\ field_extension (l,l') j /\
     regular_prolongation (k,l') (j o h) v (fb,s) (w,r)
     ==> valuation_subring l {x | x IN ring_carrier l /\ j x IN w} /\
         (!x. x IN ring_carrier k
              ==> (h x IN {x | x IN ring_carrier l /\ j x IN w} <=>
                   x IN v)) /\
         ring_homomorphism
          (subring_generated l {x | x IN ring_carrier l /\ j x IN w},fb)
          (r o j) /\
         (!x. x IN {x | x IN ring_carrier l /\ j x IN w}
              ==> ((r o j) x = ring_0 fb <=>
                   x = ring_0 l \/
                   ~(ring_inv l x IN
                     {x | x IN ring_carrier l /\ j x IN w}))) /\
         (!a. a IN v ==> (r o j) (h a) = s a) /\
         (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
              ==> ?c. c IN ring_carrier k /\
                      ring_mul l (h c) f IN
                      {x | x IN ring_carrier l /\ j x IN w} /\
                      ~((r o j) (ring_mul l (h c) f) = ring_0 fb))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[field_extension; regular_prolongation] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
  INTRO_TAC "c1 c2 c3 c4 c5 c6 c7" THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(k,l) (h:A->B) /\ ring_homomorphism(l,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ring_carrier k ==> (h:A->B) x IN ring_carrier l) /\
    (!x. x IN ring_carrier l ==> (j:B->D) x IN ring_carrier l') /\
    (!x. x IN ring_carrier l ==> (j x = ring_0 l' <=> x = ring_0 l)) /\
    (!x. x IN ring_carrier l ==> j (ring_inv l x) = ring_inv l' (j x)) /\
    (!x y. x IN ring_carrier l /\ y IN ring_carrier l
           ==> j (ring_mul l x y) = ring_mul l' (j x) (j y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
      MATCH_MP_TAC FIELD_HOMOMORPHISM_INV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:D->bool) subring_of l'` ASSUME_TAC THENL
   [USE_THEN "c1" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  ABBREV_TAC `pre = {x | x IN ring_carrier l /\ (j:B->D) x IN w}` THEN
  SUBGOAL_THEN
   `!x:B. x IN pre <=> x IN ring_carrier l /\ (j:B->D) x IN w`
  (LABEL_TAC "pre") THENL
   [EXPAND_TAC "pre" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(pre:B->bool) subring_of l` ASSUME_TAC THENL
   [EXPAND_TAC "pre" THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `l':D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[valuation_subring] THEN X_GEN_TAC `x:B` THEN
    STRIP_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC `(j:B->D) x` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_SIMP_TAC[RING_INV];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated l' (w:D->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_BETWEEN_SUBRINGS THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:B` THEN ASM_REWRITE_TAC[o_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_INV];
    REWRITE_TAC[o_THM] THEN USE_THEN "c6" ACCEPT_TAC;
    REMOVE_THEN "c5" (K ALL_TAC) THEN
    X_GEN_TAC `f:B` THEN STRIP_TAC THEN
    REMOVE_THEN "c7" (MP_TAC o SPEC `(j:B->D) f`) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[o_THM; RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The restriction as a regular prolongation                                 *)
(* ------------------------------------------------------------------------- *)

(* The restriction is a regular prolongation with the same residue field     *)
(* when its residues fill the residue field.                                 *)
let REGULAR_PROLONGATION_COMAP_ONTO = prove
 (`!k l l' (h:A->B) (j:B->D) v (fb:C ring) s w r.
     field_extension (k,l) h /\ field_extension (l,l') j /\
     regular_prolongation (k,l') (j o h) v (fb,s) (w,r) /\
     IMAGE (r o j) {x | x IN ring_carrier l /\ j x IN w} = ring_carrier fb
     ==> regular_prolongation (k,l) h v (fb,s)
           ({x | x IN ring_carrier l /\ j x IN w},r o j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w:D->bool`; `r:D->C`]
   REGULAR_PROLONGATION_COMAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [regular_prolongation] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* The residues of the restriction form a subfield of the residue field,     *)
(* which holds the residue s a of every constant a of v.                     *)
let REGULAR_PROLONGATION_COMAP_IMAGE_SUBFIELD = prove
 (`!k l l' (h:A->B) (j:B->D) v (fb:C ring) s w r.
     field_extension (k,l) h /\ field_extension (l,l') j /\
     regular_prolongation (k,l') (j o h) v (fb,s) (w,r) /\ field fb
     ==> IMAGE (r o j) {x | x IN ring_carrier l /\ j x IN w}
         subfield_of fb /\
         (!a. a IN v /\ a IN ring_carrier k
              ==> s a IN
                  IMAGE (r o j) {x | x IN ring_carrier l /\ j x IN w})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w:D->bool`; `r:D->C`]
   REGULAR_PROLONGATION_COMAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "g1 g2 g3 g5 g6 g7" THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `{x | x IN ring_carrier l /\ (j:B->D) x IN w}`;
      `fb:C ring`; `(r:D->C) o (j:B->D)`]
     VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(h:A->B) a` THEN ASM_SIMP_TAC[]]);;

(* The restriction is a regular prolongation with the same residue field     *)
(* when its residues hold a set t that generates the residue field.          *)
let REGULAR_PROLONGATION_COMAP_GENERATED = prove
 (`!k l l' (h:A->B) (j:B->D) v (fb:C ring) s w r t.
     field_extension (k,l) h /\ field_extension (l,l') j /\
     regular_prolongation (k,l') (j o h) v (fb,s) (w,r) /\ field fb /\
     ring_carrier (subfield_generated fb t) = ring_carrier fb /\
     t SUBSET IMAGE (r o j) {x | x IN ring_carrier l /\ j x IN w}
     ==> regular_prolongation (k,l) h v (fb,s)
           ({x | x IN ring_carrier l /\ j x IN w},r o j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC REGULAR_PROLONGATION_COMAP_ONTO THEN
  EXISTS_TAC `l':D ring` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w:D->bool`; `r:D->C`]
   REGULAR_PROLONGATION_COMAP_IMAGE_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[subfield_of; subring_of];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[]]);;

(* The same for a subfield l of l' with the inclusion: the functions of l    *)
(* that lie in w, with the residue map r itself.                             *)
let REGULAR_PROLONGATION_SUBFIELD_GENERATED = prove
 (`!k l l' (h:A->B) v (fb:C ring) s w r t.
     field_extension (k,l) h /\ field_extension (l,l') I /\
     regular_prolongation (k,l') h v (fb,s) (w,r) /\ field fb /\
     ring_carrier (subfield_generated fb t) = ring_carrier fb /\
     t SUBSET IMAGE r {x | x IN ring_carrier l /\ x IN w}
     ==> regular_prolongation (k,l) h v (fb,s)
           ({x | x IN ring_carrier l /\ x IN w},r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':B ring`; `h:A->B`; `I:B->B`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `t:C->bool`]
   REGULAR_PROLONGATION_COMAP_GENERATED) THEN
  ASM_REWRITE_TAC[I_O_ID; I_THM]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_prolong_restrict_saved_interface;;
type_invention_error := mg_prolong_restrict_saved_tie;;
