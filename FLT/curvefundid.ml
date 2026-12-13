(* ========================================================================= *)
(* The integral closure of a place in a finite separable extension, the      *)
(* fundamental identity, and Galois transitivity on the places over a place. *)
(*                                                                           *)
(* For l' finite and separable over l, the integral closure of a DVR in l'   *)
(* is a finite module (INTEGRAL_CLOSURE_FINITELY_GENERATED_SEPARABLE,        *)
(* VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE: as                             *)
(* INTEGRAL_CLOSURE_FINITELY_GENERATED of FLT/dvrextension.ml, whose         *)
(* hypothesis that [l':l] is invertible is replaced by separability through  *)
(* a nonzero discriminant, BASIS_DISCRIMINANT_NONZERO_SEPARABLE). Then for a *)
(* place v of l the sum of e f over the places of l' over v is [l':l]        *)
(* (CURVE_FUNDAMENTAL_IDENTITY, with                                         *)
(* VALUATION_SUBRING_FUNDAMENTAL_IDENTITY), the sum of e deg w is [l':l] deg *)
(* v (CURVE_FUNDAMENTAL_IDENTITY_DEGREE), the places over v correspond to    *)
(* the maximal ideals of the integral closure, a Dedekind domain             *)
(* (CURVE_PLACE_CENTRE, _CENTRE_EXISTS, _CENTRE_INJ), and e, f and ord are   *)
(* those of the centre (CURVE_RAMIFICATION_INDEX_CENTRE,                     *)
(* CURVE_INERTIA_DEGREE_CENTRE, CURVE_ORD_CENTRE). For a Galois extension    *)
(* the Galois group is transitive on the places over v                       *)
(* (CURVE_PLACE_GALOIS_TRANSITIVE), so they share e and f.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 25 theorems of this file are kept.  *)

needs "FLT/curverestrict.ml";;
needs "ANT/decomposition.ml";;
needs "FLT/dvrextension.ml";;

(* ------------------------------------------------------------------------- *)
(* The integral closure of a place is finite                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The trace form and the discriminant of a finite separable extension       *)
(* ------------------------------------------------------------------------- *)

(* For x nonzero, Tr(x y) = 1 for y = z / x with Tr(z) = 1.                  *)
let TRACE_FORM_NONDEGENERATE_SEPARABLE = prove
 (`!(h:A->B) k l x.
        finite_extension (k,l) h /\ separable_extension (k,l) h /\
        x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> ?y. y IN ring_carrier l /\
                ~(algebra_trace (k,l) h (ring_mul l x y) = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    ALGEBRA_TRACE_SURJECTIVE) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 k:A`) THEN REWRITE_TAC[RING_1] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul l (ring_inv l x) (z:B)` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_ASSOC; FIELD_MUL_RINV;
               RING_MUL_LID] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let BASIS_DISCRIMINANT_NONZERO_SEPARABLE = prove
 (`!(h:A->B) k l n g.
        finite_extension (k,l) h /\ separable_extension (k,l) h /\
        free_basis (k,l) h n g
        ==> ~(basis_discriminant (k,l) h n g = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `g:num->B`]
    BASIS_DISCRIMINANT_EQ_0) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    TRACE_FORM_NONDEGENERATE_SEPARABLE) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant sandwich over an integrally closed r for a separable     *)
(* extension: dvrextension.ml's INTEGRAL_CLOSURE_DISCRIMINANT_SANDWICH and   *)
(* INTEGRAL_CLOSURE_SUBSET_RING_SPAN, with                                   *)
(* BASIS_DISCRIMINANT_NONZERO_SEPARABLE in place of [l:k] invertible; then   *)
(* finiteness over a Noetherian r.                                           *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_DISCRIMINANT_SANDWICH_SEPARABLE = prove
 (`!r (l:B ring) h n g.
        integrally_closed r /\ finite_extension(fraction_ring r,l) h /\
        separable_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g
        ==> ?u d. free_basis (fraction_ring r,l) h n u /\
                  (!i. i < n
                       ==> integral_element (r,l)
                            (h o ring_fractionate r {a:A | ring_regular r a})
                            (u i)) /\
                  ring_regular r d /\
                  !x. integral_element (r,l)
                        (h o ring_fractionate r {a | ring_regular r a}) x
                      ==> ?c. (!i. i < n ==> c i IN ring_carrier r) /\
                              ring_mul l
                               (h(ring_fractionate r {a | ring_regular r a}
                                    d)) x =
                              ring_sum l {i | i < n}
                               (\i. ring_mul l
                                     (h(ring_fractionate r
                                         {a | ring_regular r a} (c i)))
                                     (u i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] FREE_BASIS_FRACTION_RING_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:num->B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`]
    FREE_BASIS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(fraction_ring r)
        ==> (h:(A#A->bool)->B) y IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = IMAGE (ring_fractionate r {a:A | ring_regular r a})
              (ring_carrier r)` THEN
  SUBGOAL_THEN `(R:(A#A->bool)->bool) subring_of fraction_ring r`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. integral_element (r,l)
          ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})
          y
        ==> !j. j < n:num
                ==> algebra_trace (fraction_ring r,l) h
                      (ring_mul l (u j) y) IN R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "R" THEN
    MATCH_MP_TAC ALGEBRA_TRACE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `u:num->B`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_discriminant (fraction_ring r,l) (h:(A#A->bool)->B) n u IN R`
  MP_TAC THENL
   [REWRITE_TAC[basis_discriminant] THEN MATCH_MP_TAC RING_DET_SUBRING THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`]
    BASIS_DISCRIMINANT_NONZERO_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `e:A` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR] THEN
    ASM_SMT_TAC[RING_FRACTIONATE_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate r {a:A | ring_regular r a} e IN
    ring_carrier(fraction_ring r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`;
                 `R:(A#A->bool)->bool`; `x:B`]
    BASIS_DISCRIMINANT_TIMES_COORD) THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `c:num->A` THEN
  CONJ_TAC THENL [USE_THEN "c" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i < n
         ==> basis_coordinates (fraction_ring r,l) (h:(A#A->bool)->B) n u x i
             IN ring_carrier(fraction_ring r)) /\
    x = ring_sum l {i | i < n}
          (\i. ring_mul l
                (h(basis_coordinates (fraction_ring r,l) h n u x i)) (u i))`
  MP_TAC THENL
   [ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; BASIS_COORDINATES_EXPAND];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "c" (SUBST1_TAC o SYM o CONJUNCT1 o
    C MP (ASSUME `i:num < n`) o SPEC `i:num`) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`)] THEN
  MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]);;

let INTEGRAL_CLOSURE_SUBSET_RING_SPAN_SEPARABLE = prove
 (`!r (l:B ring) h n g.
        integrally_closed r /\ finite_extension(fraction_ring r,l) h /\
        separable_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g
        ==> ?v. free_basis (fraction_ring r,l) h n v /\
                {x | integral_element (r,l)
                 (h o ring_fractionate r {a:A | ring_regular r a}) x} SUBSET
                ring_span (r,l)
                  (h o ring_fractionate r {a | ring_regular r a})
                  (IMAGE v {i | i < n})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] INTEGRAL_CLOSURE_DISCRIMINANT_SANDWICH_SEPARABLE)
                     THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num->B`; `e:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c")))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier r /\ ~(e = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_fractionate r {a:A | ring_regular r a} e =
      ring_0(fraction_ring r))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `fmap = ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier(fraction_ring r)
         ==> (h:(A#A->bool)->B) y IN ring_carrier l) /\
    (!a. a IN ring_carrier r
         ==> (fmap:A->A#A->bool) a IN ring_carrier(fraction_ring r))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`;
      UNDISCH_TAC
       `ring_homomorphism(r,fraction_ring r) (fmap:A->A#A->bool)`] THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (h:(A#A->bool)->B)((fmap:A->A#A->bool) a) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (fraction_ring r) ((fmap:A->A#A->bool) e) IN
    ring_carrier(fraction_ring r) /\
    ~(ring_inv (fraction_ring r) (fmap e) = ring_0(fraction_ring r)) /\
    ring_mul l ((h:(A#A->bool)->B) (ring_inv (fraction_ring r) (fmap e)))
               (h(fmap e)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`));
     RING_INV; FIELD_MUL_LINV] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_inv (fraction_ring r) ((fmap:A->A#A->bool) e)` THEN
  EXISTS_TAC `\i. ring_mul l ((h:(A#A->bool)->B) q) ((u:num->B) i)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                   `h:(A#A->bool)->B`; `n:num`; `u:num->B`;
                   `\i:num. (q:A#A->bool)`] FREE_BASIS_SCALE) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`]
    FREE_BASIS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_INTEGRAL_CLOSURE] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x = ring_mul l ((h:(A#A->bool)->B) q) (ring_mul l (h(fmap(e:A))) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]; ALL_TAC] THEN
  USE_THEN "c" (X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC o
    C MP (ASSUME `integral_element (r,l)
                   ((h:(A#A->bool)->B) o (fmap:A->A#A->bool)) x`) o
    SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SPAN_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul l ((h:(A#A->bool)->B) q)
      (ring_mul l (h(fmap((c:num->A) i))) ((u:num->B) i)) =
    ring_mul l (((h:(A#A->bool)->B) o fmap) (c i))
      ((\i. ring_mul l (h q) (u i)) i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (l:B ring) q (ring_mul l c u) =
      ring_mul l c (ring_mul l q u)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN
  ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_SPAN_INC THEN
  ASM_SIMP_TAC[RING_MUL] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;

let INTEGRAL_CLOSURE_FINITELY_GENERATED_SEPARABLE = prove
 (`!r (l:B ring) h.
        noetherian_ring r /\ integrally_closed r /\
        finite_extension (fraction_ring r,l) h /\
        separable_extension (fraction_ring r,l) h
        ==> finitely_generated_module r
             (algebra_module
               (r,subring_generated l
                   {x | integral_element (r,l)
                         (h o ring_fractionate r {a:A | ring_regular r a}) x})
               (h o ring_fractionate r {a | ring_regular r a}))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
                 `extension_degree (fraction_ring r,l) (h:(A#A->bool)->B)`;
                 `g:num->B`] INTEGRAL_CLOSURE_SUBSET_RING_SPAN_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n = extension_degree (fraction_ring r,l) (h:(A#A->bool)->B)` THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,l)
     ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 FINITE_IMP_FIELD_EXTENSION] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    (!a. a IN ring_carrier r ==> (f:A->B) a IN ic)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) (ring_carrier r) SUBSET
    ring_carrier(subring_generated l ic)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`; `ic:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
   (ASSUME `(ic:B->bool) subring_of l`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`;
                 `IMAGE (v:num->B) {i | i < n}`]
    NOETHERIAN_MODULE_SUBMODULE_FG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    ASM_SMT_TAC[FREE_BASIS_IN_CARRIER];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN MATCH_MP_TAC ring_span_INDUCT THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_ADD; IN_SUBRING_MUL];
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN
    ASM_SMT_TAC[subring_of]]);;

(* ------------------------------------------------------------------------- *)
(* The valuation-subring form: a DVR v of k is Noetherian and integrally     *)
(* closed with field of fractions k; transfer along the isomorphism          *)
(* fraction_ring v -> k fixing v (FRACTION_FIELD_MAP_ISOMORPHISM).           *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE = prove
 (`!(h:A->B) k l v.
        finite_extension (k,l) h /\ separable_extension (k,l) h /\
        valuation_subring k v /\ DVR(subring_generated k v)
        ==> finite_algebra
             (subring_generated k v,
              subring_generated l
               {x | integral_element (subring_generated k v,l) h x}) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_SUBRING_FIELD_OF_FRACTIONS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated k v,l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `r = subring_generated k (v:A->bool)` THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  ABBREV_TAC
   `fm = fraction_field_map (r,fraction_ring r)
          (ring_fractionate r {a:A | ring_regular r a})
          (k:A ring) (I:A->A)` THEN
  SUBGOAL_THEN
   `ring_isomorphism(fraction_ring r,k) (fm:(A#A->bool)->A) /\
    !a. a IN ring_carrier r
        ==> fm(ring_fractionate r {a:A | ring_regular r a} a) = a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "fm" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRACTION_FIELD_MAP_ISOMORPHISM THEN
      ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING];
      MP_TAC(ISPECL
       [`r:A ring`; `fraction_ring(r:A ring)`;
        `ring_fractionate (r:A ring) {a | ring_regular r a}`;
        `k:A ring`; `I:A->A`] FRACTION_FIELD_MAP) THEN
      ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; I_THM] THEN
      ANTS_TAC THENL [ASM_SMT_TAC[field_of_fractions]; SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (fraction_ring r,k) (fm:(A#A->bool)->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FRACTION_FIELD;
                 RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (fraction_ring r,l) ((h:A->B) o (fm:(A#A->bool)->A))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FRACTION_FIELD] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `(h:A->B) o (fm:(A#A->bool)->A)`]
    INTEGRAL_CLOSURE_FINITELY_GENERATED_SEPARABLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DVR; PID_IMP_NOETHERIAN_RING];
      ASM_MESON_TAC[DVR; PID_IMP_INTEGRALLY_CLOSED];
      MP_TAC(ISPECL [`(h:A->B) o (fm:(A#A->bool)->A)`; `h:A->B`;
                     `fraction_ring r:(A#A->bool)ring`; `k:A ring`;
                     `l:B ring`] FINITE_EXTENSION_EQ_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[IMAGE_o] THEN AP_TERM_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
      SIMP_TAC[ring_epimorphism];
      MP_TAC(ISPECL [`fm:(A#A->bool)->A`; `h:A->B`;
                     `fraction_ring r:(A#A->bool)ring`; `k:A ring`;
                     `l:B ring`] SEPARABLE_EXTENSION_TRANS_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SEPARABLE_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = ((h:A->B) o (fm:(A#A->bool)->A)) o
        ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (f:A->B) a = h a`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,l) (f:A->B)` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_FRACTIONATE;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (r,l) (f:A->B) x} =
    {x | integral_element (r,l) (h:A->B) x}`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `r:A ring`; `l:B ring`;
                     `f:A->B`; `h:A->B`; `I:A->A`; `I:B->B`; `x:B`]
        INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN);
      MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `r:A ring`; `l:B ring`;
                     `h:A->B`; `f:A->B`; `I:A->A`; `I:B->B`; `x:B`]
        INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN)] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (h:A->B) x}` THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\ IMAGE (h:A->B) (ring_carrier r) SUBSET ic`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_CLOSURE_SUPSET_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->B) (ring_carrier r) = IMAGE h (ring_carrier r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[finite_algebra] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`; `ic:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:A->B`; `ic:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_SPAN_EQ_IMAGE th]));;

(* ------------------------------------------------------------------------- *)
(* The fundamental identity and the centres                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The places of l' over v are the valuation subrings of l' over v.          *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_OF_LIES_OVER = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\ valuation_subring l' w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> curve_place (k,l') (j o h) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier l ==> (j:B->C) y IN ring_carrier l'`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
              RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[curve_place; o_THM] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET];
    DISCH_TAC THEN UNDISCH_TAC `~(v:B->bool = ring_carrier l)` THEN
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN ASM_REWRITE_TAC[SUBSET] THEN
    ASM_MESON_TAC[];
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`;
                   `w:C->bool`] VALUATION_SUBRING_FINITE_EXTENSION_DVR) THEN
    ASM_REWRITE_TAC[]]);;

let CURVE_PLACE_FIBRE_VALUATION = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v
        ==> {w | valuation_subring l' w /\
                 !y. y IN ring_carrier l ==> (j y IN w <=> y IN v)} =
            {w | curve_place (k,l') (j o h) w /\
                 !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:C->bool` THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_OF_LIES_OVER) THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[CURVE_PLACE_IMP]]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental identity.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_FUNDAMENTAL_IDENTITY = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v
        ==> nsum {w | curve_place (k,l') (j o h) w /\
                      !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
                 (\w. ramification_index
                       (subring_generated l v,subring_generated l' w) j
                       {y | y IN w /\
                            (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                      residue_degree
                       (subring_generated l v,subring_generated l' w) j
                       {y | y IN w /\
                            (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
            extension_degree (l,l') j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    VALUATION_SUBRING_FUNDAMENTAL_IDENTITY) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_PLACE_FIBRE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT2 o CONJUNCT2));;

let CURVE_FUNDAMENTAL_INEQUALITY = prove
 (`!k l l' (h:A->B) (j:B->C) v s.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        FINITE s /\
        (!w. w IN s
             ==> curve_place (k,l') (j o h) w /\
                 !x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
        ==> nsum s (\w. ramification_index
                         (subring_generated l v,subring_generated l' w) j
                         {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                        residue_degree
                         (subring_generated l v,subring_generated l' w) j
                         {y | y IN w /\
                              (y = ring_0 l' \/ ~(ring_inv l' y IN w))})
            <= extension_degree (l,l') j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`] CURVE_PLACE_RESTRICT_FIBER_FINITE) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]]);;

(* The fundamental identity (sum of e deg w)                                 *)
let CURVE_FUNDAMENTAL_IDENTITY_DEGREE = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v
        ==> nsum {w | curve_place (k,l') (j o h) w /\
                      !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}
                 (\w. ramification_index
                       (subring_generated l v,subring_generated l' w) j
                       {y | y IN w /\
                            (y = ring_0 l' \/ ~(ring_inv l' y IN w))} *
                      curve_place_degree (k,l') (j o h) w) =
            extension_degree (l,l') j * curve_place_degree (k,l) h v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM NSUM_RMUL] THEN MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `w:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MULT_AC]);;

(* ------------------------------------------------------------------------- *)
(* The integral closure and the centres of the places over v.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_INTEGRAL_CLOSURE_SUBRING = prove
 (`!(j:B->C) l l' v.
        field_extension (l,l') j /\ v subring_of l
        ==> {x | integral_element (subring_generated l v,l') j x}
            subring_of l' /\
            !y. y IN v
                ==> j y IN
                    {x | integral_element (subring_generated l v,l') j x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (subring_generated l v,l') (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]]);;

(* The integral closure of a place in a finite separable extension is a      *)
(* Dedekind domain with field of fractions l'                                *)
let CURVE_INTEGRAL_CLOSURE_DEDEKIND = prove
 (`!k l l' (h:A->B) (j:B->C) v.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v
        ==> dedekind_domain
             (subring_generated l'
               {x | integral_element (subring_generated l v,l') j x}) /\
            field_of_fractions
             (subring_generated l'
               {x | integral_element (subring_generated l v,l') j x},l') I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l:B ring,l':C ring) j`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DEDEKIND_INTEGRAL_CLOSURE_FINITE THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND;
                 RING_MONOMORPHISM_FROM_SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
      VALUATION_SUBRING_INTEGRAL_CLOSURE_FINITE) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_CLOSURE_FRACTIONS THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]]);;

(* The centre of w in the integral closure is a maximal ideal                *)
let CURVE_PLACE_CENTRE = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ field_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> {x | integral_element (subring_generated l v,l') j x} SUBSET w /\
            maximal_ideal
             (subring_generated l'
               {x | integral_element (subring_generated l v,l') j x})
             ({x | integral_element (subring_generated l v,l') j x} INTER
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`;
                 `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`]
    VALUATION_SUBRING_EXTENSIONS_MAXIMAL_IDEALS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`w:C->bool`;
    `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`] o
   CONJUNCT1) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]);;

(* Every maximal ideal of the integral closure is the centre of one place    *)
(* over v                                                                    *)
let CURVE_PLACE_CENTRE_EXISTS = prove
 (`!k l l' (h:A->B) (j:B->C) v Q.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        curve_place (k,l) h v /\
        maximal_ideal
         (subring_generated l'
           {x | integral_element (subring_generated l v,l') j x}) Q
        ==> ?w. curve_place (k,l') (j o h) w /\
                (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
                {x | integral_element (subring_generated l v,l') j x} INTER
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`;
                 `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`]
    VALUATION_SUBRING_EXTENSIONS_MAXIMAL_IDEALS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL; FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:C->bool` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C->bool` (X_CHOOSE_THEN `n:C->bool`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `w:C->bool` THEN
  SUBGOAL_THEN
   `n = {y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_OF_LIES_OVER) THEN
  ASM_REWRITE_TAC[]);;

let CURVE_PLACE_CENTRE_INJ = prove
 (`!k l l' (h:A->B) (j:B->C) v w w'.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\ curve_place (k,l) h v /\
        curve_place (k,l') (j o h) w /\ curve_place (k,l') (j o h) w' /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        (!y. y IN ring_carrier l ==> (j y IN w' <=> y IN v)) /\
        {x | integral_element (subring_generated l v,l') j x} INTER
        {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
        {x | integral_element (subring_generated l v,l') j x} INTER
        {y | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))}
        ==> w = w'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                 `w':C->bool`] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`;
     `w':C->bool`;
     `{y:C | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))}`;
     `w:C->bool`;
     `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_CENTRE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL;
               FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
  X_GEN_TAC `b:C` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `{x | integral_element (subring_generated l v,l') (j:B->C) x} INTER
    {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
    {x | integral_element (subring_generated l v,l') j x} INTER
    {y | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))}` THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `b:C`) THEN REWRITE_TAC[IN_INTER] THEN
  SUBGOAL_THEN
   `(b:C) IN {x | integral_element (subring_generated l v,l') (j:B->C) x}`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* e, f and ord at the centre.                                               *)
(* ------------------------------------------------------------------------- *)

(* w is the ring of the valuation of the integral closure at the centre      *)
let CURVE_PLACE_CENTRE_LOCAL = prove
 (`!k l l' (h:A->B) (j:B->C) v w.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> prime_ideal
             (subring_generated l'
               {x | integral_element (subring_generated l v,l') j x})
             ({x | integral_element (subring_generated l v,l') j x} INTER
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) /\
            ~({x | integral_element (subring_generated l v,l') j x} INTER
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
              {ring_0 (subring_generated l'
                 {x | integral_element (subring_generated l v,l') j x})}) /\
            w = {z | z IN ring_carrier l' /\
                     (z = ring_0 l' \/
                      &0 <= dedekind_valuation
                             (subring_generated l'
                               {x | integral_element
                                     (subring_generated l v,l') j x},l') I
                             ({x | integral_element
                                    (subring_generated l v,l') j x} INTER
                              {y | y IN w /\
                                   (y = ring_0 l' \/
                                    ~(ring_inv l' y IN w))}) z)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_INTEGRAL_CLOSURE_DEDEKIND) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`; `w:C->bool`]
    CURVE_PLACE_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ic = {x | integral_element (subring_generated l v,l') (j:B->C) x}` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subring_generated l' (ic:C->bool)`; `l':C ring`; `I:C->C`;
     `w:C->bool`;
     `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
    DEDEKIND_VALUATION_SUBRING_LOCALIZATION) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL;
               CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I; I_THM] THEN
  REWRITE_TAC[GSYM INTER]);;

(* lying over: the maximal ideal of v is the preimage of that of w *)
let VALUATION_SUBRING_MAXIMAL_IDEAL_LIES_OVER = prove
 (`!(j:B->C) l l' v w.
        field_extension (l,l') j /\ valuation_subring l v /\
        valuation_subring l' w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> {x | x IN ring_carrier l /\
                 j x IN {y | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))}} =
            {x | x IN v /\ (x = ring_0 l \/ ~(ring_inv l x IN v))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `w:C->bool`;
     `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`]
    VALUATION_SUBRING_PREIMAGE) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
  SUBGOAL_THEN `{x | x IN ring_carrier l /\ (j:B->C) x IN w} = v`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]]);;

let CURVE_ORD_CENTRE = prove
 (`!k l l' (h:A->B) (j:B->C) v w x.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        separable_extension (l,l') j /\
        curve_place (k,l) h v /\ curve_place (k,l') (j o h) w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        x IN ring_carrier l' /\ ~(x = ring_0 l')
        ==> curve_ord l' w x =
            dedekind_valuation
             (subring_generated l'
               {z | integral_element (subring_generated l v,l') j z},l') I
             ({z | integral_element (subring_generated l v,l') j z} INTER
              {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE_LOCAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`] CURVE_INTEGRAL_CLOSURE_DEDEKIND) THEN
  MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`; `v:B->bool`]
    CURVE_INTEGRAL_CLOSURE_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ic = {z | integral_element (subring_generated l v,l') (j:B->C) z}` THEN
  ABBREV_TAC
   `Q = (ic:C->bool) INTER
        {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `w:C->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `subring_generated l' (ic:C->bool)`;
                 `l':C ring`; `(j:B->C) o (h:A->B)`; `I:C->C`; `Q:C->bool`;
                 `x:C`] CURVE_ORD_DEDEKIND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Galois transitivity                                                       *)
(* ------------------------------------------------------------------------- *)

(* The Galois group of l' over l preserves the integral closure ic of the    *)
(* restriction v in l' (INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN), so it acts  *)
(* transitively on the maximal ideals of ic over M v                         *)
(* (GALOIS_GROUP_TRANSITIVE_PRIME_IDEALS); an f moving the centre of w to    *)
(* that of w' moves w to a place over v with the centre of w', which is w'   *)
(* (CURVE_PLACE_CENTRE_INJ).                                                 *)

let CURVE_PLACE_GALOIS_TRANSITIVE = prove
 (`!k l l' (h:A->B) (j:B->C) w w'.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        galois_extension (l,l') j /\
        curve_place (k,l') (j o h) w /\ curve_place (k,l') (j o h) w' /\
        {x | x IN ring_carrier l /\ j x IN w'} =
        {x | x IN ring_carrier l /\ j x IN w}
        ==> ?s. s IN group_carrier(galois_group(l,l') j) /\ IMAGE s w = w'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l:B ring,l':C ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l:B ring,l':C ring) j` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier k ==> (h:A->B) c IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l ==> ((j:B->C) x IN w' <=> j x IN w)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `{x | x IN ring_carrier l /\ (j:B->C) x IN w'} =
      {x | x IN ring_carrier l /\ j x IN w}` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`] CURVE_PLACE_RESTRICT) THEN
  ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN DISCH_TAC THEN
  ABBREV_TAC `v = {x | x IN ring_carrier l /\ (j:B->C) x IN w}` THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier l ==> ((j:B->C) y IN w' <=> y IN v)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ic = {x | integral_element (subring_generated l (v:B->bool),l')
                (j:B->C) x}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_PLACE_CENTRE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w':C->bool`] CURVE_PLACE_CENTRE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated l (v:B->bool),l') (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(galois_group(l,l') (j:B->C))
        ==> IMAGE f ic SUBSET (ic:C->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "ic" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `l':C ring`;
                   `subring_generated l (v:B->bool)`; `l':C ring`;
                   `j:B->C`; `j:B->C`; `I:B->B`; `f:C->C`; `x:C`]
      INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GALOIS_GROUP_FIXES THEN
    ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l' (ic:C->bool)) = ic`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN EXPAND_TAC "ic" THEN
    MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier l /\
         (j:B->C) a IN (ic:C->bool) INTER
            {y | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))}} =
    {a | a IN ring_carrier l /\
         j a IN ic INTER
            {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN X_GEN_TAC `a:B` THEN
    ASM_CASES_TAC `(a:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `ring_inv l' ((j:B->C) a) = j(ring_inv l a)` SUBST1_TAC THENL
     [ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV; field_extension]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`j:B->C`; `l:B ring`; `l':C ring`; `subring_generated l' (ic:C->bool)`;
    `(ic:C->bool) INTER
     {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
    `(ic:C->bool) INTER
     {y | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))}`]
   GALOIS_GROUP_TRANSITIVE_PRIME_IDEALS) THEN
  ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED;
               MAXIMAL_IMP_PRIME_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:C->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:C->C` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_automorphism l' (f:C->C)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l ==> (f:C->C)((j:B->C) x) = j x`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_FIXES]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:C->bool) SUBSET ring_carrier l'` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) (IMAGE (f:C->C) w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `f:C->C`; `I:A->A`; `w:C->bool`] CURVE_PLACE_IMAGE) THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM; o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> ((j:B->C) y IN IMAGE (f:C->C) w <=> y IN v)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `j:B->C`; `f:C->C`; `w:C->bool`]
      CURVE_PLACE_RESTRICT_GALOIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:C->C)
      {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} =
    {y | y IN IMAGE f w /\
         (y = ring_0 l' \/ ~(ring_inv l' y IN IMAGE f w))}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_TAC `f':C->C` o
      REWRITE_RULE[ring_automorphism; ring_isomorphism] o
      check (fun th -> concl th = `ring_automorphism l' (f:C->C)`)) THEN
    SUBGOAL_THEN `valuation_subring l' (w:C->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_place]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l':C ring`; `f:C->C`; `f':C->C`; `w:C->bool`]
      VALUATION_SUBRING_ISOMORPHISM_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{y:C | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`) THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:C->C) ic = ic` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `l':C ring`;
                   `subring_generated l' (ic:C->bool)`; `f:C->C`]
      GALOIS_GROUP_SUBRING_IMAGE) THEN
    ASM_SIMP_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `IMAGE (f:C->C) w`; `w':C->bool`]
    CURVE_PLACE_CENTRE_INJ) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION] THEN
  SUBGOAL_THEN `!x y. (f:C->C) x = f y <=> x = y` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_PERMUTES; PERMUTES_INJECTIVE]; ALL_TAC] THEN
  UNDISCH_TAC
   `IMAGE (f:C->C)
      ((ic:C->bool) INTER
       {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) =
    ic INTER {y | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))}` THEN
  ASM_SIMP_TAC[IMAGE_INTER_INJ]);;

let CURVE_INERTIA_DEGREE_GALOIS = prove
 (`!k l l' (h:A->B) (j:B->C) v w w'.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        galois_extension (l,l') j /\ curve_place (k,l) h v /\
        curve_place (k,l') (j o h) w /\ curve_place (k,l') (j o h) w' /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        (!y. y IN ring_carrier l ==> (j y IN w' <=> y IN v))
        ==> residue_degree
             (subring_generated l v,subring_generated l' w') j
             {y | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))} =
            residue_degree
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`; `w':C->bool`] CURVE_PLACE_GALOIS_TRANSITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:C->C`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `I:B->B`; `I:A->A`; `s:C->C`; `v:B->bool`; `w:C->bool`]
    CURVE_INERTIA_DEGREE_IMAGE) THEN
  REWRITE_TAC[IMAGE_I; I_THM; RING_AUTOMORPHISM_I] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; GALOIS_GROUP_FIXES]);;

let CURVE_RAMIFICATION_INDEX_GALOIS = prove
 (`!k l l' (h:A->B) (j:B->C) v w w'.
        field_extension (k,l) h /\ finite_extension (l,l') j /\
        galois_extension (l,l') j /\ curve_place (k,l) h v /\
        curve_place (k,l') (j o h) w /\ curve_place (k,l') (j o h) w' /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        (!y. y IN ring_carrier l ==> (j y IN w' <=> y IN v))
        ==> ramification_index
             (subring_generated l v,subring_generated l' w') j
             {y | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))} =
            ramification_index
             (subring_generated l v,subring_generated l' w) j
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `w:C->bool`; `w':C->bool`] CURVE_PLACE_GALOIS_TRANSITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:C->C`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `I:B->B`; `I:A->A`; `s:C->C`; `v:B->bool`; `w:C->bool`]
    CURVE_RAMIFICATION_INDEX_IMAGE) THEN
  REWRITE_TAC[IMAGE_I; I_THM; RING_AUTOMORPHISM_I] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
  ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM; GALOIS_GROUP_FIXES]);;
