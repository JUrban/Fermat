(* ========================================================================= *)
(* Local Hecke coset systems at a prime P and adelic Hecke coset systems     *)
(* for the level-one subgroups.                                              *)
(*                                                                           *)
(* The transfer HECKE_COSET_SYSTEM_PADIC_TO_ADELIC, with the general lemmas  *)
(* it uses (Hecke coset systems under a change of the double coset           *)
(* representative or of the representatives, uniformizer independence of     *)
(* the local double coset, the local-to-adelic transfer).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 11 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/transcendentals.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/ring_groups.ml";;
needs "Library/grouptheory.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "Algebra/completion.ml";;
needs "ANT/integral.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/floor.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/relative_split.ml";;
needs "Library/rational_field.ml";;
needs "Library/sl2z.ml";;
needs "Library/iter.ml";;
needs "Library/rstc.ml";;
needs "Library/isum.ml";;
needs "Library/dickson.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/bruhat_tits.ml";;
type_invention_error := true;;

let adelicheckecoset_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: a Hecke coset system depends on g only through the double        *)
(* coset U g U.                                                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_DOUBLE_COSET_EQ = prove
 (`!(G:A group) u g g' (s:K->bool) (reps:K->A).
        group_setmul G (right_coset G u g) u =
        group_setmul G (right_coset G u g') u
        ==> (hecke_coset_system G u g s reps <=>
             hecke_coset_system G u g' s reps)`,
  SIMP_TAC[hecke_coset_system]);;

(* ------------------------------------------------------------------------- *)
(* General: U (g h) U = U g U for h in the subgroup U.                       *)
(* ------------------------------------------------------------------------- *)

let DOUBLE_COSET_MUL_RIGHT_SUBGROUP = prove
 (`!(G:A group) u g h.
        u subgroup_of G /\ g IN group_carrier G /\ h IN u
        ==> group_setmul G (right_coset G u (group_mul G g h)) u =
            group_setmul G (right_coset G u g) u`,
  REWRITE_TAC[subgroup_of; EXTENSION; IN_DOUBLE_COSET; SUBSET] THEN
  REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN `(a:A) IN group_carrier G /\ (b:A) IN group_carrier G /\
                 (h:A) IN group_carrier G` STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC]) THENL
   [MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G (h:A) b`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G (group_inv G (h:A)) b`] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    SUBGOAL_THEN `group_mul G (h:A) (group_mul G (group_inv G h) b) = b`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV]]]);;

(* ------------------------------------------------------------------------- *)
(* General: conversely, the identity system on IMAGE reps s gives a system   *)
(* with representatives reps when reps is injective on s.                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_REINDEX = prove
 (`!(G:A group) u g (s:K->bool) (reps:K->A).
        hecke_coset_system G u g (IMAGE reps s) (\y. y) /\
        (!i j. i IN s /\ j IN s /\ reps i = reps j ==> i = j)
        ==> hecke_coset_system G u g s reps`,
  REWRITE_TAC[hecke_coset_system; FORALL_IN_IMAGE; EXISTS_IN_IMAGE;
              IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: the representatives of a Hecke coset system lie in the group.    *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_REPS_IN_CARRIER = prove
 (`!(G:A group) u g (s:K->bool) (reps:K->A).
        u SUBSET group_carrier G /\ g IN group_carrier G /\
        hecke_coset_system G u g s reps
        ==> !i. i IN s ==> reps i IN group_carrier G`,
  REWRITE_TAC[hecke_coset_system; IN_DOUBLE_COSET; SUBSET] THEN
  SMT_TAC[GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* General: diag(h p,1) is invertible over the fraction field k of r for     *)
(* p irreducible in r.                                                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_OF_FRACTIONS_DIAG_IRREDUCIBLE_IN_GL = prove
 (`!(r:A ring) (k:B ring) (h:A->B) p.
        field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k) IN
            group_carrier(general_linear_group k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(r,k) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_RZERO; RING_SUB_RZERO; FIELD_UNIT] THEN
  ASM_SMT_TAC[ring_monomorphism; RING_HOMOMORPHISM_0; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* General: over a DVR r with fraction field k, the double coset of          *)
(* diag(h q,1) under the integral subgroup GL_2(r) does not depend on the    *)
(* irreducible q (two irreducibles differ by a unit).                        *)
(* ------------------------------------------------------------------------- *)

let LOCAL_HECKE_DOUBLE_COSET_IRREDUCIBLE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) p q.
        DVR r /\ field_of_fractions(r,k) h /\
        ring_irreducible r p /\ ring_irreducible r q
        ==> group_setmul (general_linear_group k)
             (right_coset (general_linear_group k)
               (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group r)))
               (ring_mat2 (h q) (ring_0 k) (ring_0 k) (ring_1 k)))
             (IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group r))) =
            group_setmul (general_linear_group k)
             (right_coset (general_linear_group k)
               (IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group r)))
               (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)))
             (IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `q:A`] DVR_IRREDUCIBLE_ASSOCIATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier r /\ ~(p = ring_0 r) /\
                (e:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible; ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(r,k) (h:A->B)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mat2 ((h:A->B) (ring_mul r p e)) (ring_0 k) (ring_0 k) (ring_1 k) =
    group_mul (general_linear_group k)
     (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))
     (ring_matrix_map h (ring_mat2 e (ring_0 r) (ring_0 r) (ring_1 r)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MAP_MAT2] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th;
                  MATCH_MP RING_HOMOMORPHISM_1 th] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
                 RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1; RING_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC DOUBLE_COSET_MUL_RIGHT_SUBGROUP THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `general_linear_group r:(A^2^2)group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP; CARRIER_SUBGROUP_OF];
    ASM_MESON_TAC[FIELD_OF_FRACTIONS_DIAG_IRREDUCIBLE_IN_GL];
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_RZERO; RING_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* A local Hecke coset system (s, reps) at P for the integral subgroup and   *)
(* diag(u,1), u a uniformizer of O in P minus P^2, maps to an adelic Hecke   *)
(* coset system for the level-one subgroup of n meet the finite subgroup     *)
(* with the Hecke generator at P (any number field k, prime P, ideal n not   *)
(* in P, uniformizer u and index set s).                                     *)
(* ------------------------------------------------------------------------- *)

the_interface := adelicheckecoset_saved_interface;;
