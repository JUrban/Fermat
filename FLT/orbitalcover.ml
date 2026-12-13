(* ========================================================================= *)
(* Finiteness of regular semisimple orbits in GL_2(K_v). For a complete DVR  *)
(* R with finite residue field, 4 <> 0 and fraction field K, a regular       *)
(* semisimple c in GL_2(K) and d <> 0, the x with d (x^-1 c x) integral lie  *)
(* in finitely many double cosets Z(c) y GL_2(R) (split case by              *)
(* diagonalisation, elliptic case by the entry bounds of a nonsquare         *)
(* discriminant); with bounded denominators of finitely many translates this *)
(* gives double coset representatives for an orbital integral over K_v.      *)
(* Copies: LOCAL_SQUARE_ONE_PLUS_FOUR and LOCAL_APPROX_TIMES_SQUARE are      *)
(* local lets of FLT/localbasechange.ml, promoted here as                    *)
(* theorems.                                                                 *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 15 of the 27 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind_struct.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/matrix_groups.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_degree.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/vectorspaces.ml";;
needs "Multivariate/gamma.ml";;
needs "ANT/different.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Algebra/integral.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "FLT/semilocalcomp.ml";;
needs "FLT/localgl2.ml";;
needs "FLT/localfield.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/unitfactor.ml";;
needs "FLT/sidele_cohomology.ml";;

let orbitalcover_saved_interface = !the_interface;;
prioritize_num();;

(* Double coset representatives, fraction cosets, integral matrices.         *)

let GROUP_DOUBLE_COSET_REPRESENTATIVES = prove
 (`!G (z:A->bool) u s0 P.
     z subgroup_of G /\ u subgroup_of G /\
     FINITE s0 /\ s0 SUBSET group_carrier G /\
     (!x. P x ==> ?y t w. y IN s0 /\ t IN z /\ w IN u /\
                          x = group_mul G (group_mul G t y) w)
     ==> ?s. FINITE s /\ s SUBSET group_carrier G /\
             (!x y t w. x IN s /\ y IN s /\ t IN z /\ w IN u /\
                        y = group_mul G (group_mul G t x) w ==> y = x) /\
             (!x. P x ==> ?y t w. y IN s /\ t IN z /\ w IN u /\
                                  x = group_mul G (group_mul G t y) w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
    STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (LABEL_TAC "cover"))))) THEN
  ABBREV_TAC `rel = \x y:A. ?t w. t IN z /\ w IN u /\
                         y = group_mul G (group_mul G t x) w` THEN
  SUBGOAL_THEN `!x:A. x IN group_carrier G ==> (rel:A->A->bool) x x`
  ASSUME_TAC THENL
   [EXPAND_TAC "rel" THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_id G:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID; GROUP_MUL; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. x IN group_carrier G /\ (rel:A->A->bool) x y
                       ==> y IN group_carrier G /\ rel y x`
  ASSUME_TAC THENL
   [EXPAND_TAC "rel" THEN REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G /\ (w:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MAP_EVERY EXISTS_TAC [`group_inv G t:A`; `group_inv G w:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y y':A. x IN group_carrier G /\ (rel:A->A->bool) x y /\
                          rel y y' ==> rel x y'`
  (LABEL_TAC "trans") THENL
   [EXPAND_TAC "rel" THEN REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `t1:A` (X_CHOOSE_THEN `w1:A` STRIP_ASSUME_TAC))
      (X_CHOOSE_THEN `t2:A` (X_CHOOSE_THEN `w2:A` STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`group_mul G t2 t1:A`; `group_mul G w1 w2:A`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(t1:A) IN group_carrier G /\ (w1:A) IN group_carrier G /\
                  (t2:A) IN group_carrier G /\ (w2:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN s0 ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep:A->A. (!x. x IN s0 ==> rep x IN s0 /\ (rel:A->A->bool) x (rep x)) /\
               (!x x'. x IN s0 /\ x' IN s0 /\ rel x x' ==> rep x = rep x')`
  (X_CHOOSE_THEN `rep:A->A` (CONJUNCTS_THEN2 (LABEL_TAC "repp")
     (LABEL_TAC "repu"))) THENL
   [EXISTS_TAC `\x:A. @y. y IN s0 /\ (rel:A->A->bool) x y` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `x:A` THEN ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
      EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THENL
       [EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[];
        EXISTS_TAC `x':A` THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (rep:A->A) s0` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b t w. a IN s0 /\ b IN s0 /\ t IN z /\ w IN u /\
              group_mul G (group_mul G t (rep a)) w = (rep:A->A) b
              ==> rep b = rep a`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `(rel:A->A->bool) (rep(a:A)) (rep(b:A))` ASSUME_TAC THENL
     [EXPAND_TAC "rel" THEN REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`t:A`; `w:A`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "repu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "trans" MATCH_MP_TAC THEN EXISTS_TAC `(rep:A->A) b` THEN
    ASM_SIMP_TAC[] THEN
    USE_THEN "trans" MATCH_MP_TAC THEN EXISTS_TAC `(rep:A->A) a` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  USE_THEN "cover" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(P:A->bool) x`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `w:A`
    STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(rel:A->A->bool) y x` ASSUME_TAC THENL
   [EXPAND_TAC "rel" THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`t:A`; `w:A`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(rel:A->A->bool) (rep(y:A)) x` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `y:A` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "rel" THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t':A` (X_CHOOSE_THEN `w':A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`rep(y:A):A`; `t':A`; `w':A`] THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
   [EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]; ASM_SMT_TAC[]]);;

let DVR_FRACTION_COSET_REPRESENTATIVES = prove
 (`!(R:B ring) (K:A ring) h m a b.
     DVR R /\ field_of_fractions(R,K) h /\ maximal_ideal R m /\
     FINITE(ring_carrier(quotient_ring R m)) /\
     a IN ring_carrier K /\ ~(a = ring_0 K) /\
     b IN ring_carrier K /\ ~(b = ring_0 K)
     ==> ?W. FINITE W /\ W SUBSET ring_carrier K /\
             !w. w IN ring_carrier K /\
                 ring_mul K a w IN IMAGE h (ring_carrier R)
                 ==> ?w0 u0. w0 IN W /\ u0 IN IMAGE h (ring_carrier R) /\
                             w = ring_add K w0 (ring_mul K b u0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  SUBGOAL_THEN `integral_domain (K:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul K a b:A`) THEN
  ASM_SIMP_TAC[RING_MUL; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x0:B`; `y0:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((h:B->A) y0 = ring_0 K) /\ ~(h x0 = ring_0 K) /\
                (h:B->A) x0 IN ring_carrier K /\ h y0 IN ring_carrier K /\
                ~(x0 = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~((h:B->A) y0 = ring_0 K)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) x0 IN ring_carrier K /\ h y0 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:B->A) x0 = ring_0 K)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_MUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `j = ideal_generated R {x0:B}` THEN
  SUBGOAL_THEN `ring_ideal R (j:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring R (j:B->bool)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `m:B->bool`; `j:B->bool`]
      DVR_IDEAL_MAXIMAL_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x0:B) IN j` MP_TAC THENL
       [EXPAND_TAC "j" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
        ASM SET_TAC[];
        ASM SET_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
      MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
      ASM_SMT_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_NOETHERIAN;
                    MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?E. FINITE E /\ E SUBSET ring_carrier R /\
        IMAGE (ring_coset R (j:B->bool)) (ring_carrier R) =
        IMAGE (ring_coset R j) E`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM FINITE_SUBSET_IMAGE; SUBSET_REFL] THEN
    UNDISCH_TAC `FINITE(ring_carrier(quotient_ring R (j:B->bool)))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING; SIMPLE_IMAGE; ETA_AX];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\e:B. ring_mul K b (ring_mul K (h e)
                             (ring_inv K ((h:B->A) x0)))) E` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_INV] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `w:A` THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `o1:B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_mul R (y0:B) o1 IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset R j (ring_mul R y0 o1) IN
                IMAGE (ring_coset R (j:B->bool)) E`
  MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub R (ring_mul R y0 o1) e IN (j:B->bool)` MP_TAC THENL
   [ASM_SMT_TAC[RING_COSET_EQ]; ALL_TAC] THEN
  EXPAND_TAC "j" THEN
  SIMP_TAC[IDEAL_GENERATED_SING; ASSUME `(x0:B) IN ring_carrier R`;
           IN_ELIM_THM] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul K b (ring_mul K (h e) (ring_inv K ((h:B->A) x0)))`;
    `(h:B->A) s`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `e:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `s:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(h:B->A) s IN ring_carrier K /\ h e IN ring_carrier K /\
                h o1 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K ((h:B->A) y0) (h o1) =
                ring_add K (h e) (ring_mul K (h x0) (h s))` MP_TAC THENL
   [SUBGOAL_THEN `ring_mul R y0 o1 = ring_add R e (ring_mul R x0 (s:B))`
    MP_TAC THENL
     [UNDISCH_TAC `ring_sub R (ring_mul R y0 o1) e = ring_mul R x0 (s:B)` THEN
      RING_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `h:B->A`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv K ((h:B->A) x0) IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K ((h:B->A) x0) (ring_inv K (h x0)) = ring_1 K`
  MP_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  UNDISCH_TAC `ring_mul K ((h:B->A) y0) (ring_mul K a b) = h x0` THEN
  UNDISCH_TAC `ring_mul K a w = (h:B->A) o1` THEN
  RING_TAC);;

let IN_INTEGRAL_MATRIX_SET_MAT2 = prove
 (`!u a b c d:A.
     ring_mat2 a b c d IN integral_matrix_set u <=>
     a IN u /\ b IN u /\ c IN u /\ d IN u`,
  REWRITE_TAC[integral_matrix_set; IN_ELIM_THM; FORALL_1_2_2;
              RING_MAT2_COMPONENT]);;

let INTEGRAL_MATRIX_SET_RING_MATRIX_MUL = prove
 (`!(r:A ring) u m1 m2.
     u SUBSET ring_carrier r /\
     (!x y. x IN u /\ y IN u ==> ring_add r x y IN u /\ ring_mul r x y IN u) /\
     m1 IN integral_matrix_set u /\ m2 IN integral_matrix_set u
     ==> ring_matrix_mul r m1 m2 IN integral_matrix_set u`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INTEGRAL_MATRIX_SET_MAT2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN u ==> x IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; IN_INTEGRAL_MATRIX_SET_MAT2]);;

let RING_MATRIX_MAP_MUL_SCALAR_2 = prove
 (`!(r:A ring) d (m1:A^2^2) (m2:A^2^2).
     d IN ring_carrier r /\ ring_matrix r m1 /\ ring_matrix r m2
     ==> ring_matrix_map (ring_mul r d) (ring_matrix_mul r m1 m2) =
         ring_matrix_mul r m1 (ring_matrix_map (ring_mul r d) m2) /\
         ring_matrix_map (ring_mul r d) (ring_matrix_mul r m1 m2) =
         ring_matrix_mul r (ring_matrix_map (ring_mul r d) m1) m2`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_MAP_MAT2; RING_MUL;
               RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let INTEGRAL_UNITS_SET_CONJ_SCALAR_2 = prove
 (`!(r:A ring) u (g:A^2^2) (m:A^2^2) d.
     u SUBSET ring_carrier r /\
     (!x y. x IN u /\ y IN u ==> ring_add r x y IN u /\ ring_mul r x y IN u) /\
     g IN integral_units_set r u /\ ring_matrix r m /\ d IN ring_carrier r /\
     ring_matrix_map (ring_mul r d)
       (ring_matrix_mul r
          (ring_matrix_mul r (group_inv (general_linear_group r) g) m) g)
       IN integral_matrix_set u
     ==> ring_matrix_map (ring_mul r d) m IN integral_matrix_set u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[integral_units_set; IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `m = ring_matrix_mul r
          (ring_matrix_mul r g
             (ring_matrix_mul r (ring_matrix_mul r (ring_matrix_inv r g) m)
                g))
          (ring_matrix_inv r (g:A^2^2))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
                 RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
                 RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_RID];
    ALL_TAC] THEN
  W(fun (_,w) -> SUBGOAL_THEN
     (mk_eq(rand(rator w),
      `ring_matrix_mul r
         (ring_matrix_mul r g
           (ring_matrix_map (ring_mul r d)
             (ring_matrix_mul r
                (ring_matrix_mul r (ring_matrix_inv r g) m) g)))
         (ring_matrix_inv r (g:A^2^2))`)) SUBST1_TAC) THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_MUL_SCALAR_2; RING_MATRIX_MUL;
                  RING_MATRIX_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_MATRIX_SET_RING_MATRIX_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_MATRIX_SET_RING_MATRIX_MUL THEN ASM_REWRITE_TAC[]);;

let RING_MATRIX_MAP_IN_INTEGRAL_UNITS_SET = prove
 (`!(R:B ring) (K:A ring) h (g:B^2^2).
     ring_homomorphism(R,K) h /\ g IN group_carrier(general_linear_group R)
     ==> ring_matrix_map h g IN
         integral_units_set K (IMAGE h (ring_carrier R))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_units_set; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:B^2^2`]
    RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_matrix R (g:B^2^2) /\
                ring_matrix R (group_inv (general_linear_group R) g)`
  MP_TAC THENL
   [ASM_MESON_TAC[GROUP_INV; IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[ring_matrix; integral_matrix_set; IN_ELIM_THM; DIMINDEX_2] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  MESON_TAC[FUN_IN_IMAGE]);;

let INTEGRAL_UNITS_SET_MUL = prove
 (`!(r:A ring) u g1 g2.
     u SUBSET ring_carrier r /\
     (!x y. x IN u /\ y IN u ==> ring_add r x y IN u /\ ring_mul r x y IN u) /\
     g1 IN integral_units_set r u /\ g2 IN integral_units_set r u
     ==> group_mul (general_linear_group r) g1 g2 IN integral_units_set r u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_units_set; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV_MUL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN CONJ_TAC THEN
  MATCH_MP_TAC INTEGRAL_MATRIX_SET_RING_MATRIX_MUL THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GENERAL_LINEAR_GROUP]);;

(* The split and diagonal cases; local square lemmas; the entry bounds of    *)
(* the elliptic case.                                                        *)

let RING_MAT2_UPPER_CONJ_DIAGONAL = prove
 (`!(K:A ring) p q s l1 l2.
     field K /\ p IN ring_carrier K /\ q IN ring_carrier K /\
     s IN ring_carrier K /\ l1 IN ring_carrier K /\ l2 IN ring_carrier K /\
     ~(p = ring_0 K) /\ ~(s = ring_0 K)
     ==> ring_matrix_mul K
           (ring_matrix_mul K (ring_matrix_inv K (ring_mat2 p q (ring_0 K) s))
              (ring_mat2 l1 (ring_0 K) (ring_0 K) l2))
           (ring_mat2 p q (ring_0 K) s) =
         ring_mat2 l1 (ring_mul K (ring_sub K l1 l2)
                         (ring_mul K q (ring_inv K p)))
                   (ring_0 K) l2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv K (ring_mul K p s) IN ring_carrier (K:A ring) /\
    ring_mul K (ring_mul K p s) (ring_inv K (ring_mul K p s)) = ring_1 K /\
    ring_inv K p IN ring_carrier K /\
    ring_mul K p (ring_inv K p) = ring_1 K`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC FIELD_MUL_RINV) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_MUL_RZERO; RING_SUB_RZERO;
               RING_MUL; RING_NEG_0] THEN
  ABBREV_TAC `i = ring_inv K (ring_mul K p s):A` THEN
  SUBGOAL_THEN
   `ring_mul K i s IN ring_carrier (K:A ring) /\
    ring_mul K i (ring_neg K q) IN ring_carrier K /\
    ring_mul K i p IN ring_carrier K /\
    ring_mul K (ring_mul K i s) l1 IN ring_carrier K /\
    ring_mul K (ring_mul K i (ring_neg K q)) l2 IN ring_carrier K /\
    ring_mul K (ring_mul K i p) l2 IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MUL_RZERO; RING_MUL_LZERO;
               RING_ADD_RZERO; RING_ADD_LZERO] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN
  UNDISCH_TAC `ring_mul K (ring_mul K p s) i = ring_1 K:A` THEN
  UNDISCH_TAC `ring_mul K p (ring_inv K p) = ring_1 K:A` THEN
  RING_TAC THEN ASM_SIMP_TAC[RING_INV; RING_MUL]);;
let GL2_DIAGONAL_CONJUGATE_INTEGRAL_FINITE = prove
 (`!(R:B ring) (K:A ring) h m l1 l2 d.
     DVR R /\ field_of_fractions(R,K) h /\ maximal_ideal R m /\
     FINITE(ring_carrier(quotient_ring R m)) /\
     l1 IN ring_carrier K /\ l2 IN ring_carrier K /\
     ~(l1 = ring_0 K) /\ ~(l2 = ring_0 K) /\ ~(l1 = l2) /\
     d IN ring_carrier K /\ ~(d = ring_0 K)
     ==> ?S0. FINITE S0 /\ S0 SUBSET group_carrier(general_linear_group K) /\
              !x. x IN group_carrier(general_linear_group K) /\
                  ring_matrix_map (ring_mul K d)
                   (group_mul (general_linear_group K)
                     (group_mul (general_linear_group K)
                       (group_inv (general_linear_group K) x)
                       (ring_mat2 l1 (ring_0 K) (ring_0 K) l2)) x)
                  IN integral_matrix_set (IMAGE h (ring_carrier R))
                  ==> ?y t u. y IN S0 /\
                        t IN group_centralizer (general_linear_group K)
                               {ring_mat2 l1 (ring_0 K) (ring_0 K) l2} /\
                        u IN integral_units_set K (IMAGE h (ring_carrier R)) /\
                        x = group_mul (general_linear_group K)
                              (group_mul (general_linear_group K) t y) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `IMAGE (h:B->A) (ring_carrier R) SUBSET ring_carrier K /\
    (!x y. x IN IMAGE h (ring_carrier R) /\ y IN IMAGE h (ring_carrier R)
           ==> ring_add K x y IN IMAGE h (ring_carrier R) /\
               ring_mul K x y IN IMAGE h (ring_carrier R))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_ADD;
                  RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `m:B->bool`;
                 `ring_mul K d (ring_sub K l1 l2):A`; `ring_1 K:A`]
    DVR_FRACTION_COSET_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB_EQ_0] THEN
    ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (\w. ring_mat2 (ring_1 K) w (ring_0 K) (ring_1 K:A)) W` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:A) IN ring_carrier K` ASSUME_TAC THENL
     [UNDISCH_TAC `(w:A) IN W` THEN
      UNDISCH_TAC `W SUBSET ring_carrier(K:A ring)` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LID; RING_SUB_RZERO;
                 RING_UNIT_1];
    ALL_TAC] THEN
  X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:A^2^2`]
    GL2_IWASAWA_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A^2^2` (X_CHOOSE_THEN `u0:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(u0:A^2^2) IN integral_units_set K (IMAGE (h:B->A) (ring_carrier R)) /\
                u0 IN group_carrier(general_linear_group K)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u0:A^2^2) IN IMAGE (ring_matrix_map (h:B->A))
                   (group_carrier(general_linear_group R))` THEN
    REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_IN_INTEGRAL_UNITS_SET] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x':B^2^2`]
      RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?p q s:A. b = ring_mat2 p q (ring_0 K) s`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`(b:A^2^2)$1$1`; `(b:A^2^2)$1$2`; `(b:A^2^2)$2$2`] THEN
    GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    can (find_term ((=) `ring_unit:A ring->A->bool`)) (concl th) &&
    can (find_term ((=) `q:A`)) (concl th))) THEN
  SUBGOAL_THEN `ring_unit K (ring_mul K p (s:A))` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit K (ring_sub K (ring_mul K p s)
                   (ring_mul K q (ring_0 K)):A)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p:A = ring_0 K) /\ ~(s:A = ring_0 K)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit K (ring_mul K p (s:A))` THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; DE_MORGAN_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 p q (ring_0 K) (s:A) IN group_carrier(general_linear_group K) /\
    ring_mat2 l1 (ring_0 K) (ring_0 K) (l2:A) IN
      group_carrier(general_linear_group K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_MUL] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_mul K d)
     (ring_matrix_mul K
       (ring_matrix_mul K (ring_matrix_inv K (ring_mat2 p q (ring_0 K) s))
          (ring_mat2 l1 (ring_0 K) (ring_0 K) l2))
       (ring_mat2 p q (ring_0 K) (s:A)))
    IN integral_matrix_set (IMAGE (h:B->A) (ring_carrier R))`
  MP_TAC THENL
   [MATCH_MP_TAC INTEGRAL_UNITS_SET_CONJ_SCALAR_2 THEN
    EXISTS_TAC `u0:A^2^2` THEN ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `ring_mul K d:A->A`)) (concl th) &&
      can (find_term ((=) `x:A^2^2`)) (concl th))) THEN
    MATCH_MP_TAC(MESON[] `(a:A^2^2) = b ==> a IN s ==> b IN s`) THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `x = group_mul (general_linear_group K)
                        (ring_mat2 p q (ring_0 K) s) (u0:A^2^2)`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    (SUBGOAL_THEN `ring_matrix K (u0:A^2^2)` ASSUME_TAC THENL
     [UNDISCH_TAC `(u0:A^2^2) IN group_carrier(general_linear_group K)` THEN
      SIMP_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
                 RING_MATRIX_MAT2; RING_0]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv K p IN ring_carrier (K:A ring) /\
    ring_mul K p (ring_inv K p) = ring_1 K /\
    ring_mul K q (ring_inv K p) IN ring_carrier K /\
    ring_sub K l1 l2 IN ring_carrier K /\
    ring_mul K d (ring_sub K l1 l2) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC FIELD_MUL_RINV) THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL; RING_SUB];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_UPPER_CONJ_DIAGONAL; RING_MATRIX_MAP_MAT2;
               IN_INTEGRAL_MATRIX_SET_MAT2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul K q (ring_inv K p):A` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `W:A->bool`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w0:A`; `v:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w0:A) IN ring_carrier K /\ (v:A) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(w0:A) IN W` THEN
      UNDISCH_TAC `W SUBSET ring_carrier(K:A ring)` THEN SET_TAC[];
      UNDISCH_TAC `(v:A) IN IMAGE (h:B->A) (ring_carrier R)` THEN
      UNDISCH_TAC `IMAGE (h:B->A) (ring_carrier R) SUBSET ring_carrier K` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (ring_1 K) w0 (ring_0 K) (ring_1 K):A^2^2` THEN
  EXISTS_TAC `ring_mat2 p (ring_0 K) (ring_0 K) s:A^2^2` THEN
  EXISTS_TAC `group_mul (general_linear_group K)
    (ring_mat2 (ring_1 K) v (ring_0 K) (ring_1 K)) (u0:A^2^2)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `w0:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_MUL] THEN
    X_GEN_TAC `y:A^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO; RING_MUL] THEN
    ASM_SMT_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(MATCH_MP_TAC INTEGRAL_UNITS_SET_MUL THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `r0:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_IMAGE] o check (fun th -> concl th =
      `(v:A) IN IMAGE (h:B->A) (ring_carrier R)`)) THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (ring_mat2 (ring_1 R) r0 (ring_0 R) (ring_1 R))
    IN integral_units_set K (IMAGE h (ring_carrier R))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_INTEGRAL_UNITS_SET THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_RZERO; RING_SUB_RZERO; RING_UNIT_1];
    ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2; RING_HOMOMORPHISM_1;
                 RING_HOMOMORPHISM_0]] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
                                    MATCH_MP RING_HOMOMORPHISM_0 th]));
    (REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN `ring_matrix K (u0:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(u0:A^2^2) IN group_carrier(general_linear_group K)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 p q (ring_0 K) s =
    ring_matrix_mul K
     (ring_matrix_mul K (ring_mat2 p (ring_0 K) (ring_0 K) s)
        (ring_mat2 (ring_1 K) w0 (ring_0 K) (ring_1 K)))
     (ring_mat2 (ring_1 K) v (ring_0 K) (ring_1 (K:A ring)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
                 RING_ADD_RZERO; RING_ADD_LZERO; RING_0; RING_1; RING_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL; RING_MAT2_EQ;
                 RING_MUL_RID; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                 RING_MUL_LZERO] THEN
    REPEAT CONJ_TAC THEN
    UNDISCH_TAC
     `ring_mul K q (ring_inv K p) =
      ring_add K w0 (ring_mul K (ring_1 K) v):A` THEN
    UNDISCH_TAC `ring_mul K p (ring_inv K p) = ring_1 K:A` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MAT2; RING_MATRIX_MUL;
               RING_0; RING_1])]);;
let GROUP_CONJUGATE_DOUBLE_COSET_COVER_TRANSFER = prove
 (`!G (U:A->bool) (Q:A->bool) c h S0.
     h IN group_carrier G /\ c IN group_carrier G /\
     U SUBSET group_carrier G /\ FINITE S0 /\ S0 SUBSET group_carrier G /\
     (!x. x IN group_carrier G /\
          Q(group_mul G (group_mul G (group_inv G x) c) x)
          ==> ?y t u. y IN S0 /\ t IN group_centralizer G {c} /\ u IN U /\
                      x = group_mul G (group_mul G t y) u)
     ==> ?S1. FINITE S1 /\ S1 SUBSET group_carrier G /\
              (!x. x IN group_carrier G /\
                   Q(group_mul G (group_mul G (group_inv G x)
                       (group_mul G (group_mul G h c) (group_inv G h))) x)
                   ==> ?y t u.
                         y IN S1 /\
                         t IN group_centralizer G
                                {group_mul G (group_mul G h c)
                                   (group_inv G h)} /\
                         u IN U /\
                         x = group_mul G (group_mul G t y) u)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (group_mul G (h:A)) S0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:A` THEN
    DISCH_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `group_mul G (group_inv G h) (x:A)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (group_inv G (group_mul G (group_inv G h) x))
        c) (group_mul G (group_inv G h) x) =
      group_mul G (group_mul G (group_inv G x)
        (group_mul G (group_mul G h c) (group_inv G h))) (x:A)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    GROUP_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `t:A`; `u:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G /\ (u:A) IN group_carrier G /\
                (t:A) IN group_carrier G /\
                group_mul G t c = group_mul G c t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:A) IN group_centralizer G {c}` THEN
    REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`group_mul G h (y:A)`;
    `group_mul G (group_mul G h t) (group_inv G (h:A))`; `u:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN X_GEN_TAC `z:A` THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `group_mul G t c = group_mul G c (t:A)` THEN GROUP_TAC;
    UNDISCH_TAC `group_mul G (group_inv G h) x =
                 group_mul G (group_mul G t y) (u:A)` THEN
    GROUP_TAC]);;
let RING_MAT2_SPLIT_DIAGONALIZE = prove
 (`!(K:A ring) a b e f l1 l2.
     field K /\ a IN ring_carrier K /\ b IN ring_carrier K /\
     e IN ring_carrier K /\ f IN ring_carrier K /\
     l1 IN ring_carrier K /\ l2 IN ring_carrier K /\
     ~(l1 = l2) /\ ~(l1 = ring_0 K) /\ ~(l2 = ring_0 K) /\
     ring_add K l1 l2 = ring_add K a f /\
     ring_mul K l1 l2 = ring_sub K (ring_mul K a f) (ring_mul K b e)
     ==> ?h. h IN group_carrier(general_linear_group K) /\
             ring_mat2 a b e f =
             group_mul (general_linear_group K)
               (group_mul (general_linear_group K) h
                  (ring_mat2 l1 (ring_0 K) (ring_0 K) l2))
               (group_inv (general_linear_group K) h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 a b e f IN group_carrier(general_linear_group K) /\
    ring_mat2 l1 (ring_0 K) (ring_0 K) l2 IN
      group_carrier(general_linear_group (K:A ring))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; FIELD_UNIT; RING_SUB; RING_MUL; RING_MUL_RZERO;
                 RING_SUB_RZERO] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?h. h IN group_carrier(general_linear_group K) /\
        group_mul (general_linear_group K) (ring_mat2 a b e f) h =
        group_mul (general_linear_group K) h
          (ring_mat2 l1 (ring_0 K) (ring_0 K) (l2:A))`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:A^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_mul (general_linear_group K) (ring_mat2 a b e f) h =
      group_mul (general_linear_group K) h
        (ring_mat2 l1 (ring_0 K) (ring_0 K) (l2:A))` THEN
    GROUP_TAC] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  SUBGOAL_THEN
   `ring_sub K l1 a IN ring_carrier (K:A ring) /\
    ring_sub K l2 a IN ring_carrier K /\ ring_sub K a f IN ring_carrier K /\
    ring_sub K l1 f IN ring_carrier K /\ ring_unit K (ring_sub K l1 l2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; FIELD_UNIT; RING_SUB_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `b = ring_0 (K:A ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN
     `ring_mul K (ring_sub K l1 a) (ring_sub K l1 f) = ring_0 (K:A ring)`
    MP_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 RING_SUB; RING_SUB_EQ_0] THEN
    STRIP_TAC THENL
     [EXISTS_TAC `ring_mat2 (ring_sub K a f) (ring_0 K) e (ring_1 K):A^2^2`;
      EXISTS_TAC
       `ring_mat2 (ring_0 K) (ring_sub K a f) (ring_1 K) e:A^2^2`] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ;
                 RING_SUB] THEN
    REPEAT CONJ_TAC THEN TRY RING_TAC THEN
    TRY(ASM_SIMP_TAC[RING_0; RING_1; RING_SUB] THEN NO_TAC) THEN
    W(fun (asl,w) ->
      SUBGOAL_THEN (mk_eq(rand w,`ring_sub K l1 (l2:A)`)) SUBST1_TAC THENL
       [RING_TAC; FIRST_ASSUM ACCEPT_TAC]);
    EXISTS_TAC `ring_mat2 b b (ring_sub K l1 a) (ring_sub K l2 a):A^2^2` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN TRY RING_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL] THEN
    SUBGOAL_THEN
     `ring_sub K (ring_mul K b (ring_sub K l2 a))
        (ring_mul K b (ring_sub K l1 a)) = ring_mul K b (ring_sub K l2 l1:A)`
    SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB;
                 RING_SUB_EQ_0]]);;
let RING_QUADRATIC_DISTINCT_ROOTS_OF_SQUARE_DISC = prove
 (`!(K:A ring) s p w.
     field K /\ s IN ring_carrier K /\ p IN ring_carrier K /\
     w IN ring_carrier K /\ ~(w = ring_0 K) /\
     ~(ring_of_num K 2 = ring_0 K) /\
     ring_pow K w 2 =
       ring_sub K (ring_pow K s 2) (ring_mul K (ring_of_num K 4) p)
     ==> ?l1 l2. l1 IN ring_carrier K /\ l2 IN ring_carrier K /\
                 ~(l1 = l2) /\ ring_add K l1 l2 = s /\ ring_mul K l1 l2 = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv K (ring_of_num K 2) IN ring_carrier K /\
    ring_mul K (ring_of_num K 2) (ring_inv K (ring_of_num K 2)) =
    ring_1 (K:A ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN REWRITE_TAC[RING_OF_NUM];
      MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  ABBREV_TAC `i = ring_inv K (ring_of_num K 2):A` THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul K (ring_add K s w) i:A`; `ring_mul K (ring_sub K s w) i:A`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_SUB] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(w = ring_0 (K:A ring))` THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_mul K (ring_add K s w) i = ring_mul K (ring_sub K s w) i:A` THEN
    UNDISCH_TAC `ring_mul K (ring_of_num K 2) i = ring_1 K:A` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    UNDISCH_TAC `ring_mul K (ring_of_num K 2) i = ring_1 K:A` THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    SUBGOAL_THEN
     `ring_mul K (ring_of_num K 4) (ring_mul K i i) = ring_1 (K:A ring)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_mul K (ring_of_num K 2) i = ring_1 K:A` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `ring_pow K w 2 =
       ring_sub K (ring_pow K s 2) (ring_mul K (ring_of_num K 4) p):A` THEN
    SIMP_TAC[RING_POW_2; ASSUME `w IN ring_carrier (K:A ring)`;
             ASSUME `s IN ring_carrier (K:A ring)`] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    RING_TAC]);;
let GL2_SPLIT_CONJUGATE_INTEGRAL_FINITE = prove
 (`!(R:B ring) (K:A ring) h m c d l1 l2.
     DVR R /\ field_of_fractions(R,K) h /\ maximal_ideal R m /\
     FINITE(ring_carrier(quotient_ring R m)) /\
     c IN group_carrier(general_linear_group K) /\
     l1 IN ring_carrier K /\ l2 IN ring_carrier K /\ ~(l1 = l2) /\
     ring_add K l1 l2 = ring_matrix_trace K c /\
     ring_mul K l1 l2 = ring_matrix_det K c /\
     d IN ring_carrier K /\ ~(d = ring_0 K)
     ==> ?S0. FINITE S0 /\ S0 SUBSET group_carrier(general_linear_group K) /\
              !x. x IN group_carrier(general_linear_group K) /\
                  ring_matrix_map (ring_mul K d)
                   (group_mul (general_linear_group K)
                     (group_mul (general_linear_group K)
                       (group_inv (general_linear_group K) x) c) x)
                  IN integral_matrix_set (IMAGE h (ring_carrier R))
                  ==> ?y t u. y IN S0 /\
                        t IN group_centralizer (general_linear_group K) {c} /\
                        u IN integral_units_set K (IMAGE h (ring_carrier R)) /\
                        x = group_mul (general_linear_group K)
                              (group_mul (general_linear_group K) t y) u`,
  REPEAT GEN_TAC THEN SPEC_TAC(`c:A^2^2`,`c:A^2^2`) THEN
  GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `e:A`; `f:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_GENERAL_LINEAR_GROUP_MAT2] o check (fun th -> concl th =
     `ring_mat2 a b e f IN
      group_carrier(general_linear_group (K:A ring))`)) THEN
  MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`; `e:A`; `f:A`]
    RING_MATRIX_TRACE_MAT2) THEN
  MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`; `e:A`; `f:A`]
    RING_MATRIX_DET_MAT2) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THEN
  SUBGOAL_THEN `~(l1 = ring_0 K) /\ ~(l2 = ring_0 (K:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_unit K (ring_sub K (ring_mul K a f) (ring_mul K b e):A)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_mul K l1 l2 =
                  ring_sub K (ring_mul K a f) (ring_mul K b e):A`)) THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MUL_LZERO; RING_MUL_RZERO; RING_0;
                 RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `a:A`; `b:A`; `e:A`; `f:A`; `l1:A`; `l2:A`]
    RING_MAT2_SPLIT_DIAGONALIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `m:B->bool`; `l1:A`;
                 `l2:A`; `d:A`] GL2_DIAGONAL_CONJUGATE_INTEGRAL_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S0:A^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_mat2 l1 (ring_0 K) (ring_0 K) l2 IN
      group_carrier(general_linear_group K) /\
    integral_units_set K (IMAGE (h:B->A) (ring_carrier R)) SUBSET
      group_carrier(general_linear_group K)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_MUL_RZERO;
                   RING_SUB_RZERO; RING_MUL; RING_SUB];
      REWRITE_TAC[integral_units_set; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (K:A ring):(A^2^2)group`;
    `integral_units_set K (IMAGE (h:B->A) (ring_carrier R))`;
    `\m. ring_matrix_map (ring_mul K d) m IN
         integral_matrix_set (IMAGE (h:B->A) (ring_carrier R))`;
    `ring_mat2 l1 (ring_0 K) (ring_0 K) (l2:A)`; `g:A^2^2`;
    `S0:A^2^2->bool`] GROUP_CONJUGATE_DOUBLE_COSET_COVER_TRANSFER) THEN
  ASM_REWRITE_TAC[]);;
let INTEGRAL_UNITS_SET_SUBGROUP = prove
 (`!(r:A ring) u.
     u SUBSET ring_carrier r /\ ring_0 r IN u /\ ring_1 r IN u /\
     (!x y. x IN u /\ y IN u ==> ring_add r x y IN u /\ ring_mul r x y IN u)
     ==> integral_units_set r u subgroup_of general_linear_group r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[subgroup_of] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[integral_units_set; SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[integral_units_set; IN_ELIM_THM] THEN
    SIMP_TAC[GROUP_ID; GROUP_INV_ID] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
                IN_INTEGRAL_MATRIX_SET_MAT2] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[integral_units_set; IN_ELIM_THM] THEN
    SIMP_TAC[GROUP_INV; GROUP_INV_INV];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNITS_SET_MUL THEN
    ASM_REWRITE_TAC[]]);;

the_interface := orbitalcover_saved_interface;;
