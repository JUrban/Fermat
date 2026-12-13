(* ========================================================================= *)
(* The representations at the points of T_m, normalised and glued. The file  *)
(* needs FLT/galrep.ml and FLT/fibrering.ml.                                 *)
(*                                                                           *)
(*   GALOIS_REP_ADIC_RESIDUAL_NORMALIZE: an adic representation rb over a    *)
(*   local O-algebra R whose Frobenius traces and determinants reduce to     *)
(*   those of an absolutely irreducible residual representation rbar over    *)
(*   the residue field of O (outside a finite set) is conjugate, by a        *)
(*   matrix of GL_2(R), to one whose residual is exactly rbar: every entry   *)
(*   is congruent to the image of any lift in O of the entry of rbar.        *)
(*   Frobenius density is an antecedent in galrep.ml's form                  *)
(*   (GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS).                               *)
(*                                                                           *)
(*   points_fibre_rep rb n: the matrix of the tuples (rb i g)_i.             *)
(*   POINTS_FIBRE_REP_HOMOMORPHISM: for group homomorphisms rb i into GL_2   *)
(*   of local O-algebras R i, finite over O with local structure maps,       *)
(*   with residuals exactly rbar, points_fibre_rep rb n is a group           *)
(*   homomorphism into GL_2 of the fibre ring of the R i, its residual is    *)
(*   rbar and its traces are the tuples of the traces of the rb i.           *)
(*   POINTS_FIBRE_REP_UNRAMIFIED_AT: it is unramified wherever all rb i      *)
(*   are.                                                                    *)
(*                                                                           *)
(*   PRODUCT_RING_MATRIX_EQ (generic): matrices over a product ring are      *)
(*   equal when their projections are.                                       *)
(* ========================================================================= *)

needs "FLT/galrep.ml";;
needs "FLT/fibrering.ml";;

(* ------------------------------------------------------------------------- *)
(* Normalising the residual.                                                 *)
(* Let O have a residue map pl onto kf and R be a local O-algebra with       *)
(* maximal ideal M and a local structure map h, so that h induces a field    *)
(* map rf : kf -> R/M (RING_HOMOMORPHISM_EPIMORPHISM_FACTOR). If the         *)
(* Frobenius traces and determinants of an adic representation rb over R     *)
(* reduce to those of an absolutely irreducible residual representation rbar *)
(* outside a finite set, the residual of rb and rf o rbar have the same      *)
(* characteristic polynomials at Frobenius elements                          *)
(* (RING_MATRIX_CHARPOLY_EQ_2), so they are conjugate in GL_2(R/M)           *)
(* (GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS of FLT/galrep.ml, with            *)
(* Frobenius density as an antecedent). A lift C0 of the conjugating matrix  *)
(* is invertible (R is local), and the conjugate of rb by C0^-1 has residual *)
(* exactly rf o rbar: GALOIS_REP_ADIC_RESIDUAL_NORMALIZE.                    *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_RESIDUAL_NORMALIZE = prove
 (`!(k:A ring) (O:B ring) (kf:K ring) (pl:B->K) (R:X ring) (h:B->X) M
    (rbar:(A->A)->K^2^2) (rb:(A->A)->X^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        residue_map (O,kf) pl /\ local_ring R /\ maximal_ideal R M /\
        ring_homomorphism(O,R) h /\
        (!c. c IN ring_carrier O /\ ring_unit R (h c) ==> ring_unit O c) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group kf) rbar /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group kf) rbar /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          kf rbar /\
        galois_rep_adic (subfield_generated k {},k) I R M rb /\
        FINITE S /\
        (!p v m f c d.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
            c IN ring_carrier O /\ pl c = ring_matrix_trace kf (rbar f) /\
            d IN ring_carrier O /\ pl d = ring_matrix_det kf (rbar f)
            ==> ring_sub R (ring_matrix_trace R (rb f)) (h c) IN M /\
                ring_sub R (ring_matrix_det R (rb f)) (h d) IN M)
        ==> ?C. C IN group_carrier(general_linear_group R) /\
                !g i j c.
                  g IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                  1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
                  c IN ring_carrier O /\ pl c = (rbar g)$i$j
                  ==> ring_sub R
                        ((ring_matrix_mul R C
                           (ring_matrix_mul R (rb g)
                              (ring_matrix_inv R C)))$i$j)
                        (h c) IN M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(quotient_ring (R:X ring) M)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(O,kf) (pl:B->K) /\ field kf`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism; RESIDUE_MAP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `quotient_ring (R:X ring) M`;
                 `pl:B->K`;
       `ring_coset (R:X ring) M o (h:B->X)`]
    RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[residue_map]; ALL_TAC] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `R:X ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; MAXIMAL_IMP_RING_IDEAL];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:B->X) x IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; MAXIMAL_IMP_RING_IDEAL;
                 RING_COSET_EQ_IDEAL] THEN
    UNDISCH_TAC `maximal_ideal R (M:X->bool)` THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit O (x:B)` MP_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `residue_map (O,kf) (pl:B->K)` THEN
    REWRITE_TAC[residue_map; EXTENSION; ring_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `rf:K->X->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `residual_galois_rep (subfield_generated k {},k) I
      (quotient_ring (R:X ring) M)
      (\g. ring_matrix_map (ring_coset R M) ((rb:(A->A)->X^2^2) g)) /\
    residual_galois_rep (subfield_generated k {},k) I
      (quotient_ring (R:X ring) M)
      (\g. ring_matrix_map (rf:K->X->bool) ((rbar:(A->A)->K^2^2) g))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_ADIC_RESIDUAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RESIDUAL_GALOIS_REP_BASE_CHANGE THEN
      EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[residual_galois_rep]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
     [`k:A ring`; `quotient_ring (R:X ring) M`;
       `\g. ring_matrix_map (rf:K->X->bool) ((rbar:(A->A)->K^2^2) g)`;
       `\g. ring_matrix_map (ring_coset (R:X ring) M) ((rb:(A->A)->X^2^2) g)`;
       `S:num->bool`] GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[residual_galois_rep]) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE THEN
      EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field];
      MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(f:A->A) IN
        group_carrier(galois_group(subfield_generated k {},k) I)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                          (f:A->A)` THEN
        SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix kf ((rbar:(A->A)->K^2^2) f) /\
        ring_matrix R ((rb:(A->A)->X^2^2) f)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `galois_rep_adic (subfield_generated k {},k) I R M
            (rb:(A->A)->X^2^2)` THEN
        UNDISCH_TAC
         `group_homomorphism
           (galois_group(subfield_generated k {},k) I,
            general_linear_group kf) (rbar:(A->A)->K^2^2)` THEN
        REWRITE_TAC[galois_rep_adic; group_homomorphism; SUBSET;
          FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?c d. c IN ring_carrier O /\
              (pl:B->K) c = ring_matrix_trace kf ((rbar:(A->A)->K^2^2) f) /\
              d IN ring_carrier O /\ pl d = ring_matrix_det kf (rbar f)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `residue_map (O,kf) (pl:B->K)` THEN
        REWRITE_TAC[residue_map; ring_epimorphism] THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
        SUBGOAL_THEN
         `ring_matrix_trace kf ((rbar:(A->A)->K^2^2) f) IN ring_carrier kf /\
          ring_matrix_det kf (rbar f) IN ring_carrier kf`
        MP_TAC THENL
         [REWRITE_TAC[ring_matrix_trace; RING_SUM; RING_MATRIX_DET];
          MESON_TAC[]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
         [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `c:B`; `d:B`] o check
        (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 6)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_CHARPOLY_EQ_2 o
        snd) THEN
      SUBGOAL_THEN
       `ring_homomorphism(R,quotient_ring R M) (ring_coset (R:X ring) M)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; MAXIMAL_IMP_RING_IDEAL];
        ALL_TAC] THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THENL
         [EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `y:K` THEN DISCH_TAC THEN
          MATCH_MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (R:X ring) M`;
               `rf:K->X->bool`] RING_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_REWRITE_TAC[];
          EXISTS_TAC `R:X ring` THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `y:X` THEN DISCH_TAC THEN
          MATCH_MP_TAC(ISPECL [`R:X ring`; `quotient_ring (R:X ring) M`;
               `ring_coset (R:X ring) M`]
            RING_HOMOMORPHISM_IN_CARRIER) THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (R:X ring) M`;
                     `rf:K->X->bool`;
           `(rbar:(A->A)->K^2^2) f`] RING_MATRIX_TRACE_MAP) THEN
      MP_TAC(ISPECL [`R:X ring`; `quotient_ring (R:X ring) M`;
           `ring_coset (R:X ring) M`; `(rb:(A->A)->X^2^2) f`]
        RING_MATRIX_TRACE_MAP) THEN
      MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (R:X ring) M`;
                     `rf:K->X->bool`;
           `(rbar:(A->A)->K^2^2) f`] RING_MATRIX_DET_MAP) THEN
      MP_TAC(ISPECL [`R:X ring`; `quotient_ring (R:X ring) M`;
           `ring_coset (R:X ring) M`; `(rb:(A->A)->X^2^2) f`]
        RING_MATRIX_DET_MAP) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th =
          `(pl:B->K) c = ring_matrix_trace kf ((rbar:(A->A)->K^2^2) f)`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th =
          `(pl:B->K) d = ring_matrix_det kf ((rbar:(A->A)->K^2^2) f)`)) THEN
      ASM_SIMP_TAC[o_THM] THEN
      SUBGOAL_THEN
       `(h:B->X) c IN ring_carrier R /\ h d IN ring_carrier R /\
        ring_matrix_trace R ((rb:(A->A)->X^2^2) f) IN ring_carrier R /\
        ring_matrix_det R (rb f) IN ring_carrier R`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[ring_matrix_trace; RING_SUM; RING_MATRIX_DET] THEN
        CONJ_TAC THEN
        MATCH_MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `h:B->X`]
          RING_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_SIMP_TAC[RING_COSET_EQ; MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_equiv] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:(X->bool)^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?C0:X^2^2. ring_matrix R C0 /\ ring_matrix_map (ring_coset R M) C0 = cc`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!y. y IN ring_carrier(quotient_ring R M)
          ==> ?x:X. x IN ring_carrier R /\ ring_coset R M x = y`
    MP_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; MAXIMAL_IMP_RING_IDEAL] THEN
      SET_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `lf:(X->bool)->X` o
        REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
    EXISTS_TAC
     `ring_mat2 (lf((cc:(X->bool)^2^2)$1$1)) (lf(cc$1$2)) (lf(cc$2$1))
                (lf(cc$2$2)):X^2^2` THEN
    UNDISCH_TAC
     `(cc:(X->bool)^2^2) IN
      group_carrier(general_linear_group(quotient_ring R M))` THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_MAP_MAT2] THEN
    REWRITE_TAC[GSYM RING_MAT2_EXPAND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(R,quotient_ring R M) (ring_coset (R:X ring) M)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(C0:X^2^2) IN group_carrier(general_linear_group R)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(cc:(X->bool)^2^2) IN
      group_carrier(general_linear_group(quotient_ring R M))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_matrix_map (ring_coset R M) (C0:X^2^2) = cc`)) THEN
    MP_TAC(ISPECL [`R:X ring`; `quotient_ring (R:X ring) M`;
         `ring_coset (R:X ring) M`; `C0:X^2^2`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT; QUOTIENT_RING_0; MAXIMAL_IMP_RING_IDEAL;
      RING_COSET_EQ_IDEAL; RING_MATRIX_DET] THEN
    UNDISCH_TAC `maximal_ideal R (M:X->bool)` THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM; RING_MATRIX_DET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_inv R (C0:X^2^2)` THEN
  SUBGOAL_THEN
   `ring_matrix_inv R (C0:X^2^2) = group_inv (general_linear_group R) C0 /\
    !x y:X^2^2. ring_matrix_mul R x y = group_mul (general_linear_group R) x y`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
  SUBGOAL_THEN
   `!x:X^2^2. ring_matrix_inv R x = group_inv (general_linear_group R) x`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN
  MAP_EVERY X_GEN_TAC [`g:A->A`; `i:num`; `j:num`; `c:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(rb:(A->A)->X^2^2) g IN group_carrier(general_linear_group R) /\
    ring_matrix_map (rf:K->X->bool) ((rbar:(A->A)->K^2^2) g) IN
    group_carrier(general_linear_group(quotient_ring R M))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `galois_rep_adic (subfield_generated k {},k) I R M
        (rb:(A->A)->X^2^2)` THEN
    UNDISCH_TAC
     `residual_galois_rep (subfield_generated k {},k) I
        (quotient_ring (R:X ring) M)
        (\g. ring_matrix_map (rf:K->X->bool) ((rbar:(A->A)->K^2^2) g))` THEN
    REWRITE_TAC[galois_rep_adic; residual_galois_rep; group_homomorphism;
      SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(general_linear_group R:(X^2^2)group,
                       general_linear_group (quotient_ring R M))
                      (ring_matrix_map (ring_coset (R:X ring) M))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `Y = group_mul (general_linear_group R)
          (group_inv (general_linear_group R) C0)
         (group_mul (general_linear_group R) ((rb:(A->A)->X^2^2) g) C0)` THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_coset R M) (Y:X^2^2) =
    ring_matrix_map (rf:K->X->bool) ((rbar:(A->A)->K^2^2) g)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
         `group_homomorphism(general_linear_group R:(X^2^2)group,
                             general_linear_group (quotient_ring R M))
                            (ring_matrix_map (ring_coset (R:X ring) M))`);
      MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
         `group_homomorphism(general_linear_group R:(X^2^2)group,
                             general_linear_group (quotient_ring R M))
                            (ring_matrix_map (ring_coset (R:X ring) M))`);
      GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `!x y:(X->bool)^2^2.
        ring_matrix_mul (quotient_ring R M) x y =
        group_mul (general_linear_group (quotient_ring (R:X ring) M)) x y /\
        ring_matrix_inv (quotient_ring R M) x =
        group_inv (general_linear_group (quotient_ring R M)) x`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC(GROUP_RULE
       `group_mul G (group_inv G a)
          (group_mul G (group_mul G a (group_mul G y (group_inv G a))) a) =
        y:A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Y:X^2^2) IN group_carrier(general_linear_group R)`
  MP_TAC THENL
   [EXPAND_TAC "Y" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:B->X) c IN ring_carrier R` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`O:B ring`; `R:X ring`; `h:B->X`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:X ring`; `M:X->bool`; `(Y:X^2^2)$i$j`; `(h:B->X) c`]
    RING_COSET_EQ) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:(X->bool)^2^2. m$i$j` o check (fun th ->
      concl th = `ring_matrix_map (ring_coset R M) (Y:X^2^2) =
                  ring_matrix_map (rf:K->X->bool)
                    ((rbar:(A->A)->K^2^2) g)`)) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(pl:B->K) c = ((rbar:(A->A)->K^2^2) g)$i$j`)) THEN
  ASM_SIMP_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The product over the fibre ring. points_fibre_rep rb n g is the matrix of *)
(* the tuples (rb i g)_i, i < n. If the rb i are group homomorphisms into    *)
(* GL_2 of local O-algebras R i, finite over O with local structure maps h   *)
(* i, whose entries are congruent to the images of the lifts of the entries  *)
(* of rbar (residual exactly rbar), the entries lie in the fibre ring        *)
(* (POINTS_FIBRE_RING_STRUCTURE of FLT/fibrering.ml), the determinant        *)
(* is a unit (its residue is that of rbar), and the product is               *)
(* multiplicative since its projections are (PRODUCT_RING_MATRIX_EQ,         *)
(* RING_HOMOMORPHISM_PRODUCT_PROJECTION):                                    *)
(* POINTS_FIBRE_REP_HOMOMORPHISM, with residual rbar and the tuples of       *)
(* traces. It is unramified wherever every rb i is:                          *)
(* POINTS_FIBRE_REP_UNRAMIFIED_AT.                                           *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_RING_MATRIX_EQ = prove
 (`!(k:K->bool) (r:K->A ring) (x:(K->A)^N^M) y.
        ring_matrix (product_ring k r) x /\ ring_matrix (product_ring k r) y /\
        (!i. i IN k
             ==> ring_matrix_map (\z:K->A. z i) x =
                 ring_matrix_map (\z:K->A. z i) y)
        ==> x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; PRODUCT_RING] THEN
  STRIP_TAC THEN REWRITE_TAC[CART_EQ] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC [`k:K->bool`; `\i. ring_carrier((r:K->A ring) i)`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:K` o check (fun th ->
    is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
    is_eq(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\m:A^N^M. m$a$b`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]);;

let points_fibre_rep = new_definition
 `points_fibre_rep (rb:num->C->X^2^2) n =
    \g. (lambda a b. RESTRICTION {i | i < n} (\i. (rb i g)$a$b))
        :(num->X)^2^2`;;

let POINTS_FIBRE_REP_HOMOMORPHISM = prove
 (`!(G:C group) (O:B ring) (kf:K ring) (pl:B->K) (R:num->X ring)
    (h:num->B->X) n (rbar:C->K^2^2) (rb:num->C->X^2^2).
        residue_map (O,kf) pl /\ noetherian_ring O /\
        adically_complete O (ring_kernel (O,kf) pl) /\ ~(n = 0) /\
        group_homomorphism(G,general_linear_group kf) rbar /\
        (!i. i < n
             ==> local_ring (R i) /\ finite_algebra (O,R i) (h i) /\
                 (!c. c IN ring_carrier O /\ ring_unit (R i) (h i c)
                      ==> ring_unit O c) /\
                 group_homomorphism(G,general_linear_group (R i)) (rb i) /\
                 (!g a b c.
                     g IN group_carrier G /\
                     1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2 /\
                     c IN ring_carrier O /\ pl c = (rbar g)$a$b
                     ==> ~ring_unit (R i)
                           (ring_sub (R i) ((rb i g)$a$b) (h i c))))
        ==> group_homomorphism
             (G,general_linear_group (points_fibre_ring O R h n))
             (points_fibre_rep rb n) /\
            (!g. g IN group_carrier G
                 ==> ring_matrix_map (points_fibre_residue O pl R h n)
                       (points_fibre_rep rb n g) = rbar g) /\
            (!g. g IN group_carrier G
                 ==> ring_matrix_trace (points_fibre_ring O R h n)
                       (points_fibre_rep rb n g) =
                     RESTRICTION {i | i < n}
                       (\i. ring_matrix_trace (R i) (rb i g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `kf:K ring`; `pl:B->K`; `R:num->X ring`;
       `h:num->B->X`; `n:num`] POINTS_FIBRE_RING_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `R:num->X ring`; `h:num->B->X`; `n:num`]
    POINTS_FIBRE_RING_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
  ABBREV_TAC `FB = points_fibre_ring O R (h:num->B->X) n` THEN
  ABBREV_TAC `pF = points_fibre_residue O (pl:B->K) R (h:num->B->X) n` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(O,kf) (pl:B->K) /\ field kf /\
    ring_homomorphism(FB,kf) (pF:(num->X)->K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[residue_map; ring_epimorphism; RESIDUE_MAP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier G ==> ring_matrix kf ((rbar:C->K^2^2) g)) /\
    (!i g. i < n /\ g IN group_carrier G
           ==> ring_matrix (R i) ((rb:num->C->X^2^2) i g))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(G,general_linear_group kf) (rbar:C->K^2^2)`;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `group_homomorphism(G,general_linear_group ((R:num->X ring) i))
                          ((rb:num->C->X^2^2) i)`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]] THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
      GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g a b. g IN group_carrier G /\ 1 <= a /\ a <= 2 /\ 1 <= b /\ b <= 2
            ==> RESTRICTION {i | i < n} (\i. ((rb:num->C->X^2^2) i g)$a$b) IN
                ring_carrier FB /\
                (pF:(num->X)->K)
                  (RESTRICTION {i | i < n} (\i. (rb i g)$a$b)) =
                ((rbar:C->K^2^2) g)$a$b`
  (LABEL_TAC "ent") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?c. c IN ring_carrier O /\ (pl:B->K) c = ((rbar:C->K^2^2) g)$a$b`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `residue_map (O,kf) (pl:B->K)` THEN
      REWRITE_TAC[residue_map; ring_epimorphism; EXTENSION; IN_IMAGE] THEN
      SUBGOAL_THEN `((rbar:C->K^2^2) g)$a$b IN ring_carrier kf` MP_TAC THENL
       [ASM_SMT_TAC[ring_matrix; DIMINDEX_2]; MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < n ==> ((rb:num->C->X^2^2) i g)$a$b IN ring_carrier (R i) /\
                    ~ring_unit (R i) (ring_sub (R i) ((rb i g)$a$b)
                                        ((h:num->B->X) i c))`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[ring_matrix; DIMINDEX_2]; ASM_SMT_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM; PRODUCT_RING] THEN
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `c:B` THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      ALL_TAC] THEN
    EXPAND_TAC "pF" THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(pl:B->K) c = ((rbar:C->K^2^2) g)$a$b`)) THEN
    MATCH_MP_TAC POINTS_FIBRE_RESIDUE_WITNESS THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SMT_TAC[finite_algebra];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix FB (points_fibre_rep (rb:num->C->X^2^2) n g) /\
            ring_matrix_map (pF:(num->X)->K) (points_fibre_rep rb n g) =
            (rbar:C->K^2^2) g`
  (LABEL_TAC "mat") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[points_fibre_rep; ring_matrix; CART_EQ; DIMINDEX_2] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA; DIMINDEX_2] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P = product_ring {i | i < n} (R:num->X ring)` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix P (points_fibre_rep (rb:num->C->X^2^2) n g) /\
            !i. i < n
                ==> ring_matrix_map (\x:num->X. x i)
                      (points_fibre_rep rb n g) =
                    rb i g`
  (LABEL_TAC "proj") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "mat" (MP_TAC o CONJUNCT1 o C MATCH_MP
        (ASSUME `(g:C) IN group_carrier G`)) THEN
      REWRITE_TAC[ring_matrix] THEN
      FIRST_ASSUM((fun th ->
          GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) o
        check (fun th -> is_eq(concl th) &&
          lhs(concl th) = `ring_carrier FB:(num->X)->bool`)) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      REPEAT STRIP_TAC THEN
      REWRITE_TAC[points_fibre_rep; CART_EQ; DIMINDEX_2] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA; DIMINDEX_2] THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(FB,P) (\x:num->X. x)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["FB"; "P"] THEN REWRITE_TAC[points_fibre_ring] THEN
    SMT_TAC[RING_MONOMORPHISM_INCLUSION; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n ==> ring_homomorphism(P,(R:num->X ring) i) (\x:num->X. x i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "P" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_PRODUCT_PROJECTION THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g:C` THEN DISCH_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      USE_THEN "mat" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g:C) IN group_carrier G`)) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`FB:(num->X)ring`; `kf:K ring`; `pF:(num->X)->K`;
           `ring_matrix_det FB (points_fibre_rep (rb:num->C->X^2^2) n g)`]
        RESIDUE_MAP_UNIT) THEN
      ASM_REWRITE_TAC[RING_MATRIX_DET] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`FB:(num->X)ring`; `kf:K ring`; `pF:(num->X)->K`;
           `points_fibre_rep (rb:num->C->X^2^2) n g`] RING_MATRIX_DET_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `(rbar:C->K^2^2) g IN group_carrier(general_linear_group kf)`
      MP_TAC THENL
       [UNDISCH_TAC
         `group_homomorphism(G,general_linear_group kf) (rbar:C->K^2^2)` THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      MAP_EVERY X_GEN_TAC [`g1:C`; `g2:C`] THEN STRIP_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      USE_THEN "mat" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g1:C) IN group_carrier G`)) THEN
      USE_THEN "mat" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g2:C) IN group_carrier G`)) THEN
      MP_TAC(ISPECL [`FB:(num->X)ring`; `P:(num->X)ring`; `\x:num->X. x`;
           `points_fibre_rep (rb:num->C->X^2^2) n g1`;
           `points_fibre_rep (rb:num->C->X^2^2) n g2`]
        RING_MATRIX_MAP_MUL) THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAP_ID] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `group_mul G g1 g2 IN group_carrier (G:C group)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC PRODUCT_RING_MATRIX_EQ THEN
      MAP_EVERY EXISTS_TAC [`{i:num | i < n}`; `R:num->X ring`] THEN
      ASM_REWRITE_TAC[RING_MATRIX_MUL; IN_ELIM_THM] THEN
      USE_THEN "proj" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `group_mul G g1 g2 IN group_carrier (G:C group)`)) THEN
      USE_THEN "proj" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g1:C) IN group_carrier G`)) THEN
      USE_THEN "proj" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(g2:C) IN group_carrier G`)) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`P:(num->X)ring`; `(R:num->X ring) i`; `\x:num->X. x i`;
           `points_fibre_rep (rb:num->C->X^2^2) n g1`;
           `points_fibre_rep (rb:num->C->X^2^2) n g2`]
        RING_MATRIX_MAP_MUL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      SUBGOAL_THEN
       `group_homomorphism(G,general_linear_group ((R:num->X ring) i))
                          ((rb:num->C->X^2^2) i)`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[]];
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "mat" (MP_TAC o CONJUNCT2 o C MATCH_MP
      (ASSUME `(g:C) IN group_carrier G`)) THEN
    REWRITE_TAC[];
    X_GEN_TAC `g:C` THEN DISCH_TAC THEN
    USE_THEN "mat" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(g:C) IN group_carrier G`)) THEN
    USE_THEN "proj" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(g:C) IN group_carrier G`)) THEN
    MP_TAC(ISPECL [`FB:(num->X)ring`; `P:(num->X)ring`; `\x:num->X. x`;
         `points_fibre_rep (rb:num->C->X^2^2) n g`]
      RING_MATRIX_TRACE_MAP) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAP_ID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`{i:num | i < n}`; `\i. ring_carrier((R:num->X ring) i)`] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "P" THEN
      REWRITE_TAC[GSYM PRODUCT_RING; ring_matrix_trace; RING_SUM];
      REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; ring_matrix_trace;
                  RING_SUM];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`P:(num->X)ring`; `(R:num->X ring) i`; `\x:num->X. x i`;
           `points_fibre_rep (rb:num->C->X^2^2) n g`]
        RING_MATRIX_TRACE_MAP) THEN
      ASM_SIMP_TAC[]]]);;

let POINTS_FIBRE_REP_UNRAMIFIED_AT = prove
 (`!(k:A ring) (l:B ring) (f:A->B) (O:C ring) (R:num->X ring) (h:num->C->X) n
    (rb:num->(B->B)->X^2^2) q.
        (!i. i < n ==> local_ring (R i) /\ ring_homomorphism(O,R i) (h i)) /\
        (!i. i < n
             ==> galois_rep_unramified_at (k,l) f
                   (general_linear_group (R i)) (rb i) q)
        ==> galois_rep_unramified_at (k,l) f
              (general_linear_group (points_fibre_ring O R h n))
              (points_fibre_rep rb n) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:C ring`; `R:num->X ring`; `h:num->C->X`; `n:num`]
    POINTS_FIBRE_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < n ==> (rb:num->(B->B)->X^2^2) i g = ring_matrix_1 (R i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `galois_rep_unramified_at:(A ring#B ring)->(A->B)->
             (X^2^2)group->((B->B)->X^2^2)->num->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[points_fibre_rep; ring_matrix_1; CART_EQ; DIMINDEX_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  REWRITE_TAC[PRODUCT_RING] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ring_matrix_1; LAMBDA_BETA; DIMINDEX_2]);;
