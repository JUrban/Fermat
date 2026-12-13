(* ========================================================================= *)
(* Boston-Lenstra-Ribet embedding. Let k be a field with                     *)
(* 2 <> 0, rho a 2-dimensional matrix representation of a group G over k     *)
(* that is irreducible (no rho-stable submodule of k^2 except 0 and k^2) and *)
(* odd (rho c has square 1 and determinant -1 for some c in G), and (V,sm) a *)
(* nonzero k[G]-module on which every g satisfies the characteristic         *)
(* polynomial identity of rho g. Then k^2 embeds into V as a k[G]-module     *)
(* (EXISTS_EMBEDDING_OF_IRREDUCIBLE_OF_ODD). Route: conjugate rho to         *)
(* rho c = diag(1,-1) with nonzero off-diagonal entries at some s1, s2       *)
(* (BLR_IRREDUCIBLE_CONJ_OFFDIAGONAL, by the adapted basis                   *)
(* GL2_INVOLUTION_ADAPTED_BASIS_OF_NO_EIGENVECTOR), then apply the diagonal  *)
(* case BLR_EMBEDDING_OF_DIAGONAL_INVOLUTION of FLT/blrdiagonal.ml.          *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; prioritize_real at the end and the interface is          *)
(* restored as the last line.                                                *)
(* ========================================================================= *)

let blrembedding_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Library/matrix_groups.ml";;
needs "Library/group_cohomology.ml";;
needs "FLT/blrdiagonal.ml";;
type_invention_error := true;;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An involution c of determinant -1 in GL_2(f) (2 <> 0) together with a     *)
(* group with no common eigenvector: some p in GL_2 makes p^-1 rho(c) p =    *)
(* diag(1,-1) while p^-1 rho(s1) p and p^-1 rho(s2) p have nonzero           *)
(* (2,1) and (1,2) entries. Copy of the local gl2os_basis of                 *)
(* FLT/gl2oddspan.ml with its helper lemmas.                                 *)
(* ------------------------------------------------------------------------- *)

let GL2_INVOLUTION_ADAPTED_BASIS_OF_NO_EIGENVECTOR =
  let gl2os_eigvec = prove
   (`!(f:A ring) (c:A^2^2) (e:A).
          field f /\ ~(ring_of_num f 2 = ring_0 f) /\ ring_matrix f c /\
          ring_matrix_mul f c c = ring_matrix_1 f /\
          ring_matrix_det f c = ring_neg f (ring_1 f) /\
          e IN ring_carrier f /\ ring_mul f e e = ring_1 f
          ==> ?v:A^2. ring_vector f v /\ ~(v = lambda i. ring_0 f) /\
                      ring_matrix_vector_mul f c v =
                      lambda i. ring_mul f e (v$i)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_EQ_0]) THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A^2^2`] RING_MATRIX_DET) THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(c:A^2^2)$1$1 IN ring_carrier f /\ c$1$2 IN ring_carrier f /\
      c$2$1 IN ring_carrier f /\ c$2$2 IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix (f:A ring) (c:A^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `c:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `ring_matrix_mul f (c:A^2^2) c = ring_matrix_1 f` THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun t -> MP_TAC(AP_TERM t th))
     [`\m:A^2^2. m$1$1`; `\m:A^2^2. m$1$2`; `\m:A^2^2. m$2$1`;
      `\m:A^2^2. m$2$2`]) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2; ring_matrix_1; LAMBDA_BETA; DIMINDEX_2;
                 ARITH] THEN
    REPEAT DISCH_TAC THEN
    ASM_CASES_TAC
     `ring_add f ((c:A^2^2)$1$1) e = ring_0 f /\ c$2$1 = ring_0 f` THENL
     [EXISTS_TAC
       `(lambda i. if i = 1 then (c:A^2^2)$1$2
                   else ring_add f (c$2$2) e):A^2`;
      EXISTS_TAC
       `(lambda i. if i = 1 then ring_add f ((c:A^2^2)$1$1) e
                   else c$2$1):A^2`] THEN
    REWRITE_TAC[ring_vector; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH;
                 RING_MATRIX_VECTOR_MUL_COMPONENT; RING_SUM_1_2; RING_MUL;
                 RING_ADD; RING_0; RING_1] THEN
    REPEAT CONJ_TAC THEN (FIELD_TAC ORELSE ASM_MESON_TAC[])) in
  let gl2os_basisdet = prove
   (`!(f:A ring) (v:A^2) (w:A^2).
          field f /\ ring_vector f v /\ ring_vector f w /\
          ~(v = lambda i. ring_0 f) /\
          (!c. c IN ring_carrier f ==> ~(w = lambda i. ring_mul f c (v$i)))
          ==> ring_matrix f ((lambda i j. if j = 1 then v$i else w$i):A^2^2) /\
              ring_unit f
               (ring_matrix_det f
                 ((lambda i j. if j = 1 then v$i else w$i):A^2^2))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(v:A^2)$1 IN ring_carrier f /\ v$2 IN ring_carrier f /\
      (w:A^2)$1 IN ring_carrier f /\ w$2 IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_vector (f:A ring) (v:A^2)` THEN
      UNDISCH_TAC `ring_vector (f:A ring) (w:A^2)` THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix f ((lambda i j. if j = 1 then (v:A^2)$i else
       (w:A^2)$i):A^2^2)`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL
     [`f:A ring`;
      `(lambda i j. if j = 1 then (v:A^2)$i else (w:A^2)$i):A^2^2`]
     RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((v:A^2)$1 = ring_0 f /\ v$2 = ring_0 f)` ASSUME_TAC THENL
     [UNDISCH_TAC `~((v:A^2) = lambda i. ring_0 f)` THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH];
      ALL_TAC] THEN
    ASM_CASES_TAC `(v:A^2)$1 = ring_0 f` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_div f ((w:A^2)$2) ((v:A^2)$2)`);
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_div f ((w:A^2)$1) ((v:A^2)$1)`)] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH] THEN
    TRY(MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> F`)) THEN
    REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
     (fun th -> let c = concl th in
                is_forall c ||
                can (find_term (fun t -> is_eq t &&
                                         not(type_of(lhand t) = `:A`))) c)))
                                           THEN
    REPEAT CONJ_TAC THEN FIELD_TAC) in
  let gl2os_notmul = prove
   (`!(f:A ring) (b:A^2^2) (v:A^2) (w:A^2).
          field f /\ ~(ring_of_num f 2 = ring_0 f) /\ ring_matrix f b /\
          ring_vector f v /\ ring_vector f w /\ ~(w = lambda i. ring_0 f) /\
          ring_matrix_vector_mul f b v = (lambda i. ring_mul f (ring_1 f)
            (v$i)) /\
          ring_matrix_vector_mul f b w =
          (lambda i. ring_mul f (ring_neg f (ring_1 f)) (w$i))
          ==> !e. e IN ring_carrier f ==> ~(w = lambda i. ring_mul f e (v$i))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `e:A` THEN REPEAT DISCH_TAC
      THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_NUM_EQ_0]) THEN
    MP_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]
     (ASSUME `ring_vector (f:A ring) (v:A^2)`)) THEN
    MP_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]
     (ASSUME `ring_vector (f:A ring) (w:A^2)`)) THEN
    MP_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]
     (ASSUME `ring_matrix (f:A ring) (b:A^2^2)`)) THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~((w:A^2) = lambda i. ring_0 f)` THEN REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                        type_of(lhs(concl th)) = `:A^2`))) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH;
      RING_MATRIX_VECTOR_MUL_COMPONENT;
                 RING_SUM_1_2; RING_MUL] THEN
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(fun th -> let t = concl th in
      if is_neg t || t = `field (f:A ring)` ||
         (is_eq t && type_of(lhs t) = `:A`) ||
         (try fst(dest_const(fst(strip_comb t))) = "IN" with Failure _ -> false)
      then th else TRUTH) THEN
    FIELD_TAC) in
  let gl2os_offdiag = prove
   (`!(f:A ring) (p:A^2^2) (q:A^2^2) (b:A^2^2) (v:A^2) (w:A^2).
          field f /\ ring_matrix f p /\ ring_matrix f q /\ ring_matrix f b /\
          ring_vector f v /\ ring_vector f w /\
          ring_matrix_mul f p q = ring_matrix_1 f /\
          p$1$1 = v$1 /\ p$2$1 = v$2 /\ p$1$2 = w$1 /\ p$2$2 = w$2
          ==> ((ring_matrix_mul f q (ring_matrix_mul f b p))$2$1 = ring_0 f
               ==> ring_matrix_vector_mul f b v =
                   lambda i. ring_mul f
                     ((ring_matrix_mul f q (ring_matrix_mul f b p))$1$1)
                       (v$i)) /\
              ((ring_matrix_mul f q (ring_matrix_mul f b p))$1$2 = ring_0 f
               ==> ring_matrix_vector_mul f b w =
                   lambda i. ring_mul f
                     ((ring_matrix_mul f q (ring_matrix_mul f b p))$2$2)
                       (w$i))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC `(a:A^2^2) = ring_matrix_mul f (q:A^2^2) (ring_matrix_mul f
      (b:A^2^2) (p:A^2^2))` THEN
    SUBGOAL_THEN `ring_matrix f (a:A^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN REWRITE_TAC[RING_MATRIX_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A^2^2. ring_matrix f z
                ==> z$1$1 IN ring_carrier f /\ z$1$2 IN ring_carrier f /\
                    z$2$1 IN ring_carrier f /\ z$2$2 IN ring_carrier f`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul f (p:A^2^2) (a:A^2^2) = ring_matrix_mul f
      (b:A^2^2) p` MP_TAC THENL
     [EXPAND_TAC "a" THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_MUL_LID];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun t -> MP_TAC(AP_TERM t th))
     [`\m:A^2^2. m$1$1`; `\m:A^2^2. m$1$2`; `\m:A^2^2. m$2$1`;
      `\m:A^2^2. m$2$2`]) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
    MAP_EVERY (fun t -> FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th t) THEN
                        ASSUME_TAC th) THEN STRIP_TAC)
     [ASSUME `ring_matrix f (p:A^2^2)`; ASSUME `ring_matrix f (b:A^2^2)`;
      ASSUME `ring_matrix f (a:A^2^2)`] THEN
    MP_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]
     (ASSUME `ring_vector (f:A ring) (v:A^2)`)) THEN
    MP_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]
     (ASSUME `ring_vector (f:A ring) (w:A^2)`)) THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MATRIX_VECTOR_MUL_COMPONENT]
      THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(fun th -> let t = concl th in
      if is_neg t || t = `field (f:A ring)` ||
         (is_eq t && type_of(lhs t) = `:A`) ||
         (try fst(dest_const(fst(strip_comb t))) = "IN" with Failure _ -> false)
      then th else TRUTH) THEN
    FIELD_TAC) in
  let gl2os_diag = prove
   (`!(f:A ring) (b:A^2^2) (p:A^2^2) (q:A^2^2) (v:A^2) (w:A^2).
          field f /\ ring_matrix f b /\ ring_matrix f p /\ ring_matrix f q /\
          ring_vector f v /\ ring_vector f w /\
          ring_matrix_mul f q p = ring_matrix_1 f /\
          p$1$1 = v$1 /\ p$2$1 = v$2 /\ p$1$2 = w$1 /\ p$2$2 = w$2 /\
          ring_matrix_vector_mul f b v = (lambda i. ring_mul f (ring_1 f)
            (v$i)) /\
          ring_matrix_vector_mul f b w =
          (lambda i. ring_mul f (ring_neg f (ring_1 f)) (w$i))
          ==> ring_matrix_mul f q (ring_matrix_mul f b p) =
              (lambda i j. if i = j
                           then (if i = 1 then ring_1 f else ring_neg f
                             (ring_1 f))
                           else ring_0 f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `(d:A^2^2) = lambda i j. if i = j
                              then (if i = 1 then ring_1 f else ring_neg f
                                (ring_1 f))
                              else ring_0 f` THEN
    SUBGOAL_THEN
     `ring_matrix f (d:A^2^2) /\ d$1$1 = ring_1 f /\ d$1$2 = ring_0 f /\
      d$2$1 = ring_0 f /\ d$2$2 = ring_neg f (ring_1 f)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_1; RING_NEG; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_mul f (b:A^2^2) (p:A^2^2) = ring_matrix_mul f p
      (d:A^2^2)`
    SUBST1_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL_LID]] THEN
    MP_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]
     (ASSUME `ring_vector (f:A ring) (v:A^2)`)) THEN
    MP_TAC(REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_1_2]
     (ASSUME `ring_vector (f:A ring) (w:A^2)`)) THEN
    MP_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]
     (ASSUME `ring_matrix (f:A ring) (b:A^2^2)`)) THEN
    MP_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]
     (ASSUME `ring_matrix (f:A ring) (p:A^2^2)`)) THEN
    MP_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]
     (ASSUME `ring_matrix (f:A ring) (d:A^2^2)`)) THEN
    REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
                                        type_of(lhs(concl th)) = `:A^2`))) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH;
      RING_MATRIX_VECTOR_MUL_COMPONENT;
                 RING_SUM_1_2; RING_MUL; RING_MATRIX_MUL_2] THEN
    REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(fun th -> let t = concl th in
      if is_neg t || t = `field (f:A ring)` ||
         (is_eq t && type_of(lhs t) = `:A`) ||
         (try fst(dest_const(fst(strip_comb t))) = "IN" with Failure _ -> false)
      then th else TRUTH) THEN
    FIELD_TAC) in
  prove
   (`!(G:B group) (f:A ring) (rho:B->A^2^2) (c:B).
          field f /\ ~(ring_of_num f 2 = ring_0 f) /\
          group_homomorphism(G,general_linear_group f) rho /\ c IN
            group_carrier G /\
          ring_matrix_mul f (rho c) (rho c) = ring_matrix_1 f /\
          ring_matrix_det f (rho c) = ring_neg f (ring_1 f) /\
          (!v:A^2. ring_vector f v /\ ~(v = lambda i. ring_0 f)
                   ==> ?s. s IN group_carrier G /\
                           !e. e IN ring_carrier f
                               ==> ~(ring_matrix_vector_mul f (rho s) v =
                                     lambda i. ring_mul f e (v$i)))
          ==> ?(p:A^2^2) (s1:B) (s2:B).
                p IN group_carrier(general_linear_group f) /\
                s1 IN group_carrier G /\ s2 IN group_carrier G /\
                ring_matrix_mul f (ring_matrix_inv f p) (ring_matrix_mul f
                  (rho c) p) =
                (lambda i j. if i = j
                             then (if i = 1 then ring_1 f else ring_neg f
                               (ring_1 f))
                             else ring_0 f) /\
                ~((ring_matrix_mul f (ring_matrix_inv f p)
                     (ring_matrix_mul f (rho s1) p))$2$1 = ring_0 f) /\
                ~((ring_matrix_mul f (ring_matrix_inv f p)
                     (ring_matrix_mul f (rho s2) p))$1$2 = ring_0 f)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:B. x IN group_carrier G ==> ring_matrix f ((rho:B->A^2^2)
      x)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM]
        THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix f ((rho:B->A^2^2) c)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A ring`; `(rho:B->A^2^2) c`; `ring_1 f:A`] gl2os_eigvec)
      THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; RING_MUL_LID]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `(rho:B->A^2^2) c`; `ring_neg f (ring_1 f):A`]
      gl2os_eigvec) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_1; RING_NEG; RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG;
                   RING_MUL_LID];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`f:A ring`; `(rho:B->A^2^2) c`; `v:A^2`; `w:A^2`]
      gl2os_notmul) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`f:A ring`; `v:A^2`; `w:A^2`] gl2os_basisdet) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `(p:A^2^2) = lambda i j. if j = 1 then (v:A^2)$i else
      (w:A^2)$i` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(p:A^2^2)$1$1 = (v:A^2)$1 /\ p$2$1 = v$2 /\ p$1$2 = (w:A^2)$1 /\ p$2$2 =
       w$2`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]; ALL_TAC]
       THEN
    SUBGOAL_THEN `(p:A^2^2) IN group_carrier(general_linear_group f)`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix f (ring_matrix_inv f (p:A^2^2)) /\
      ring_matrix_mul f p (ring_matrix_inv f p) = ring_matrix_1 f /\
      ring_matrix_mul f (ring_matrix_inv f p) p = ring_matrix_1 f`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group (f:A ring):(A^2^2)group`; `p:A^2^2`]
        GROUP_INV) THEN
      MP_TAC(ISPECL [`general_linear_group (f:A ring):(A^2^2)group`; `p:A^2^2`]
        GROUP_MUL_RINV) THEN
      MP_TAC(ISPECL [`general_linear_group (f:A ring):(A^2^2)group`; `p:A^2^2`]
        GROUP_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `v:A^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:A^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s2:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:A^2^2` THEN EXISTS_TAC `s1:B` THEN EXISTS_TAC `s2:B` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC gl2os_diag THEN
      EXISTS_TAC `v:A^2` THEN EXISTS_TAC `w:A^2` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `p:A^2^2`; `ring_matrix_inv f (p:A^2^2)`;
                     `(rho:B->A^2^2) s1`; `v:A^2`; `w:A^2`] gl2os_offdiag) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `(ring_matrix_mul f (ring_matrix_inv f p)
          (ring_matrix_mul f ((rho:B->A^2^2) s1) (p:A^2^2)))$1$1` o
       check (free_in `s1:B` o concl));
      MP_TAC(ISPECL [`f:A ring`; `p:A^2^2`; `ring_matrix_inv f (p:A^2^2)`;
                     `(rho:B->A^2^2) s2`; `v:A^2`; `w:A^2`] gl2os_offdiag) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `(ring_matrix_mul f (ring_matrix_inv f p)
          (ring_matrix_mul f ((rho:B->A^2^2) s2) (p:A^2^2)))$2$2` o
       check (free_in `s2:B` o concl))] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]
     (ISPECL [`f:A ring`; `ring_matrix_inv f (p:A^2^2)`;
              `ring_matrix_mul f ((rho:B->A^2^2) s1) (p:A^2^2)`]
                RING_MATRIX_MUL)) THEN
    MP_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]
     (ISPECL [`f:A ring`; `ring_matrix_inv f (p:A^2^2)`;
              `ring_matrix_mul f ((rho:B->A^2^2) s2) (p:A^2^2)`]
                RING_MATRIX_MUL)) THEN
    SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Irreducible and odd: rho is a homomorphism into GL_2(k) with no common    *)
(* eigenvector, so it can be conjugated to the diagonal form.                *)
(* ------------------------------------------------------------------------- *)

let BLR_IRREDUCIBLE_CONJ_OFFDIAGONAL = prove
 (`!(k:A ring) (G:K group) (rho:K->A^2^2) c.
     field k /\ ~(ring_of_num k 2 = ring_0 k) /\
     (!g. g IN group_carrier G ==> ring_matrix k (rho g)) /\
     (!s t. s IN group_carrier G /\ t IN group_carrier G
            ==> rho(group_mul G s t) = ring_matrix_mul k (rho s) (rho t)) /\
     (!W. submodule k (ring_vector_module k:(A^2)group#(A->A^2->A^2)) W /\
          (!g x. g IN group_carrier G /\ x IN W
                 ==> ring_matrix_vector_mul k (rho g) x IN W)
          ==> W = {group_id(FST(ring_vector_module k:
                                (A^2)group#(A->A^2->A^2)))} \/
              W = group_carrier(FST(ring_vector_module k:
                                (A^2)group#(A->A^2->A^2)))) /\
     c IN group_carrier G /\
     ring_matrix_mul k (rho c) (rho c) = ring_matrix_1 k /\
     ring_matrix_det k (rho c) = ring_neg k (ring_1 k)
     ==> ?(p:A^2^2) s1 s2.
           p IN group_carrier(general_linear_group k) /\
           s1 IN group_carrier G /\ s2 IN group_carrier G /\
           ring_matrix_mul k (ring_matrix_inv k p)
             (ring_matrix_mul k (rho c) p) =
           (lambda i j. if i = j
                        then (if i = 1 then ring_1 k
                              else ring_neg k (ring_1 k))
                        else ring_0 k) /\
           ~((ring_matrix_mul k (ring_matrix_inv k p)
                (ring_matrix_mul k (rho s1) p))$2$1 = ring_0 k) /\
           ~((ring_matrix_mul k (ring_matrix_inv k p)
                (ring_matrix_mul k (rho s2) p))$1$2 = ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let fk,th = CONJ_PAIR th in let two,th = CONJ_PAIR th in
    let mat,th = CONJ_PAIR th in let mul,th = CONJ_PAIR th in
    let irr,th = CONJ_PAIR th in let cG,th = CONJ_PAIR th in
    let cc,cdet = CONJ_PAIR th in
    let gid = ISPEC `G:K group` GROUP_ID in
    let mc = MP (SPEC `c:K` mat) cG
    and m1 = MP (SPEC `group_id G:K` mat) gid in
    let th2 = REWRITE_RULE [MATCH_MP GROUP_MUL_RID cG]
                (MP (SPECL [`c:K`; `group_id G:K`] mul) (CONJ cG gid)) in
    let asc = MATCH_MP RING_MATRIX_MUL_ASSOC (CONJ mc (CONJ mc m1)) in
    let rho1 = SYM(REWRITE_RULE[MATCH_MP RING_MATRIX_MUL_LID m1]
                 (REWRITE_RULE[cc] (REWRITE_RULE[SYM th2] asc))) in
    MAP_EVERY ASSUME_TAC [fk; two; mat; cG; cc; cdet] THEN
    MATCH_MP_TAC GL2_INVOLUTION_ADAPTED_BASIS_OF_NO_EIGENVECTOR THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP; SUBSET;
                  FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC mul] THEN
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN `group_inv G (g:K) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
      EXISTS_TAC `ring_matrix_det k ((rho:K->A^2^2)(group_inv G g))` THEN
      REWRITE_TAC[RING_MATRIX_DET] THEN
      (let gG = ASSUME `(g:K) IN group_carrier G`
       and iG = ASSUME `group_inv G (g:K) IN group_carrier G` in
      MP_TAC(MP (SPECL [`g:K`; `group_inv G (g:K)`] mul) (CONJ gG iG)) THEN
      REWRITE_TAC[MATCH_MP GROUP_MUL_RINV gG; rho1] THEN
      DISCH_THEN(MP_TAC o AP_TERM `ring_matrix_det (k:A ring):A^2^2->A`) THEN
      SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_DET_1; MP (SPEC `g:K` mat) gG;
               MP (SPEC `group_inv G (g:K)` mat) iG] THEN
      MESON_TAC[]);
      ALL_TAC] THEN
    X_GEN_TAC `v:A^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier k /\ v$2 IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_vector k (v:A^2)` THEN
      REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "eig" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    MP_TAC(SPEC `{x:A^2 | ?a. a IN ring_carrier k /\
                    x = lambda i. ring_mul k a ((v:A^2)$i)}` irr) THEN
    REWRITE_TAC[ring_vector_module; submodule; subgroup_of; RING_VECTOR_GROUP;
                SUBSET; IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ ~c /\ ~d ==> ~(a /\ b ==> c \/ d)`) THEN
    REPEAT CONJ_TAC THENL
     [(* W in the carrier *)
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA] THEN
      ASM_SIMP_TAC[RING_MUL; DIMINDEX_2; FORALL_1_2];
      (* 0 in W *)
      EXISTS_TAC `ring_0 k:A` THEN
      ASM_SIMP_TAC[RING_0; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
                   ARITH; RING_MUL_LZERO];
      (* inverses *)
      REPEAT STRIP_TAC THEN EXISTS_TAC `ring_neg k a:A` THEN
      ASM_SIMP_TAC[RING_NEG; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
                   ARITH; RING_MUL_LNEG; BETA_THM];
      (* sums *)
      REPEAT STRIP_TAC THEN EXISTS_TAC `ring_add k a a':A` THEN
      ASM_SIMP_TAC[RING_ADD; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
                   ARITH; RING_ADD_RDISTRIB; BETA_THM];
      (* scalars *)
      REPEAT STRIP_TAC THEN EXISTS_TAC `ring_mul k a a':A` THEN
      ASM_SIMP_TAC[RING_MUL; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
                   ARITH; RING_MUL_ASSOC; BETA_THM];
      (* stability *)
      REPEAT STRIP_TAC THEN
      USE_THEN "eig" (MP_TAC o SPEC `g:K`) THEN
      REWRITE_TAC[ASSUME `(g:K) IN group_carrier G`;
                  ASSUME `(x:A^2) = (lambda i. ring_mul k a ((v:A^2)$i))`;
                  NOT_FORALL_THM; NOT_IMP; NOT_CLAUSES] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul k a e:A` THEN
      MP_TAC(ISPECL [`k:A ring`; `(rho:K->A^2^2) g`]
        MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL) THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[ring_vector_module; module_homomorphism; RING_VECTOR_GROUP;
                  IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPECL [`a:A`; `v:A^2`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
                   ARITH; RING_MUL_ASSOC];
      (* W is not zero *)
      DISCH_THEN(MP_TAC o SPEC `v:A^2` o
                 REWRITE_RULE[EXTENSION; IN_SING; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_1 k:A` THEN
      ASM_SIMP_TAC[RING_1; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
                   ARITH; RING_MUL_LID];
      (* W is not everything *)
      DISCH_THEN(fun th ->
        let th' = REWRITE_RULE[EXTENSION; IN_ELIM_THM] th in
        MP_TAC(SPEC `(lambda i. if i = 1 then ring_1 k else ring_0 k):A^2`
                 th') THEN
        MP_TAC(SPEC `(lambda i. if i = 1 then ring_0 k else ring_1 k):A^2`
                 th')) THEN
      SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
               ARITH; RING_0; RING_1] THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN
      X_GEN_TAC `b:A` THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
      MP_TAC(ISPECL [`k:A ring`; `a:A`; `(v:A^2)$1`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THENL
       [UNDISCH_TAC `ring_mul k a ((v:A^2)$2) = ring_1 k` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO];
        UNDISCH_TAC `ring_mul k b ((v:A^2)$1) = ring_1 k` THEN
        ASM_SIMP_TAC[RING_MUL_RZERO]] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL]]));;

(* ------------------------------------------------------------------------- *)
(* k a field with 2 <> 0, rho: G -> 2x2 matrices over k multiplicative,      *)
(* irreducible on k^2 and odd at c (rho c of square 1, determinant -1),      *)
(* (V,sm) a nonzero k-module with a G-action act (group_module) on which     *)
(* act g satisfies its characteristic polynomial for rho g. Then there is    *)
(* an injective k-module homomorphism phi from k^2 to V with                 *)
(* phi(rho g x) = act g (phi x).                                             *)
(* ------------------------------------------------------------------------- *)

let EXISTS_EMBEDDING_OF_IRREDUCIBLE_OF_ODD = prove
 (`!(k:A ring) (G:K group) (V:B group) (sm:A->B->B) (act:K->B->B)
    (rho:K->A^2^2) c.
     field k /\ group_module k G (V,sm) act /\
     (!g. g IN group_carrier G ==> ring_matrix k (rho g)) /\
     (!s t. s IN group_carrier G /\ t IN group_carrier G
            ==> rho(group_mul G s t) = ring_matrix_mul k (rho s) (rho t)) /\
     (!g w. g IN group_carrier G /\ w IN group_carrier V
            ==> group_mul V (act g (act g w))
                            (sm (ring_matrix_det k (rho g)) w) =
                sm (ring_matrix_trace k (rho g)) (act g w)) /\
     (!W. submodule k (ring_vector_module k:(A^2)group#(A->A^2->A^2)) W /\
          (!g x. g IN group_carrier G /\ x IN W
                 ==> ring_matrix_vector_mul k (rho g) x IN W)
          ==> W = {group_id(FST(ring_vector_module k:
                                (A^2)group#(A->A^2->A^2)))} \/
              W = group_carrier(FST(ring_vector_module k:
                                (A^2)group#(A->A^2->A^2)))) /\
     c IN group_carrier G /\
     ring_matrix_mul k (rho c) (rho c) = ring_matrix_1 k /\
     ring_matrix_det k (rho c) = ring_neg k (ring_1 k) /\
     ~(ring_of_num k 2 = ring_0 k) /\
     (?v. v IN group_carrier V /\ ~(v = group_id V))
     ==> ?phi. module_homomorphism k
                 ((ring_vector_module k:(A^2)group#(A->A^2->A^2)),(V,sm)) phi /\
               (!x y. ring_vector k x /\ ring_vector k y /\ phi x = phi y
                      ==> x = y) /\
               (!g x. g IN group_carrier G /\ ring_vector k x
                      ==> phi(ring_matrix_vector_mul k (rho g) x) =
                          act g (phi x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `rho:K->A^2^2`; `c:K`]
    BLR_IRREDUCIBLE_CONJ_OFFDIAGONAL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A^2^2` (X_CHOOSE_THEN `s1:K`
    (X_CHOOSE_THEN `s2:K` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_matrix k (p:A^2^2) /\ ring_unit k (ring_matrix_det k p) /\
    ring_matrix k (ring_matrix_inv k p) /\
    ring_unit k (ring_matrix_det k (ring_matrix_inv k p)) /\
    ring_matrix_inv k (ring_matrix_inv k p) = p /\
    ring_matrix_mul k p (ring_matrix_inv k p) = ring_matrix_1 k /\
    ring_matrix_mul k (ring_matrix_inv k p) p = ring_matrix_1 k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `p:A^2^2`] GROUP_INV) THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `p:A^2^2`] GROUP_INV_INV) THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `p:A^2^2`] GROUP_MUL_RINV) THEN
    MP_TAC(ISPECL [`general_linear_group (k:A ring):(A^2^2)group`;
                   `p:A^2^2`] GROUP_MUL_LINV) THEN
    UNDISCH_TAC `(p:A^2^2) IN group_carrier(general_linear_group k)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X:A^2^2. ring_matrix k X
        ==> ring_matrix_mul k (p:A^2^2) (ring_matrix_mul k
              (ring_matrix_inv k p) X) = X`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ring_vector k x
        ==> ring_matrix_vector_mul k (p:A^2^2) (ring_matrix_vector_mul k
              (ring_matrix_inv k p) x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_VECTOR_MUL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN group_carrier G /\ t IN group_carrier G
          ==> ring_matrix_mul k (ring_matrix_inv k p)
                (ring_matrix_mul k ((rho:K->A^2^2)(group_mul G s t)) p) =
              ring_matrix_mul k
                (ring_matrix_mul k (ring_matrix_inv k p)
                   (ring_matrix_mul k (rho s) (p:A^2^2)))
                (ring_matrix_mul k (ring_matrix_inv k p)
                   (ring_matrix_mul k (rho t) p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_det k (ring_matrix_mul k (ring_matrix_inv k p)
              (ring_matrix_mul k ((rho:K->A^2^2) g) (p:A^2^2))) =
            ring_matrix_det k (rho g) /\
            ring_matrix_trace k (ring_matrix_mul k (ring_matrix_inv k p)
              (ring_matrix_mul k (rho g) p)) =
            ring_matrix_trace k (rho g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_matrix_inv k (p:A^2^2)`;
                     `(rho:K->A^2^2) g`] RING_MATRIX_DET_CONJUGATE);
      MP_TAC(ISPECL [`k:A ring`; `ring_matrix_inv k (p:A^2^2)`;
                     `(rho:K->A^2^2) g`] RING_MATRIX_TRACE_CONJUGATE)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `V:B group`; `sm:A->B->B`;
                 `act:K->B->B`;
                 `\g:K. ring_matrix_mul k (ring_matrix_inv k p)
                          (ring_matrix_mul k ((rho:K->A^2^2) g) (p:A^2^2))`;
                 `c:K`; `s2:K`; `s1:K`]
    BLR_EMBEDDING_OF_DIAGONAL_INVOLUTION) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL] THEN CONJ_TAC THENL
     [REWRITE_TAC[ring_mat2] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `emb:A^2->B` (CONJUNCTS_THEN2 (LABEL_TAC "hom")
    (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "eqv")))) THEN
  EXISTS_TAC
   `(emb:A^2->B) o ring_matrix_vector_mul k (ring_matrix_inv k p)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_vector_module k:(A^2)group#(A->A^2->A^2)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL];
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul k (ring_matrix_inv k p) x =
      ring_matrix_vector_mul k (ring_matrix_inv k (p:A^2^2)) (y:A^2)`
    MP_TAC THENL
     [USE_THEN "inj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
      DISCH_THEN(MP_TAC o AP_TERM `ring_matrix_vector_mul k (p:A^2^2)`) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_vector_mul k (ring_matrix_inv k p)
        (ring_matrix_vector_mul k ((rho:K->A^2^2) g) x) =
      ring_matrix_vector_mul k (ring_matrix_mul k (ring_matrix_inv k p)
        (ring_matrix_mul k (rho g) (p:A^2^2)))
        (ring_matrix_vector_mul k (ring_matrix_inv k p) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_MUL;
                   RING_MATRIX_INV; RING_VECTOR_MATRIX_VECTOR_MUL];
      USE_THEN "eqv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL]]]);;

prioritize_real();;

the_interface := blrembedding_saved_interface;;
