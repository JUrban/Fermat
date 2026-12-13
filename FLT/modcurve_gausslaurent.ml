(* ========================================================================= *)
(* Gauss extension of a discrete valuation to Laurent series.                *)
(* Let k be a field and w a valuation subring of k that is a DVR, with mx    *)
(* the nonunits of w. Let L2 be the Laurent series f in k((t)) with f * y =  *)
(* x for power series x, y over w (all coefficients in w), y <> 0, and W2    *)
(* the f in L2 with such x, y where some coefficient of y is not in mx.      *)
(* LAURENT_GAUSS_SUBFIELD_VALUATION_SUBRING: L2 is a subfield of k((t)), W2  *)
(* is a valuation subring of L2, and the nonunits of W2 are the f in L2 with *)
(* such x, y where moreover every coefficient of x is in mx. Proof (helper   *)
(* lemmas as local lets): a non-zero series over the DVR w is a constant     *)
(* times a primitive one (gl_dom), the Gauss lemma for primitive series      *)
(* (gl_rmul), closure of L2 and W2 (gl_sub, gl_wsub), the valuation property *)
(* by scaling with constants (gl_scl, gl_wscl, gl_vsym, gl_wval, gl_val) and *)
(* the nonunits (gl_nu1, gl_nu2).                                            *)
(* ========================================================================= *)

needs "FLT/laurentfield.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_struct.ml";;

(* ------------------------------------------------------------------------- *)
(* The Gauss valuation subring of the Laurent series over a DVR: gl_dom,     *)
(* gl_cmul, gl_mx and gl_rmul (coefficients over w and mx), gl_ow and gl_scl *)
(* (series over w), gl_addid, gl_mulid and gl_fid (ring identities), gl_sub, *)
(* gl_wsub, gl_wscl, gl_vsym, gl_wval and gl_val (the subfield L2 and the    *)
(* valuation subring W2), gl_nu1 and gl_nu2 (the nonunits of W2).            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_GAUSS_SUBFIELD_VALUATION_SUBRING =
  let gl_dom = prove
   (`!(k:A ring) w x.
          valuation_subring k w /\ DVR (subring_generated k w) /\
          x IN ring_carrier(powser_ring k (:1)) /\ (!n. coeff n x IN w) /\
          ~(x = ring_0 (powser_ring k (:1)))
          ==> ?m. ~(coeff m x = ring_0 k) /\
                  !n. ring_mul k (ring_inv k (coeff m x)) (coeff n x) IN w`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:A->bool) subring_of k /\ field (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_carrier(subring_generated (k:A ring) w) = w`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN w ==> z IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] SUBRING_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [DVR_EQ_NOETHERIAN_VALUATION_RING]) THEN
    REWRITE_TAC[NOETHERIAN_RING_EQ_MAXIMAL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `IMAGE (\n. ideal_generated (subring_generated (k:A ring) w)
                   {coeff n (x:(1->num)->A)}) (:num)`) THEN
    REWRITE_TAC[IMAGE_EQ_EMPTY; UNIV_NOT_EMPTY; FORALL_IN_IMAGE;
                EXISTS_IN_IMAGE; IN_UNIV; RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    SUBGOAL_THEN
     `!n. ?d. d IN w /\ coeff n (x:(1->num)->A) = ring_mul k (coeff m x) d`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN
      SUBGOAL_THEN `coeff n (x:(1->num)->A) IN
                    ideal_generated (subring_generated k w) {coeff m x}`
      MP_TAC THENL
       [MP_TAC(ISPECL
         [`subring_generated (k:A ring) w`;
          `ideal_generated (subring_generated (k:A ring) w)
                           {coeff n (x:(1->num)->A)}`;
          `ideal_generated (subring_generated (k:A ring) w)
                           {coeff m (x:(1->num)->A)}`]
         VALUATION_RING_IDEALS_TOTALLY_ORDERED) THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
        MP_TAC(ISPECL [`subring_generated (k:A ring) w`;
                       `coeff n (x:(1->num)->A)`] IN_IDEAL_GENERATED_SELF) THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[PSUBSET] THEN SET_TAC[];
        ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
        ASM_REWRITE_TAC[ring_divides; CONJUNCT2 SUBRING_GENERATED] THEN
        MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(coeff m (x:(1->num)->A) = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(x = ring_0 (powser_ring (k:A ring) (:1)))` THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; poly_0; FUN_EQ_THM; FORALL_FUN_FROM_1]
       THEN
      X_GEN_TAC `n:num` THEN
      REWRITE_TAC[GSYM COEFF; COEFF_POLY_CONST; COND_ID] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier k /\ coeff m (x:(1->num)->A) IN
     ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (ring_inv k (coeff m x)) (ring_mul k (coeff m x) d)
     = (d:A)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID]) in
  let gl_cmul = prove
   (`!(k:A ring) w J x y.
          ring_0 k IN J /\
          (!a b. a IN J /\ b IN J ==> ring_add k a b IN J) /\
          (!a b. a IN J /\ b IN w ==> ring_mul k a b IN J) /\
          (!n. coeff n x IN J) /\ (!n. coeff n y IN w)
          ==> !n. coeff n (poly_mul k x y:(1->num)->A) IN J`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[COEFF_POLY_MUL] THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN J`] RING_SUM_CLOSED))
     THEN
    ASM_SIMP_TAC[]) in
  let gl_mx = prove
   (`!(k:A ring) w mx.
          valuation_subring k w /\
          mx = {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))}
          ==> mx SUBSET w /\ ring_0 k IN mx /\ ~(ring_1 k IN mx) /\
              (!a b. a IN mx /\ b IN mx ==> ring_add k a b IN mx) /\
              (!a b. a IN mx /\ b IN mx ==> ring_sub k a b IN mx) /\
              (!a b. a IN w /\ b IN mx ==> ring_mul k a b IN mx) /\
              (!a b. a IN mx /\ b IN w ==> ring_mul k a b IN mx) /\
              (!a b. a IN w /\ ~(a IN mx) /\ b IN w /\ ~(b IN mx)
                     ==> ~(ring_mul k a b IN mx))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `(w:A->bool) subring_of k /\ field (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN w ==> z IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] SUBRING_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `maximal_ideal (subring_generated k w) (mx:A->bool)` MP_TAC
    THENL [ASM_MESON_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    ASM_SIMP_TAC[ring_ideal; CONJUNCT2 SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!a b:A. a IN mx /\ b IN w ==> ring_mul k a b IN mx`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul k (a:A) b = ring_mul k b a` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM SET_TAC[]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ring_sub] THEN CONJ_TAC THENL
     [EXPAND_TAC "mx" THEN REWRITE_TAC[IN_ELIM_THM; RING_INV_1] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL; subring_of];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(b = ring_0 k) /\ ring_inv k b IN (w:A->bool)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((b:A) IN mx)` THEN EXPAND_TAC "mx" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `~((a:A) IN mx)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) = ring_mul k (ring_mul k a b) (ring_inv k b)`
     (fun th -> ONCE_REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV; RING_MUL_RID];
      ASM_SIMP_TAC[]]) in
  let gl_rmul = prove
   (`!(k:A ring) w mx x y.
          valuation_subring k w /\
          mx = {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} /\
          (!n. coeff n x IN w) /\ (?n. ~(coeff n x IN mx)) /\
          (!n. coeff n y IN w) /\ (?n. ~(coeff n y IN mx))
          ==> ?n. ~(coeff n (poly_mul k x y:(1->num)->A) IN mx)`,
    REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`] gl_mx) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:A->bool) subring_of k /\ field (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN w ==> z IN ring_carrier k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] SUBRING_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_WOP] o
      check (is_exists o concl)) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_WOP] o
      check (is_exists o concl)) THEN
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i + j:num` THEN REWRITE_TAC[COEFF_POLY_MUL] THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
      [`k:A ring`;
       `\a. ring_mul k (coeff a (x:(1->num)->A))
                       (coeff ((i + j) - a) (y:(1->num)->A))`;
       `0..i+j`; `i:num`] RING_SUM_DELETE)) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; LE_ADD; ADD_SUB2; RING_MUL]
     THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_sum k ((0..i+j) DELETE i)
        (\a. ring_mul k (coeff a (x:(1->num)->A))
                        (coeff ((i + j) - a) (y:(1->num)->A))) IN mx`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\z:A. z IN mx`]
        RING_SUM_CLOSED)) THEN
      ASM_SIMP_TAC[IN_DELETE; IN_NUMSEG] THEN
      X_GEN_TAC `a:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `a < (i:num)` THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(i + j) - a < (j:num)` (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul k (coeff i (x:(1->num)->A)) (coeff j (y:(1->num)->A)) IN mx`
    MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ABBREV_TAC
     `u = ring_mul k (coeff i (x:(1->num)->A)) (coeff j (y:(1->num)->A))` THEN
    ABBREV_TAC
     `s = ring_sum k (0..i+j)
        (\a. ring_mul k (coeff a (x:(1->num)->A))
                        (coeff ((i + j) - a) (y:(1->num)->A)))` THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k /\ (s:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["u"; "s"] THEN ASM_SIMP_TAC[RING_MUL; RING_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) = ring_sub k s (ring_sub k s u)` SUBST1_TAC THENL
     [RING_TAC THEN ASM_SIMP_TAC[RING_SUM; RING_MUL]; ASM_SIMP_TAC[]]) in
  let gl_ow = prove
   (`!(k:A ring) w.
          w subring_of k
          ==> (!n. coeff n (ring_0 (powser_ring k (:1))) IN w) /\
              (!n. coeff n (ring_1 (powser_ring k (:1))) IN w) /\
              (!x. (!n. coeff n x IN w)
                   ==> !n. coeff n (ring_neg (powser_ring k (:1)) x) IN w) /\
              (!x y. (!n. coeff n x IN w) /\ (!n. coeff n y IN w)
                     ==> !n. coeff n (ring_add (powser_ring k (:1)) x y) IN w)
                      /\
              (!x y. (!n. coeff n x IN w) /\ (!n. coeff n y IN w)
                     ==> !n. coeff n (ring_mul (powser_ring k (:1)) x y) IN w)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
    REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_0; COEFF_POLY_1;
                COEFF_POLY_NEG; COEFF_POLY_ADD] THEN
    ASM_SIMP_TAC[COND_RAND; COND_RATOR; COND_ID] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `w:A->bool`;
                   `x:(1->num)->A`; `y:(1->num)->A`] gl_cmul) THEN
    ASM_SIMP_TAC[]) in
  let GL_ESUB_TAC =
    REPEAT(FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && is_comb(rand c) &&
         (try fst(dest_const(fst(strip_comb(rand c)))) = "laurent_embed"
          with Failure _ -> false)
      then SUBST1_TAC(SYM th) else failwith "GL_ESUB_TAC")) in
  let gl_addid = prove
   (`!r x y b d:A.
          x IN ring_carrier r /\ y IN ring_carrier r /\
          b IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_mul r (ring_add r x y) (ring_mul r b d) =
              ring_add r (ring_mul r (ring_mul r x b) d)
                         (ring_mul r (ring_mul r y d) b)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let gl_mulid = prove
   (`!r x y b d:A.
          x IN ring_carrier r /\ y IN ring_carrier r /\
          b IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_mul r (ring_mul r x y) (ring_mul r b d) =
              ring_mul r (ring_mul r x b) (ring_mul r y d)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let gl_sub = prove
   (`!(k:A ring) w L2.
          valuation_subring k w /\
          L2 = {f | f IN ring_carrier(laurent_field k) /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          ~(y = ring_0 (powser_ring k (:1))) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x}
          ==> L2 subfield_of laurent_field k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `(w:A->bool) subring_of k /\ field (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] gl_ow) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_1 (powser_ring (k:A ring) (:1)) =
                    ring_0 (powser_ring k (:1)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGRAL_DOMAIN_NONTRIVIAL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(powser_ring (k:A ring) (:1)) /\
          ~(y = ring_0 (powser_ring k (:1)))
          ==> ~(laurent_embed k y = ring_0 (laurent_field k))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `~(y = ring_0 (powser_ring (k:A ring) (:1)))` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[subring_of] THEN
    REPEAT CONJ_TAC THEN EXPAND_TAC "L2" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THENL
     [SIMP_TAC[];
      ASM_SIMP_TAC[RING_0] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 (powser_ring (k:A ring) (:1))`;
                            `ring_1 (powser_ring (k:A ring) (:1))`] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO];
      ASM_SIMP_TAC[RING_1] THEN
      MAP_EVERY EXISTS_TAC [`ring_1 (powser_ring (k:A ring) (:1))`;
                            `ring_1 (powser_ring (k:A ring) (:1))`] THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LID];
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:(1->num)->A`
         (X_CHOOSE_THEN `b:(1->num)->A` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_NEG] THEN
      MAP_EVERY EXISTS_TAC [`ring_neg (powser_ring (k:A ring) (:1)) a`;
                            `b:(1->num)->A`] THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL_LNEG];
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a:(1->num)->A`
           (X_CHOOSE_THEN `b:(1->num)->A` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `c:(1->num)->A`
           (X_CHOOSE_THEN `d:(1->num)->A` STRIP_ASSUME_TAC)))) THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add (powser_ring (k:A ring) (:1))
           (ring_mul (powser_ring k (:1)) a d)
           (ring_mul (powser_ring k (:1)) c b)`;
        `ring_mul (powser_ring (k:A ring) (:1)) b d`] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
      GL_ESUB_TAC THEN MATCH_MP_TAC gl_addid THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a:(1->num)->A`
           (X_CHOOSE_THEN `b:(1->num)->A` STRIP_ASSUME_TAC)))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `c:(1->num)->A`
           (X_CHOOSE_THEN `d:(1->num)->A` STRIP_ASSUME_TAC)))) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul (powser_ring (k:A ring) (:1)) a c`;
        `ring_mul (powser_ring (k:A ring) (:1)) b d`] THEN
      ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
      GL_ESUB_TAC THEN MATCH_MP_TAC gl_mulid THEN ASM_SIMP_TAC[];
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:(1->num)->A`
         (X_CHOOSE_THEN `b:(1->num)->A` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_INV] THEN
      ASM_CASES_TAC `x = ring_0 (laurent_field (k:A ring))` THENL
       [ASM_REWRITE_TAC[RING_INV_0] THEN
        MAP_EVERY EXISTS_TAC [`ring_0 (powser_ring (k:A ring) (:1))`;
                              `ring_1 (powser_ring (k:A ring) (:1))`] THEN
        ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`b:(1->num)->A`; `a:(1->num)->A`] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(laurent_embed k (b:(1->num)->A) = ring_0 (laurent_field
       k))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(laurent_embed k (a:(1->num)->A) = ring_0 (laurent_field
       k))`
      ASSUME_TAC THENL
       [FIRST_X_ASSUM(fun th ->
          if is_eq(concl th) &&
             rand(concl th) = `laurent_embed k (a:(1->num)->A)`
          then SUBST1_TAC(SYM th) else failwith "") THEN
        ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC
         `~(laurent_embed k (a:(1->num)->A) = ring_0 (laurent_field k))` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      GL_ESUB_TAC THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID]]) in
  let gl_scl = prove
   (`!(k:A ring) c x y f.
          field k /\ c IN ring_carrier k /\
          x IN ring_carrier(powser_ring k (:1)) /\
          y IN ring_carrier(powser_ring k (:1)) /\
          f IN ring_carrier(laurent_field k) /\
          ring_mul (laurent_field k) f (laurent_embed k y) = laurent_embed k x
          ==> poly_const k c IN ring_carrier(powser_ring k (:1)) /\
              (!n. coeff n (ring_mul (powser_ring k (:1)) (poly_const k c) x) =
                   ring_mul k c (coeff n x)) /\
              ring_mul (laurent_field k) f
                (laurent_embed k
                   (ring_mul (powser_ring k (:1)) (poly_const k c) y)) =
              laurent_embed k (ring_mul (powser_ring k (:1)) (poly_const k c)
               x)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `poly_const k (c:A) IN ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[LRW_POWSER1_CARRIER; COEFF_POLY_CONST] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN
      UNDISCH_TAC `(x:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[POWSER_MUL_CONST] THEN REWRITE_TAC[coeff];
      ALL_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN GL_ESUB_TAC THEN
    MATCH_MP_TAC(prove
     (`!r x b d:A.
          x IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_mul r x (ring_mul r b d) = ring_mul r b (ring_mul r x d)`,
      REPEAT STRIP_TAC THEN RING_TAC)) THEN
    ASM_SIMP_TAC[]) in
  let gl_fid = prove
   (`!(k:A ring) a b x.
          field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
          x IN ring_carrier k /\ ~(a = ring_0 k)
          ==> ring_mul k (ring_inv k b) x =
              ring_mul k (ring_mul k a (ring_inv k b))
                         (ring_mul k (ring_inv k a) x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:A`; `ring_inv k (b:A)`;
                   `ring_inv k (a:A)`; `x:A`]
     (prove
       (`!r a c d x:A.
          a IN ring_carrier r /\ c IN ring_carrier r /\
          d IN ring_carrier r /\ x IN ring_carrier r
          ==> ring_mul r (ring_mul r a c) (ring_mul r d x) =
              ring_mul r c (ring_mul r (ring_mul r a d) x)`,
        REPEAT STRIP_TAC THEN RING_TAC))) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV; RING_MUL_LID]) in
  let gl_vsym = prove
   (`!(k:A ring) w u v.
          valuation_subring k w /\
          u IN ring_carrier k /\ v IN ring_carrier k /\
          ~(u = ring_0 k) /\ ~(v = ring_0 k)
          ==> ring_mul k u (ring_inv k v) IN w \/
              ring_mul k v (ring_inv k u) IN w`,
    REPEAT GEN_TAC THEN REWRITE_TAC[valuation_subring] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul k (u:A) (ring_inv k v)`) THEN
    SUBGOAL_THEN `ring_inv k (ring_mul k (u:A) (ring_inv k v)) =
                  ring_mul k v (ring_inv k u)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_INV_MUL; RING_INV; RING_INV_INV; FIELD_UNIT] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0]) in
  let GL_SUBV_TAC s =
    FIRST_X_ASSUM(fun th ->
      let c = concl th in
      if is_eq c && is_var(lhs c) && fst(dest_var(lhs c)) = s
      then SUBST1_TAC th else failwith "GL_SUBV_TAC") in
  let gl_wscl = prove
   (`!(k:A ring) w mx L2 W2 f x y c.
          field k /\
          W2 = {f | f IN L2 /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          (?n. ~(coeff n y IN mx)) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\
          f IN L2 /\ f IN ring_carrier(laurent_field k) /\
          x IN ring_carrier(powser_ring k (:1)) /\
          y IN ring_carrier(powser_ring k (:1)) /\ c IN ring_carrier k /\
          (!n. ring_mul k c (coeff n x) IN w) /\
          (!n. ring_mul k c (coeff n y) IN w) /\
          (?n. ~(ring_mul k c (coeff n y) IN mx)) /\
          ring_mul (laurent_field k) f (laurent_embed k y) = laurent_embed k x
          ==> f IN W2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:A`; `x:(1->num)->A`; `y:(1->num)->A`;
                   `f:((1->num)->A)#((1->num)->A)->bool`] gl_scl) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n. coeff n (ring_mul (powser_ring k (:1)) (poly_const k c)
                            (y:(1->num)->A)) = ring_mul k c (coeff n y)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      UNDISCH_TAC `(y:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
      REWRITE_TAC[POWSER_RING_CLAUSES; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[POWSER_MUL_CONST] THEN REWRITE_TAC[coeff];
      ALL_TAC] THEN
    GL_SUBV_TAC "W2" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul (powser_ring k (:1)) (poly_const k c) (x:(1->num)->A)`;
      `ring_mul (powser_ring k (:1)) (poly_const k c) (y:(1->num)->A)`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]) in
  let gl_wsub = prove
   (`!(k:A ring) w mx L2 W2.
          valuation_subring k w /\
          mx = {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} /\
          L2 = {f | f IN ring_carrier(laurent_field k) /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          ~(y = ring_0 (powser_ring k (:1))) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\
          W2 = {f | f IN L2 /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          (?n. ~(coeff n y IN mx)) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x}
          ==> W2 subring_of laurent_field k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `(w:A->bool) subring_of k /\ field (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`;
      `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`] gl_sub) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[subfield_of; subring_of; SUBSET])
     THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`] gl_mx) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] gl_ow) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    REWRITE_TAC[subring_of] THEN EXPAND_TAC "W2" THEN
    REPEAT CONJ_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_0 (powser_ring (k:A ring) (:1))`;
                            `ring_1 (powser_ring (k:A ring) (:1))`] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO] THEN
      TRY(EXISTS_TAC `0:num` THEN ASM_REWRITE_TAC[POWSER_RING_CLAUSES;
       COEFF_POLY_1]);
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_1 (powser_ring (k:A ring) (:1))`;
                            `ring_1 (powser_ring (k:A ring) (:1))`] THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LID] THEN
      TRY(EXISTS_TAC `0:num` THEN ASM_REWRITE_TAC[POWSER_RING_CLAUSES;
       COEFF_POLY_1]);
      GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:(1->num)->A`
         (X_CHOOSE_THEN `b:(1->num)->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS))))
          THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`ring_neg (powser_ring (k:A ring) (:1)) a`;
                            `b:(1->num)->A`] THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL_LNEG];
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a:(1->num)->A`
           (X_CHOOSE_THEN `b:(1->num)->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS))))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `c:(1->num)->A`
           (X_CHOOSE_THEN `d:(1->num)->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS)))))
            THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_add (powser_ring (k:A ring) (:1))
           (ring_mul (powser_ring k (:1)) a d)
           (ring_mul (powser_ring k (:1)) c b)`;
        `ring_mul (powser_ring (k:A ring) (:1)) b d`] THEN
      SUBGOAL_THEN
       `?n. ~(coeff n (ring_mul (powser_ring (k:A ring) (:1)) b d) IN mx)`
      ASSUME_TAC THENL
       [REWRITE_TAC[POWSER_RING_CLAUSES] THEN MATCH_MP_TAC gl_rmul THEN
        EXISTS_TAC `w:A->bool` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      GL_ESUB_TAC THEN MATCH_MP_TAC gl_addid THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a:(1->num)->A`
           (X_CHOOSE_THEN `b:(1->num)->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS))))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `c:(1->num)->A`
           (X_CHOOSE_THEN `d:(1->num)->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS)))))
            THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul (powser_ring (k:A ring) (:1)) a c`;
        `ring_mul (powser_ring (k:A ring) (:1)) b d`] THEN
      SUBGOAL_THEN
       `?n. ~(coeff n (ring_mul (powser_ring (k:A ring) (:1)) b d) IN mx)`
      ASSUME_TAC THENL
       [REWRITE_TAC[POWSER_RING_CLAUSES] THEN MATCH_MP_TAC gl_rmul THEN
        EXISTS_TAC `w:A->bool` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      GL_ESUB_TAC THEN MATCH_MP_TAC gl_mulid THEN ASM_SIMP_TAC[]]) in
  let gl_wval = prove
   (`!(k:A ring) w mx L2 W2 f.
          valuation_subring k w /\ DVR (subring_generated k w) /\
          mx = {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} /\
          L2 = {f | f IN ring_carrier(laurent_field k) /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          ~(y = ring_0 (powser_ring k (:1))) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\
          W2 = {f | f IN L2 /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          (?n. ~(coeff n y IN mx)) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\
          f IN L2 /\ ~(f = ring_0 (laurent_field k))
          ==> f IN W2 \/ ring_inv (laurent_field k) f IN W2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `(w:A->bool) subring_of k /\ field (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `!u v. u IN w /\ v IN w ==> ring_mul k (u:A) v IN w`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(w:A->bool) subring_of k` THEN SIMP_TAC[subring_of];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`;
      `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`] gl_sub) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`] gl_mx) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(powser_ring (k:A ring) (:1)) /\
          ~(y = ring_0 (powser_ring k (:1)))
          ==> ~(laurent_embed k y = ring_0 (laurent_field k))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `~(y = ring_0 (powser_ring (k:A ring) (:1)))` THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv (laurent_field (k:A ring))
      (f:((1->num)->A)#((1->num)->A)->bool) IN L2` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
        `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `f:((1->num)->A)#((1->num)->A)->bool`] RING_INV_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`subring_generated (laurent_field (k:A ring)) L2`;
        `f:((1->num)->A)#((1->num)->A)->bool`] RING_INV) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:((1->num)->A)#((1->num)->A)->bool) IN L2` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "L2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:(1->num)->A`
       (X_CHOOSE_THEN `y:(1->num)->A` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `~(x = ring_0 (powser_ring (k:A ring) (:1)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_mul (laurent_field k) f (laurent_embed k y) =
                   laurent_embed k (x:(1->num)->A)` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `x:(1->num)->A`] gl_dom) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC)]
      THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `y:(1->num)->A`] gl_dom) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)]
      THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `coeff a (x:(1->num)->A)`;
                   `coeff b (y:(1->num)->A)`] gl_vsym) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THENL
     [DISJ1_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`;
        `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `W2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `f:((1->num)->A)#((1->num)->A)->bool`; `x:(1->num)->A`;
        `y:(1->num)->A`; `ring_inv k (coeff b (y:(1->num)->A))`] gl_wscl) THEN
      ASM_SIMP_TAC[RING_INV] THEN CONJ_TAC THENL
       [GEN_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `coeff a (x:(1->num)->A)`;
          `coeff b (y:(1->num)->A)`; `coeff n (x:(1->num)->A)`] gl_fid) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[];
        EXISTS_TAC `b:num` THEN ASM_SIMP_TAC[FIELD_MUL_LINV]];
      DISJ2_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`;
        `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `W2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `ring_inv (laurent_field k) (f:((1->num)->A)#((1->num)->A)->bool)`;
        `y:(1->num)->A`; `x:(1->num)->A`;
        `ring_inv k (coeff a (x:(1->num)->A))`] gl_wscl) THEN
      ASM_SIMP_TAC[RING_INV] THEN REPEAT CONJ_TAC THENL
       [GEN_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `coeff b (y:(1->num)->A)`;
          `coeff a (x:(1->num)->A)`; `coeff n (y:(1->num)->A)`] gl_fid) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[];
        EXISTS_TAC `a:num` THEN ASM_SIMP_TAC[FIELD_MUL_LINV];
        GL_ESUB_TAC THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID]]])
         in
  let gl_val = prove
   (`!(k:A ring) w mx L2 W2.
          valuation_subring k w /\ DVR (subring_generated k w) /\
          mx = {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} /\
          L2 = {f | f IN ring_carrier(laurent_field k) /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          ~(y = ring_0 (powser_ring k (:1))) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\
          W2 = {f | f IN L2 /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          (?n. ~(coeff n y IN mx)) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x}
          ==> valuation_subring (subring_generated (laurent_field k) L2) W2`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`;
     `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`] gl_sub) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`;
     `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
                   `W2:(((1->num)->A)#((1->num)->A)->bool)->bool`] gl_wsub) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `(W2:(((1->num)->A)#((1->num)->A)->bool)->bool) SUBSET L2`
     ASSUME_TAC THENL
     [EXPAND_TAC "W2" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[valuation_subring] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(L2:(((1->num)->A)#((1->num)->A)->bool)->bool) subfield_of
      laurent_field k` THEN
      SIMP_TAC[subfield_of];
      ASM_SIMP_TAC[SUBRING_OF_SUBRING_GENERATED_EQ;
                   CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF];
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF;
                   CONJUNCT1(CONJUNCT2 SUBRING_GENERATED);
                   RING_INV_SUBRING_GENERATED] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC gl_wval THEN
      MAP_EVERY EXISTS_TAC [`w:A->bool`; `mx:A->bool`;
       `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
      ASM_REWRITE_TAC[]]) in
  let gl_nu1 = prove
   (`!(k:A ring) w mx L2 W2 f.
          valuation_subring k w /\ DVR (subring_generated k w) /\
          mx = {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} /\
          L2 = {f | f IN ring_carrier(laurent_field k) /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          ~(y = ring_0 (powser_ring k (:1))) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\
          W2 = {f | f IN L2 /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          (?n. ~(coeff n y IN mx)) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\ f IN W2
          ==> (f = ring_0 (laurent_field k) \/
               ~(ring_inv (laurent_field k) f IN W2))
              ==> ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                        (!n. coeff n x IN mx) /\
                        y IN ring_carrier(powser_ring k (:1)) /\
                        (!n. coeff n y IN w) /\
                        (?n. ~(coeff n y IN mx)) /\
                        ring_mul (laurent_field k) f (laurent_embed k y) =
                        laurent_embed k x`,
    REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `(w:A->bool) subring_of k /\ field (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`;
     `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`] gl_sub) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`] gl_mx) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(f:((1->num)->A)#((1->num)->A)->bool) IN L2` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:((1->num)->A)#((1->num)->A)->bool) IN W2` THEN EXPAND_TAC
      "W2" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:((1->num)->A)#((1->num)->A)->bool) IN
     ring_carrier(laurent_field k)` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:((1->num)->A)#((1->num)->A)->bool) IN L2` THEN EXPAND_TAC
      "L2" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv (laurent_field (k:A ring))
      (f:((1->num)->A)#((1->num)->A)->bool) IN L2` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`laurent_field (k:A ring)`;
      `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `f:((1->num)->A)#((1->num)->A)->bool`] RING_INV_SUBRING_GENERATED) THEN
      ASM_CASES_TAC `f = ring_0 (laurent_field (k:A ring))` THENL
       [DISCH_THEN(K ALL_TAC) THEN ASM_REWRITE_TAC[RING_INV_0] THEN
        UNDISCH_TAC `(L2:(((1->num)->A)#((1->num)->A)->bool)->bool) subfield_of
         laurent_field k` THEN
        SIMP_TAC[subfield_of; subring_of];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`subring_generated (laurent_field (k:A ring)) L2`;
        `f:((1->num)->A)#((1->num)->A)->bool`] RING_INV) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBFIELD_IMP_SUBRING_OF];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:((1->num)->A)#((1->num)->A)->bool) IN W2` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "W2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:(1->num)->A`
       (X_CHOOSE_THEN `y:(1->num)->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS)))) THEN
    MAP_EVERY EXISTS_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `f = ring_0 (laurent_field (k:A ring))` THENL
     [SUBGOAL_THEN `x = ring_0 (powser_ring (k:A ring) (:1))` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN GL_ESUB_TAC THEN
        ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
        REWRITE_TAC[POWSER_RING_CLAUSES; COEFF_POLY_0] THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_inv (laurent_field (k:A ring))
      (f:((1->num)->A)#((1->num)->A)->bool) IN W2)` MP_TAC THENL
     [UNDISCH_TAC `f = ring_0 (laurent_field (k:A ring)) \/
                   ~(ring_inv (laurent_field k)
                    (f:((1->num)->A)#((1->num)->A)->bool) IN W2)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_FORALL_THM] THEN DISCH_TAC THEN
    EXPAND_TAC "W2" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`y:(1->num)->A`; `x:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN GL_ESUB_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID]) in
  let gl_nu2 = prove
   (`!(k:A ring) w mx L2 W2 f x y.
          valuation_subring k w /\ DVR (subring_generated k w) /\
          mx = {z | z IN w /\ (z = ring_0 k \/ ~(ring_inv k z IN w))} /\
          L2 = {f | f IN ring_carrier(laurent_field k) /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          ~(y = ring_0 (powser_ring k (:1))) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\
          W2 = {f | f IN L2 /\
                    ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n x IN w) /\
                          y IN ring_carrier(powser_ring k (:1)) /\
                          (!n. coeff n y IN w) /\
                          (?n. ~(coeff n y IN mx)) /\
                          ring_mul (laurent_field k) f (laurent_embed k y) =
                          laurent_embed k x} /\
          f IN L2 /\ x IN ring_carrier(powser_ring k (:1)) /\
          (!n. coeff n x IN mx) /\
          y IN ring_carrier(powser_ring k (:1)) /\ (!n. coeff n y IN w) /\
          (?n. ~(coeff n y IN mx)) /\
          ring_mul (laurent_field k) f (laurent_embed k y) = laurent_embed k x
          ==> f IN W2 /\
              (f = ring_0 (laurent_field k) \/
               ~(ring_inv (laurent_field k) f IN W2))`,
    REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `(w:A->bool) subring_of k /\ field (k:A ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`] gl_mx) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(f:((1->num)->A)#((1->num)->A)->bool) IN
     ring_carrier(laurent_field k)` ASSUME_TAC THENL
     [UNDISCH_TAC `(f:((1->num)->A)#((1->num)->A)->bool) IN L2` THEN EXPAND_TAC
      "L2" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "W2" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> concl th = `(mx:A->bool) SUBSET w`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `f = ring_0 (laurent_field (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "W2" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:(1->num)->A`
       (X_CHOOSE_THEN `v:(1->num)->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS)))) THEN
    SUBGOAL_THEN `ring_mul (powser_ring (k:A ring) (:1)) x u = ring_mul
     (powser_ring (k:A ring) (:1)) y v` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
      GL_ESUB_TAC THEN
      MP_TAC(ISPECL [`laurent_field (k:A ring)`;
       `f:((1->num)->A)#((1->num)->A)->bool`;
        `laurent_embed k (y:(1->num)->A)`;
        `ring_inv (laurent_field (k:A ring))
         (f:((1->num)->A)#((1->num)->A)->bool)`;
        `laurent_embed k (v:(1->num)->A)`] gl_mulid) THEN
      ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_LID; RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[POWSER_RING_CLAUSES] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`; `y:(1->num)->A`;
                   `v:(1->num)->A`] gl_rmul) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `mx:A->bool`; `x:(1->num)->A`;
                   `u:(1->num)->A`] gl_cmul) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  prove
 (`!(k:A ring) w L2 W2.
        field k /\ valuation_subring k w /\ DVR (subring_generated k w) /\
        L2 = {f | f IN ring_carrier(laurent_field k) /\
                  ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                        (!n. coeff n x IN w) /\
                        y IN ring_carrier(powser_ring k (:1)) /\
                        (!n. coeff n y IN w) /\
                        ~(y = ring_0 (powser_ring k (:1))) /\
                        ring_mul (laurent_field k) f (laurent_embed k y) =
                        laurent_embed k x} /\
        W2 = {f | f IN L2 /\
                  ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                        (!n. coeff n x IN w) /\
                        y IN ring_carrier(powser_ring k (:1)) /\
                        (!n. coeff n y IN w) /\
                        (?n. ~(coeff n y IN
                               {z | z IN w /\
                                    (z = ring_0 k \/ ~(ring_inv k z IN w))})) /\
                        ring_mul (laurent_field k) f (laurent_embed k y) =
                        laurent_embed k x}
        ==> L2 subfield_of laurent_field k /\
            valuation_subring (subring_generated (laurent_field k) L2) W2 /\
            {f | f IN W2 /\
                 (f = ring_0 (laurent_field k) \/
                  ~(ring_inv (laurent_field k) f IN W2))} =
            {f | f IN L2 /\
                 ?x y. x IN ring_carrier(powser_ring k (:1)) /\
                       (!n. coeff n x IN
                            {z | z IN w /\
                                 (z = ring_0 k \/ ~(ring_inv k z IN w))}) /\
                       y IN ring_carrier(powser_ring k (:1)) /\
                       (!n. coeff n y IN w) /\
                       (?n. ~(coeff n y IN
                              {z | z IN w /\
                                   (z = ring_0 k \/ ~(ring_inv k z IN w))})) /\
                       ring_mul (laurent_field k) f (laurent_embed k y) =
                       laurent_embed k x}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl))) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `w:A->bool`;
    `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`] gl_sub) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `{z:A | z IN w /\ (z = ring_0 (k:A
     ring) \/ ~(ring_inv k z IN w))}`;
      `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
       `W2:(((1->num)->A)#((1->num)->A)->bool)->bool`] gl_val) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC
     `f:((1->num)->A)#((1->num)->A)->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      SUBGOAL_THEN `(f:((1->num)->A)#((1->num)->A)->bool) IN L2` ASSUME_TAC
       THENL
       [UNDISCH_TAC `(f:((1->num)->A)#((1->num)->A)->bool) IN W2` THEN
        EXPAND_TAC "W2" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `{z:A | z IN w /\ (z = ring_0 (k:A
       ring) \/ ~(ring_inv k z IN w))}`;
        `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
         `W2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
          `f:((1->num)->A)#((1->num)->A)->bool`] gl_nu1) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `x:(1->num)->A`
         (X_CHOOSE_THEN `y:(1->num)->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS))))
          THEN
      MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `{z:A | z IN w /\ (z = ring_0 (k:A
       ring) \/ ~(ring_inv k z IN w))}`;
        `L2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
         `W2:(((1->num)->A)#((1->num)->A)->bool)->bool`;
          `f:((1->num)->A)#((1->num)->A)->bool`; `x:(1->num)->A`;
                     `y:(1->num)->A`] gl_nu2) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;
