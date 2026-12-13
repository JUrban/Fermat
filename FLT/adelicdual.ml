(* ========================================================================= *)
(* Additive characters of the finite adeles of a number field k and the      *)
(* codifferent.                                                              *)
(* ADELIC_CHARACTER_FINITE_PART_CODIFFERENT: for an adelic additive          *)
(* character psi of k (FLT/adelicfourier.ml) whose infinite part is          *)
(* x |-> e(trace over R of the mixed embedding of x), e(t) = cexp(2 pi i t), *)
(* and q in k, psi is trivial on q times the integral finite adeles iff q    *)
(* lies in the codifferent of k (the trace dual of its ring of integers).    *)
(* FINITE_ADELE_CHARACTER_INTEGRAL_DENOMINATOR: a continuous additive        *)
(* character of the finite adeles is trivial on d times the integral         *)
(* finite adeles for some nonzero integer d of k.                            *)
(* Proofs: from local lets of FLT/adelicpoisson.ml and                       *)
(* FLT/adelicinversion.ml, copied here as local lets (with source lines).    *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 2 theorems of this file is kept.     *)

needs "Multivariate/cauchy.ml";;
needs "ANT/complex_embeddings.ml";;
needs "FLT/adelicpoisson.ml";;

(* ------------------------------------------------------------------------- *)
(* The finite part of a global character and the codifferent.                *)
(* ------------------------------------------------------------------------- *)

let ADELIC_CHARACTER_FINITE_PART_CODIFFERENT =
  (* Local copy of AP_TRACE_INTEGER, a local let of *)
  (* FINITE_ADELE_CHARACTER_DUAL_MEASURE in FLT/adelicpoisson.ml. *)
  let AP_TRACE_INTEGER = prove
   (`!(k:A ring) x.
       number_field k /\ x IN ring_carrier k /\
       integer(sum (complex_embeddings k) (\g. Re(g x)))
       ==> algebra_trace (subfield_generated k {},k) I x IN
           ring_carrier(ring_of_integers k)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     `tx = algebra_trace (subfield_generated (k:A ring) {},k) (I:A->A)
         x` THEN
    SUBGOAL_THEN `tx IN ring_carrier(subfield_generated (k:A ring) {})`
    ASSUME_TAC THENL
     [EXPAND_TAC "tx" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC]
         THEN
    SUBGOAL_THEN `(tx:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]; ALL_TAC]
         THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`]
        COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `x:A`]
      NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `tx:A`]
      COMPLEX_EMBEDDINGS_PRIME_SUBFIELD_REAL) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN REWRITE_TAC[real] THEN DISCH_TAC
        THEN
    SUBGOAL_THEN
     `Re((g0:A->complex) tx) = sum (complex_embeddings (k:A ring)) (\g. Re(g
         x))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RE_VSUM; FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
    ABBREV_TAC `t = sum (complex_embeddings (k:A ring)) (\g. Re(g x))` THEN
    SUBGOAL_THEN `(tx:A) = ring_of_int (k:A ring) (int_of_real t)` SUBST1_TAC
        THENL
     [SUBGOAL_THEN `(g0:A->complex) tx = g0(ring_of_int k (int_of_real t))`
      MP_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g0:A->complex`]
          RING_HOMOMORPHISM_RING_OF_INT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[COMPLEX_RING_OF_INT; COMPLEX_EQ; RE_CX; IM_CX] THEN
        ASM_SMT_TAC[int_tybij];
        ASM_SMT_TAC[RING_OF_INT]];
      REWRITE_TAC[RING_OF_INT_IN_RING_OF_INTEGERS]]) in

  (* Local copy of AP_DUAL_CODIFF, a local let of *)
  (* FINITE_ADELE_CHARACTER_DUAL_MEASURE in FLT/adelicpoisson.ml. *)
  let AP_DUAL_CODIFF = prove
   (`!(k:A ring) psi r.
       number_field k /\
       (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
              ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
       (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       r IN ring_carrier k /\
       (!z. z IN (integral_finite_adeles (ring_of_integers (k:A ring)))
            ==> psi(ring_0(infinite_adele_ring k),ring_mul (finite_adele_ring
                (ring_of_integers (k:A ring))) (finite_adele_map
                    (ring_of_integers (k:A ring),k) (I:A->A) r) z) = Cx(&1))
       ==> r IN number_field_codifferent (subfield_generated k {},k) I`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC AP_TRACE_INTEGER THEN ASM_SIMP_TAC[RING_MUL] THEN
    ABBREV_TAC `x = ring_mul k r (s:A)` THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,infinite_adele_ring k)
                    (infinite_adele_map (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP]; ALL_TAC] THEN
    SUBGOAL_THEN `infinite_adele_map k (x:A) IN
        ring_carrier(infinite_adele_ring k) /\
                  finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) x
                      IN ring_carrier (finite_adele_ring (ring_of_integers
                          (k:A ring))) /\ finite_adele_map (ring_of_integers
                              (k:A ring),k) (I:A->A) r IN ring_carrier
                              (finite_adele_ring (ring_of_integers (k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
         THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) s
        IN (integral_finite_adeles (ring_of_integers (k:A ring)))` ASSUME_TAC
            THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `s:A`]
        FINITE_ADELE_MAP_INTEGRAL) THEN
      ASM_REWRITE_TAC[IMAGE_I];
      ALL_TAC] THEN
    SUBGOAL_THEN `psi(ring_0(infinite_adele_ring k),finite_adele_map
        (ring_of_integers (k:A ring),k) (I:A->A) x) = Cx(&1)` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      MP_TAC(ISPECL [`k:A ring`; `(finite_adele_ring (ring_of_integers
          (k:A ring)))`; `finite_adele_map (ring_of_integers (k:A ring),k)
              (I:A->A)`] RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "x" THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(r:A) IN ring_carrier k`) (ASSUME `(s:A) IN ring_carrier
            k`))]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `psi(infinite_adele_map k (x:A),ring_0 (finite_adele_ring
        (ring_of_integers (k:A ring)))) = Cx(&1)` MP_TAC THENL
     [SUBGOAL_THEN `psi(adele_map k (x:A)) = Cx(&1)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[adele_map] THEN
      SUBGOAL_THEN
       `(infinite_adele_map k (x:A),finite_adele_map (ring_of_integers
           (k:A ring),k) (I:A->A) x) =
        ring_add (adele_ring k) (infinite_adele_map k x,ring_0
            (finite_adele_ring (ring_of_integers (k:A ring))))
                                (ring_0(infinite_adele_ring k),finite_adele_map
                              (ring_of_integers (k:A ring),k) (I:A->A) x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[adele_ring; PROD_RING; RING_ADD_RZERO; RING_ADD_LZERO];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(infinite_adele_map k (x:A),ring_0 (finite_adele_ring (ring_of_integers
           (k:A ring)))) IN ring_carrier(adele_ring k) /\
        (ring_0(infinite_adele_ring k),finite_adele_map (ring_of_integers
            (k:A ring),k) (I:A->A) x) IN ring_carrier(adele_ring k)`
      STRIP_ASSUME_TAC THENL
       [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_RID];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `sum (complex_embeddings k) (\g. Re(infinite_adele_map k (x:A)
        g)) =
                  sum (complex_embeddings k) (\g. Re(g x))` SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[infinite_adele_map; RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[CEXP_EQ_1] THEN
    REWRITE_TAC[complex_mul; RE; IM; RE_CX; IM_CX; RE_II; IM_II] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `sum (complex_embeddings (k:A ring)) (\g. Re(g x)) = n`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MP_TAC PI_NZ THEN CONV_TAC REAL_RING) in

  (* Local copy of CONTINUOUS_MAP_SECTION, a local let of *)
  (* FINITE_ADELE_FOURIER_INVERSION in FLT/adelicpoisson.ml. *)
  let CONTINUOUS_MAP_SECTION = prove
   (`!top1 top2 top3 (f:A#B->C) c.
       continuous_map(prod_topology top1 top2,top3) f /\ c IN topspace top1
       ==> continuous_map(top2,top3) (\a. f(c,a))`,
    (* Multivariate/metric.ml *)
    ACCEPT_TAC CONTINUOUS_MAP_SECTION) in

  (* Local copy of TOPSPACE_IA, a local let of *)
  (* FINITE_ADELE_FOURIER_INVERSION in FLT/adelicpoisson.ml. *)
  let TOPSPACE_IA = prove
   (`!(l:B ring). topspace(infinite_adele_topology l) =
                  ring_carrier(infinite_adele_ring l)`,
    GEN_TAC THEN REWRITE_TAC[infinite_adele_topology; TOPSPACE_SUBTOPOLOGY] THEN
    MATCH_MP_TAC(SET_RULE
     `(t:((B->complex)->complex)->bool) SUBSET s ==> s INTER t = t`) THEN
    REWRITE_TAC[TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
                INFINITE_ADELE_RING] THEN
    SET_TAC[]) in

  (* Local copy of AP_DUAL_FINITE_PART, a local let of *)
  (* FINITE_ADELE_FOURIER_INVERSION in FLT/adelicpoisson.ml. *)
  let AP_DUAL_FINITE_PART = prove
   (`!(k:A ring) psi.
     number_field k /\
     (!x y. x IN ring_carrier(adele_ring k) /\ y IN ring_carrier(adele_ring k)
            ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
     psi(ring_0(adele_ring k)) = Cx(&1) /\
     continuous_map (adele_topology k,euclidean) psi
     ==> (!x y. x IN ring_carrier (finite_adele_ring (ring_of_integers k)) /\
                y IN ring_carrier (finite_adele_ring (ring_of_integers k))
                ==> psi(ring_0(infinite_adele_ring k),
                        ring_add (finite_adele_ring (ring_of_integers k)) x y) =
                    psi(ring_0(infinite_adele_ring k),x) *
                    psi(ring_0(infinite_adele_ring k),y)) /\
         psi(ring_0(infinite_adele_ring k),
             ring_0 (finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
         continuous_map (finite_adele_topology (ring_of_integers k),euclidean)
           (\a. psi(ring_0(infinite_adele_ring k),a))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; adele_ring; PROD_RING;
      IN_CROSS]) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV)
     [GSYM(MATCH_MP RING_ADD_LZERO (ISPEC `infinite_adele_ring (k:A ring)`
         RING_0))] THEN
    ASM_SIMP_TAC[RING_0];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_SECTION THEN
    EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
    ASM_REWRITE_TAC[GSYM adele_topology; TOPSPACE_IA; RING_0]]) in

  (* Local copy of AP_FIN_CHAR_TRACE_INTEGER, a local let of *)
  (* FINITE_ADELE_FOURIER_INVERSION in FLT/adelicpoisson.ml. *)
  let AP_FIN_CHAR_TRACE_INTEGER = prove
   (`!(k:A ring) psi x.
       number_field k /\ adelic_additive_character k psi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       x IN ring_carrier k /\
       integer(sum (complex_embeddings k) (\g. Re(g x)))
       ==> psi(ring_0(infinite_adele_ring k),
               finite_adele_map (ring_of_integers k,k) I x) = Cx(&1)`,
    REWRITE_TAC[adelic_additive_character] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(k,infinite_adele_ring k)
                    (infinite_adele_map (k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `infinite_adele_map k (x:A) IN ring_carrier(infinite_adele_ring k) /\
      finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) x IN
      ring_carrier (finite_adele_ring (ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
      THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `infinite_adele_map k (x:A)` o
      check (fun th -> can (find_term ((=) `cexp`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `sum (complex_embeddings k) (\g. Re(infinite_adele_map k (x:A)
                    g)) = sum (complex_embeddings k) (\g. Re(g x))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[infinite_adele_map; RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cexp(Cx(&2 * pi) * ii *
           Cx(sum (complex_embeddings k) (\g. Re(g (x:A))))) = Cx(&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CEXP_EQ_1; complex_mul; RE; IM; RE_CX; IM_CX; RE_II; IM_II]
         THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      EXISTS_TAC `sum (complex_embeddings (k:A ring)) (\g. Re(g (x:A)))` THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN `psi(adele_map k (x:A)) = Cx(&1)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[adele_map] THEN
    SUBGOAL_THEN
     `(infinite_adele_map k (x:A),finite_adele_map (ring_of_integers
         (k:A ring),k) (I:A->A) x) =
      ring_add (adele_ring k)
       (infinite_adele_map k x,ring_0 (finite_adele_ring (ring_of_integers k)))
       (ring_0(infinite_adele_ring k),
        finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[adele_ring; PROD_RING; RING_ADD_RZERO; RING_ADD_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(infinite_adele_map k (x:A),ring_0 (finite_adele_ring (ring_of_integers
         (k:A ring)))) IN ring_carrier(adele_ring k) /\
      (ring_0(infinite_adele_ring k),finite_adele_map (ring_of_integers
         (k:A ring),k) (I:A->A) x) IN ring_carrier(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID]) in

  (* Local copy of AP_CODIFF_TRACE_INTEGER, a local let of *)
  (* FINITE_ADELE_FOURIER_INVERSION in FLT/adelicpoisson.ml. *)
  let AP_CODIFF_TRACE_INTEGER = prove
   (`!(k:A ring) r b.
       number_field k /\
       r IN number_field_codifferent (subfield_generated k {},k) I /\
       b IN ring_carrier(ring_of_integers k)
       ==> integer(sum (complex_embeddings k) (\g. Re(g (ring_mul k r b))))`,
    REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `field (k:A ring) /\ ring_char k = 0` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN ASM_MESON_TAC[number_field];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?n. algebra_trace (subfield_generated (k:A ring) {},k) (I:A->A)
            (ring_mul k r b) = ring_of_int k n`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_ELEMENT_PRIME_SUBFIELD THEN
      ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `b:A`) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`]
        COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `g0:A->complex`; `ring_mul k r (b:A)`]
      NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `complex_ring`; `g0:A->complex`]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT] THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    ASM_SIMP_TAC[RE_VSUM; FINITE_COMPLEX_EMBEDDINGS; RE_CX] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INTEGER_REAL_OF_INT]) in

  (* Local copy of AP_CODIFF_CHAR_TRIVIAL, a local let of *)
  (* FINITE_ADELE_FOURIER_INVERSION in FLT/adelicpoisson.ml. *)
  let AP_CODIFF_CHAR_TRIVIAL = prove
   (`!(k:A ring) psi r z.
       number_field k /\ adelic_additive_character k psi /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
                =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
       r IN number_field_codifferent (subfield_generated k {},k) I /\
       z IN integral_finite_adeles (ring_of_integers k)
       ==> psi(ring_0(infinite_adele_ring k),
               ring_mul (finite_adele_ring (ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) I r) z) = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:A) IN ring_carrier k` ASSUME_TAC THENL
     [UNDISCH_TAC `(r:A) IN number_field_codifferent
                     (subfield_generated k {},k) I` THEN
      REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    SUBGOAL_THEN `topological_ring (finite_adele_ring (ring_of_integers
        (k:A ring))) (finite_adele_topology (ring_of_integers (k:A ring)))`
    MP_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                   RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]; ALL_TAC] THEN
    REWRITE_TAC[topological_ring] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "adelic_additive_character")) (concl th)
      then MP_TAC(ISPECL [`k:A ring`; rand(concl th)] AP_DUAL_FINITE_PART)
      else NO_TAC) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[adelic_additive_character]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `closed_in (finite_adele_topology (ring_of_integers (k:A ring)))
       {x | x IN topspace (finite_adele_topology (ring_of_integers k)) /\
            (\x. psi(ring_0(infinite_adele_ring k),
                     ring_mul (finite_adele_ring (ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) (I:A->A) r) x))
            x IN {Cx(&1)}}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:complex topology` THEN
      REWRITE_TAC[GSYM CLOSED_IN; CLOSED_SING] THEN
      SUBGOAL_THEN
       `(\x. (psi(ring_0(infinite_adele_ring k),
                 ring_mul (finite_adele_ring (ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) (I:A->A) r) x)
                :complex)) =
        (\a. psi(ring_0(infinite_adele_ring (k:A ring)),a)) o
        (\p. ring_mul (finite_adele_ring (ring_of_integers k)) (FST p) (SND p))
            o
        (\x. finite_adele_map (ring_of_integers k,k) (I:A->A) r,x)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FST; SND]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `prod_topology
         (finite_adele_topology (ring_of_integers (k:A ring)))
         (finite_adele_topology (ring_of_integers (k:A ring)))` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; FST; SND;
                      CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral_finite_adeles (ring_of_integers (k:A ring)) SUBSET
       {x | x IN topspace (finite_adele_topology (ring_of_integers k)) /\
            (\x. psi(ring_0(infinite_adele_ring k),
                     ring_mul (finite_adele_ring (ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) (I:A->A) r) x))
            x IN {Cx(&1)}}`
    MP_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
        INTEGRAL_FINITE_ADELES_CLOSURE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; I_THM; IN_ELIM_THM;
                  IN_SING; NOT_IN_EMPTY] THEN
      X_GEN_TAC `b:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `ring_mul (finite_adele_ring (ring_of_integers k))
          (finite_adele_map (ring_of_integers (k:A ring),k) (I:A->A) r)
          (finite_adele_map (ring_of_integers k,k) I b) =
        finite_adele_map (ring_of_integers k,k) I (ring_mul k r b)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC AP_FIN_CHAR_TRACE_INTEGER THEN
      ASM_SIMP_TAC[RING_MUL; AP_CODIFF_TRACE_INTEGER];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]) in

  (* Local copy of msi_tr_sum, a local let of *)
  (* ADELIC_FOURIER_INVERSION_PURE_TENSOR_STANDARD in *)
  (* FLT/adelicinversion.ml. *)
  let msi_tr_sum = prove
   (`!(k:A ring) z.
       number_field k /\ z IN ring_carrier(infinite_adele_ring k)
       ==> sum (complex_embeddings k) (\g. Re(z g)) =
           sum (real_infinite_places k) (\v. FST(mixed_space_map k z) v) +
           sum (complex_infinite_places k)
               (\v. &2 * Re(SND(mixed_space_map k z) v))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    SUBGOAL_THEN `FINITE(infinite_places(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[infinite_places; FINITE_IMAGE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\h:A->complex. \y:A. norm(h y)`;
                   `\h:A->complex. Re((z:(A->complex)->complex) h)`;
                   `complex_embeddings(k:A ring)`; `infinite_places(k:A ring)`]
           SUM_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[infinite_places; SUBSET_REFL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `infinite_places(k:A ring) =
      real_infinite_places k UNION complex_infinite_places k /\
      DISJOINT (real_infinite_places k) (complex_infinite_places k)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[complex_infinite_places] THEN
      MP_TAC(ISPEC `k:A ring` REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(real_infinite_places(k:A ring)) /\
                  FINITE(complex_infinite_places(k:A ring))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_UNION] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[mixed_space_map; RESTRICTION] THEN
    (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
      [ASM SET_TAC[]; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
     ABBREV_TAC `s = infinite_place_embedding (k:A ring) v` THEN
     DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
     ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDINGS])
    THENL
     [SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
       [ASM_MESON_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
      REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      REWRITE_TAC[SET_RULE `{a:A->complex,a} = {a}`; SUM_SING];
      SUBGOAL_THEN `~((s:A->complex) IN real_embeddings k)` MP_TAC THENL
       [ASM_MESON_TAC[COMPLEX_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY; REAL_ADD_RID] THEN
      SUBGOAL_THEN
       `(z:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj o s)) =
        cnj(z s)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
        REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[RE_CNJ] THEN REAL_ARITH_TAC]]) in

  prove
   (`!(k:A ring) psi q.
          number_field k /\ adelic_additive_character k psi /\
          (!x. x IN ring_carrier(infinite_adele_ring k)
               ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
                   cexp(Cx(&2 * pi) * ii *
                        Cx(algebra_trace(real_ring,mixed_space_ring k)
                            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                                 RESTRICTION (complex_infinite_places k)
                                             (\v. Cx a))
                            (mixed_space_map k x)))) /\
          q IN ring_carrier k
          ==> ((!z. z IN integral_finite_adeles(ring_of_integers k)
                    ==> psi(ring_0(infinite_adele_ring k),
                            ring_mul (finite_adele_ring(ring_of_integers k))
                              (finite_adele_map (ring_of_integers k,k) I q) z) =
                        Cx(&1)) <=>
               q IN number_field_codifferent (subfield_generated k {},k)
                                             I)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:(A->complex)->complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[msi_tr_sum] THEN
      MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `z:(A->complex)->complex` o CONJUNCT1) THEN
      ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE];
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC AP_DUAL_CODIFF THEN
      EXISTS_TAC `psi:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool)->complex` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[adelic_additive_character]) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC AP_CODIFF_CHAR_TRIVIAL THEN
      ASM_REWRITE_TAC[]]);;
