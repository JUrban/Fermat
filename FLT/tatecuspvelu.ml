(* ========================================================================= *)
(* The cusp criterion for the Velu quotient E/<Q> of a curve E/Z with        *)
(* multiplicative reduction at q, by the j-invariant. Library:               *)
(* Elliptic/ecveluzero.ml (EC_VELU_DISC_UNIT_MULTIPLICATIVE), ecmultvelu.ml  *)
(* (EC_VELU_C4_MULTIPLICATIVE), ecmultred.ml (MRE_VAL, MRE_VAL_RULES),       *)
(* eczero.ml; FLT/galrep.ml (VALUATION_LIES_OVER_PRIME).                     *)
(* ========================================================================= *)

needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Elliptic/ecveluzero.ml";;
needs "FLT/galrep.ml";;

let tatecuspvelu_saved_interface = !the_interface;;
prioritize_num();;

(* For a curve E over Z with q dividing its discriminant but not its c4      *)
(* (multiplicative reduction at q), a point Q of odd prime order p <> q over *)
(* an algebraically closed field k of characteristic 0 and a place (v,m) of  *)
(* k over q, the j-invariant j = c4^3/disc of E is not integral at v, and    *)
(* for the Velu quotient V of E by <Q> (ec_velu_quotient of ec_summing_set Q *)
(* ((p - 1) DIV 2)) the ratio j(V)/j^p is a unit of v when Q reduces into    *)
(* the zero component, j(V)^p/j a unit of v otherwise, i.e. v(j(V)) = p v(j) *)
(* or p v(j(V)) = v(j) (no Galois-fixed hypothesis on Q is needed). Proof:   *)
(* c4 is a unit and disc lies in m; EC_VELU_C4_MULTIPLICATIVE and            *)
(* EC_VELU_DISC_UNIT_MULTIPLICATIVE give the unit ratios for c4(V) and       *)
(* disc(V); compare valuations by MRE_VAL and MRE_VAL_RULES.                 *)
let TATE_CUSP_CRITERION_JQUOT_VELU = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q v m p Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
        ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) q /\
        prime p /\ ~(p = 2) /\ ~(p = q) /\
        Q IN group_carrier
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) /\
        group_element_order
         (ec_group (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6)) Q = p
        ==> ~(ring_div k
               (ring_pow k
                 (ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3)
               (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))) IN v) /\
            (ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
             ==> ring_div k
                  (ring_div k
                    (ring_pow k
                      (ec_c4(ec_velu_quotient
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6)
                        (ec_summing_set
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                          Q ((p - 1) DIV 2)))) 3)
                    (ec_disc(ec_velu_quotient
                      (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                       ring_of_int k A4,ring_of_int k A6)
                      (ec_summing_set
                        (k,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                        Q ((p - 1) DIV 2)))))
                  (ring_pow k
                    (ring_div k
                      (ring_pow k
                        (ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)))
                        3)
                      (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))))
                    p) IN v /\
                 ~(ring_div k
                    (ring_div k
                      (ring_pow k
                        (ec_c4(ec_velu_quotient
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                          (ec_summing_set
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            Q ((p - 1) DIV 2)))) 3)
                      (ec_disc(ec_velu_quotient
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6)
                        (ec_summing_set
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                          Q ((p - 1) DIV 2)))))
                    (ring_pow k
                      (ring_div k
                        (ring_pow k
                          (ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)))
                          3)
                        (ring_of_int k
                          (ec_disc(integer_ring,A1,A2,A3,A4,A6))))
                      p) IN m)) /\
            (~ec_zero_component k (v,m) (A1,A2,A3,A4,A6) Q
             ==> ring_div k
                  (ring_pow k
                    (ring_div k
                      (ring_pow k
                        (ec_c4(ec_velu_quotient
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                          (ec_summing_set
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            Q ((p - 1) DIV 2)))) 3)
                      (ec_disc(ec_velu_quotient
                        (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                         ring_of_int k A4,ring_of_int k A6)
                        (ec_summing_set
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                          Q ((p - 1) DIV 2))))) p)
                  (ring_div k
                    (ring_pow k
                      (ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6))) 3)
                    (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))))
                 IN v /\
                 ~(ring_div k
                    (ring_pow k
                      (ring_div k
                        (ring_pow k
                          (ec_c4(ec_velu_quotient
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            (ec_summing_set
                              (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6)
                              Q ((p - 1) DIV 2)))) 3)
                        (ec_disc(ec_velu_quotient
                          (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                          (ec_summing_set
                            (k,ring_of_int k A1,ring_of_int k A2,
                             ring_of_int k A3,ring_of_int k A4,
                             ring_of_int k A6)
                            Q ((p - 1) DIV 2))))) p)
                    (ring_div k
                      (ring_pow k
                        (ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)))
                        3)
                      (ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))))
                   IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`] MRE_VAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `w:A->real`]
    MRE_VAL_RULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let r = CONJUNCTS th in
    LABEL_TAC "pw" (el 0 r) THEN LABEL_TAC "dv" (el 1 r) THEN
    LABEL_TAC "dvv" (el 2 r) THEN LABEL_TAC "dvm" (el 3 r)) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] EC_VELU_C4_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
                 `q:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `Q:(A#A)option`] EC_VELU_DISC_UNIT_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_disc
     (ec_velu_quotient
       ((k:A ring),ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
        ring_of_int k A4,ring_of_int k A6)
       (ec_summing_set
         ((k:A ring),ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         Q ((p - 1) DIV 2)))
     IN ring_carrier k`
  MP_TAC THENL
   [REWRITE_TAC[ec_velu_quotient; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC THEN MATCH_ACCEPT_TAC RING_SUM;
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_of_int k (ec_c4(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  ABBREV_TAC `d = ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6)):A` THEN
  ABBREV_TAC
   `C = ec_c4
       (ec_velu_quotient
         ((k:A ring),ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         (ec_summing_set
           ((k:A ring),ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
           Q ((p - 1) DIV 2))):A` THEN
  ABBREV_TAC
   `D = ec_disc
       (ec_velu_quotient
         ((k:A ring),ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6)
         (ec_summing_set
           ((k:A ring),ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
           Q ((p - 1) DIV 2))):A` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e0") (LABEL_TAC "ne0")) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k /\ ~(x = ring_0 k)
                      ==> (x IN v <=> &0 <= (w:A->real) x)`
   (LABEL_TAC "iv") THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier k /\ ~(x = ring_0 k)
                      ==> (x IN m <=> &0 < (w:A->real) x)`
   (LABEL_TAC "im") THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ (d:A) IN ring_carrier k /\
                (c:A) IN v /\ ~((c:A) IN m) /\ (d:A) IN m /\
                ~((d:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_of_int (k:A ring) (ec_c4(integer_ring,A1,A2,A3,A4,A6)) = (c:A)` THEN
    UNDISCH_TAC
     `ring_of_int (k:A ring) (ec_disc(integer_ring,A1,A2,A3,A4,A6)) =
      (d:A)` THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[RING_OF_INT; RING_OF_INT_EQ_0; INT_DIVIDES_ZERO] THEN
    MATCH_MP_TAC IN_SUBRING_INT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(C:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t x:A. s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c:A) = ring_0 k) /\ ~((C:A) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:A->real) c = &0 /\ (w:A->real) C = &0 /\
                &0 < (w:A->real) d`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "iv" (MP_TAC o SPEC `c:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "im" (MP_TAC o SPEC `c:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      USE_THEN "iv" (MP_TAC o SPEC `C:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "im" (MP_TAC o SPEC `C:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      USE_THEN "im" (MP_TAC o SPEC `d:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_pow k (c:A) 3) IN ring_carrier k /\
                ~((ring_pow k (c:A) 3) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_pow k (C:A) 3) IN ring_carrier k /\
                ~((ring_pow k (C:A) 3) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_pow k (d:A) p) IN ring_carrier k /\
                ~((ring_pow k (d:A) p) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(ring_div k (ring_pow k (c:A) 3) d) IN ring_carrier k /\
                ~((ring_div k (ring_pow k (c:A) 3) d) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_pow k (ring_div k (ring_pow k (c:A) 3) d) p) IN ring_carrier k /\
    ~((ring_pow k (ring_div k (ring_pow k (c:A) 3) d) p) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; RING_POW; FIELD_DIV_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    UNDISCH_TAC `&0 < (w:A->real) d` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `ec_zero_component (k:A ring) (v,m) (A1,A2,A3,A4,A6) (Q:(A#A)option)` THEN
  ASM_REWRITE_TAC[] THENL
   [REMOVE_THEN "ne0" (K ALL_TAC) THEN REMOVE_THEN "e0" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN `~((D:A) = ring_0 k)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `ring_div k (D:A) (ring_pow k d p) = ring_0 k`
         (fun th2 -> MP_TAC(CONJUNCT2 th) THEN REWRITE_TAC[th2] THEN
                     ASM_REWRITE_TAC[]) THEN
        ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; RING_0];
        MP_TAC th]) THEN
    SUBGOAL_THEN `(ring_div k (ring_pow k (C:A) 3) D) IN ring_carrier k /\
                  ~((ring_div k (ring_pow k (C:A) 3) D) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_div k (D:A) (ring_pow k d p)) IN ring_carrier k /\
                  ~((ring_div k (D:A) (ring_pow k d p)) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_DIV; RING_POW; FIELD_DIV_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    REAL_ARITH_TAC;
    REMOVE_THEN "e0" (K ALL_TAC) THEN REMOVE_THEN "ne0" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN `~((D:A) = ring_0 k)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `ring_div k (ring_pow k (D:A) p) d = ring_0 k`
         (fun th2 -> MP_TAC(CONJUNCT2 th) THEN REWRITE_TAC[th2] THEN
                     ASM_REWRITE_TAC[]) THEN
        ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_POW; RING_0;
                     INTEGRAL_DOMAIN_POW_EQ_0];
        MP_TAC th]) THEN
    SUBGOAL_THEN `(ring_div k (ring_pow k (C:A) 3) D) IN ring_carrier k /\
                  ~((ring_div k (ring_pow k (C:A) 3) D) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ring_pow k (ring_div k (ring_pow k (C:A) 3) D) p) IN ring_carrier k /\
      ~((ring_pow k (ring_div k (ring_pow k (C:A) 3) D) p) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_pow k (D:A) p) IN ring_carrier k /\
                  ~((ring_pow k (D:A) p) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(ring_div k (ring_pow k (D:A) p) d) IN ring_carrier k /\
                  ~((ring_div k (ring_pow k (D:A) p) d) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_DIV; RING_POW; FIELD_DIV_EQ_0;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    REAL_ARITH_TAC]);;

the_interface := tatecuspvelu_saved_interface;;
