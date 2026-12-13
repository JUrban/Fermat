(* ========================================================================= *)
(* Langlands-Tunnell, the annihilator: the statement                         *)
(* ANN_HOROCYCLE_PRINCIPAL_REAL (consumer: CBDANN7B_BASE_INVARIANCE of       *)
(* FLT/cbd_ann_lower_kernel.ml, at the place C over R).                      *)
(*                                                                           *)
(* The statement. k a number field whose only infinite place is real, a a    *)
(* nonzero integer of k that is an element of an annihilator of the level    *)
(* ul (a - 1 lies in the ideal mi, the principal level of mi in the finite   *)
(* adelic group lies in ul, a is positive at the real embeddings), f a pure  *)
(* test function of the level ul. Then the horocycle kernel                  *)
(* cbd_horocycle k f x (FLT/cbd_ann_defs.ml) does not change when its        *)
(* second argument is multiplied on the left by                              *)
(*   E0 = (prod_p E_p(diag(pu_p,1)^-h_p) * prod_v I_v(diag(1/v(a),1)))       *)
(*        * diag(a,1),                                                       *)
(* the element of ANN_HOROCYCLE_PRINCIPAL (FLT/                              *)
(* cbd_ann_horocycle_principal.ml): the first product over                   *)
(* the primes p of a, the second over the infinite places v, diag(a,1) the   *)
(* principal element. Against ANN_HOROCYCLE_PRINCIPAL there is no unit       *)
(* factorization with an accepted archimedean factor among the hypotheses,   *)
(* and the field has a real place.                                           *)
(*                                                                           *)
(* The general form (CBDANN2D_HOROCYCLE_PRINCIPAL_POSITIVE, 4a). k any       *)
(* number field, a a nonzero integer of k that is real and positive at       *)
(* every embedding, a - 1 in an ideal mi, ul a set that contains the         *)
(* principal level of mi in the finite adelic group, f any function on GL2   *)
(* of the adeles that is right invariant under ul: the same conclusion.      *)
(* The statement is this for the element of an annihilator: when the only    *)
(* infinite place is real, every embedding of k is real (PART 1), so a is    *)
(* real and positive at every embedding (4b, 4c).                            *)
(*                                                                           *)
(* The proof of the general form. E0 = diag(e,1) for the idele e = (zp zq)   *)
(* a, and the component of e at every prime q is a unit of the completed     *)
(* ring that is congruent to 1 modulo mi (CBDANN2C_PRIME_SUM,                *)
(* CBDANN2C_PLACE_SUM, CBDANN2C_ELEMENT of                                   *)
(* FLT/cbd_ann_horocycle_principal.ml, used as they are). New here:          *)
(* the component of e at an embedding s is s(a) / |s(a)| = 1, so the         *)
(* archimedean part of e is 1 (PART 3). So diag(e,1) = diag((1,xf),1) lies   *)
(* in the principal level of mi of the finite adelic group                   *)
(* (CBDANN2C_UNIT_COMPONENTS_LEVEL, CBDANN2_PRINCIPAL_LEVEL_DIAG), and a     *)
(* function psi that is left invariant under the unipotent matrices and      *)
(* right invariant under ul is left invariant under such a diagonal element  *)
(* (CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT of FLT/cbd_ann_finite.ml: the       *)
(* Iwasawa argument):                                                        *)
(* PART 2. For psi = cbd_horocycle k f x the two invariances are             *)
(* CBDANN2_HOROCYCLE_UNIPOTENT (for every f) and the right invariance of f   *)
(* under ul (CBDANN2C_HOROCYCLE_RIGHT_INVARIANT). No invariance under the    *)
(* archimedean maximal compact group is needed, and none is available in     *)
(* the statement (f has a weight on the right at the real place).            *)
(*                                                                           *)
(* Not used by the proof of the statement: the hypotheses cbd_level k s ul   *)
(* and (!p. p IN s ==> ~(a IN p)) (at a prime q of a the ideal mi is not     *)
(* inside q, so the congruence is empty there); of cbd_pure_test_fn only     *)
(* is_bi_invariant_under.                                                    *)
(*                                                                           *)
(* The file needs FLT/cbd_ann_horocycle_principal.ml (which loads            *)
(* cbd_ann_finite.ml), switches type_invention_error off before the needs    *)
(* line and on for its own text (the entry value is put back at the end),    *)
(* pins the numeral priorities after the needs line and restores the         *)
(* interface at the end.                                                     *)
(* Three type abbreviations are made for the text of the file and removed    *)
(* at its end.                                                               *)
(* ========================================================================= *)

let cbd_ann_horocycle_real_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_ann_horocycle_principal.ml";;
type_invention_error := true;;

let cbd_ann_horocycle_real_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Type abbreviations for the text of this file only (removed at its end):   *)
(* adeles, GL2 of the adeles, finite adeles.                                 *)

new_type_abbrev("ann2d_adl",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("ann2d_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("ann2d_fin",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* PART 1. General lemmas.                                                   *)
(*                                                                           *)
(* 1a. All infinite places of k are real exactly when all embeddings of k    *)
(* into the complex numbers are real.                                        *)
(* No hypothesis on k.                                                       *)
(* ------------------------------------------------------------------------- *)

let REAL_INFINITE_PLACES_EQ_INFINITE_PLACES = prove
 (`!k:A ring.
        real_infinite_places k = infinite_places k <=>
        real_embeddings k = complex_embeddings k`,
  GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `h:A->complex` THEN EQ_TAC THENL
     [REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `h:A->complex`]
        IN_REAL_INFINITE_PLACES_NORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `h:A->complex` THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[real_infinite_places; infinite_places]]);;

(* ------------------------------------------------------------------------- *)
(* 1b. The component of the 1 of the infinite adeles at an embedding.        *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_RING_1_EVAL = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k ==> ring_1(infinite_adele_ring k) s = Cx(&1)`,
  SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION_DEFINED]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The criterion for an idele with archimedean part 1. A function    *)
(* psi on GL2 of the adeles that is left invariant under the unipotent       *)
(* matrices and right invariant under a set ul that contains the principal   *)
(* level of mi in the finite adelic group is left invariant under diag(e,1)  *)
(* for every idele e with archimedean part 1 whose component at every prime  *)
(* is a unit congruent to 1 modulo mi: diag(e,1) = diag((1,xf),1) lies in    *)
(* that principal level (CBDANN2C_UNIT_COMPONENTS_LEVEL,                     *)
(* CBDANN2_PRINCIPAL_LEVEL_DIAG), and CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT   *)
(* applies. This is CBDANN2C_DIAGONAL_UNIT_INVARIANT without its hypothesis  *)
(* on the maximal compact group, for the ideles whose archimedean part is 1  *)
(* and not only of absolute value 1.                                         *)
(* ------------------------------------------------------------------------- *)

let CBDANN2D_DIAGONAL_FINITE_UNIT_INVARIANT = prove
 (`!(k:A ring) ul mi (psi:ann2d_gl->complex) (e:ann2d_adl) y.
        number_field k /\
        (!t m. t IN ring_carrier(adele_ring k) /\
               m IN group_carrier(general_linear_group(adele_ring k))
               ==> psi(ring_matrix_mul (adele_ring k)
                         (ring_mat2 (ring_1(adele_ring k)) t
                                    (ring_0(adele_ring k))
                                    (ring_1(adele_ring k))) m) = psi m) /\
        (!m u. m IN group_carrier(general_linear_group(adele_ring k)) /\
               u IN ul
               ==> psi(ring_matrix_mul (adele_ring k) m u) = psi m) /\
        adelic_principal_level k mi INTER finite_adelic_gl_subgroup k
        SUBSET ul /\
        ring_unit (adele_ring k) e /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
             ==> ?w. ring_unit
                       (adic_completion_ring (ring_of_integers k) q) w /\
                     SND e q =
                     ring_fractionate
                       (adic_completion_ring (ring_of_integers k) q)
                       {b | ring_regular
                              (adic_completion_ring (ring_of_integers k) q)
                              b} w /\
                     ring_sub (adic_completion_ring (ring_of_integers k) q) w
                       (ring_1 (adic_completion_ring (ring_of_integers k) q))
                     IN ideal_generated
                         (adic_completion_ring (ring_of_integers k) q)
                         (IMAGE (adic_completion_ring_map
                                   (ring_of_integers k) q) mi)) /\
        FST e = ring_1(infinite_adele_ring k) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> psi(ring_matrix_mul (adele_ring k)
                  (ring_mat2 e (ring_0(adele_ring k)) (ring_0(adele_ring k))
                             (ring_1(adele_ring k))) y) = psi y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  ABBREV_TAC `xf = SND (e:ann2d_adl)` THEN
  SUBGOAL_THEN
   `(e:ann2d_adl) = (ring_1(infinite_adele_ring (k:A ring)),xf)`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "xf" THEN USE_THEN "h7" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  USE_THEN "h5" (LABEL_TAC "xu" o CONJUNCT2 o
    REWRITE_RULE[adele_ring; RING_UNIT_PROD_RING]) THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:A->bool`; `xf:ann2d_fin`]
    CBDANN2C_UNIT_COMPONENTS_LEVEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    USE_THEN "h1" (fun h1 -> USE_THEN "xu" (fun xu ->
      LABEL_TAC "pl" (MATCH_MP CBDANN2_PRINCIPAL_LEVEL_DIAG
                        (CONJ h1 (CONJ xu th)))))) THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1(infinite_adele_ring (k:A ring)),(xf:ann2d_fin))
              (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k)) IN
    adelic_principal_level k mi INTER finite_adelic_gl_subgroup k`
  (LABEL_TAC "efin") THENL
   [REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM; DIMINDEX_2] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0] THEN
      ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
       `1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
        ==> (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`)) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; ARITH_EQ] THEN
      REWRITE_TAC[adele_ring; PROD_RING; FST]];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDANN2_DIAGONAL_PRINCIPAL_INVARIANT THEN
  MAP_EVERY EXISTS_TAC [`ul:ann2d_gl->bool`; `mi:A->bool`] THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* PART 3. The archimedean part of the idele of the statement. For zp with   *)
(* archimedean part 1 and zq with the component 1/|s(a)| at every embedding  *)
(* s, the archimedean part of (zp zq) a is 1 as soon as s(a) is real and     *)
(* positive for every embedding s: its component at s is s(a) / |s(a)| = 1.  *)
(* (CBDANN2C_ELEMENT gives the absolute value 1 without the positivity.)     *)
(* ------------------------------------------------------------------------- *)

let CBDANN2D_ELEMENT_ARCH = prove
 (`!(k:A ring) a (zp:ann2d_adl) (zq:ann2d_adl).
        a IN ring_carrier k /\
        ring_unit (adele_ring k) zp /\
        FST zp = ring_1(infinite_adele_ring k) /\
        ring_unit (adele_ring k) zq /\
        (!s. s IN complex_embeddings k ==> FST zq s = Cx(inv(norm(s a)))) /\
        (!s. s IN complex_embeddings k ==> real(s a) /\ &0 < Re(s a))
        ==> FST (ring_mul (adele_ring k) (ring_mul (adele_ring k) zp zq)
                          (adele_map k a)) =
            ring_1(infinite_adele_ring k)`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  ABBREV_TAC `xp = SND (zp:ann2d_adl)` THEN
  ABBREV_TAC `uq = FST (zq:ann2d_adl)` THEN
  ABBREV_TAC `xq = SND (zq:ann2d_adl)` THEN
  SUBGOAL_THEN
   `(zp:ann2d_adl) = (ring_1(infinite_adele_ring (k:A ring)),xp)`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "xp" THEN USE_THEN "h3" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(zq:ann2d_adl) = (uq,xq)` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["uq"; "xq"] THEN REWRITE_TAC[PAIR]; ALL_TAC] THEN
  USE_THEN "h4" (LABEL_TAC "uqu" o CONJUNCT1 o
    REWRITE_RULE[adele_ring; RING_UNIT_PROD_RING]) THEN
  SUBGOAL_THEN
   `uq IN ring_carrier(infinite_adele_ring (k:A ring)) /\
    infinite_adele_map k a IN ring_carrier(infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP]];
    ALL_TAC] THEN
  REWRITE_TAC[adele_map; adele_ring; PROD_RING] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST; SND] THEN
  ASM_SIMP_TAC[RING_MUL_LID] THEN
  MATCH_MP_TAC INFINITE_ADELE_EQ THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[RING_MUL; RING_1] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
    INFINITE_ADELE_EVAL_CLAUSES) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`uq:(A->complex)->complex`; `infinite_adele_map (k:A ring) a`] o
   CONJUNCT1) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  USE_THEN "h5" (fun th -> FIRST_ASSUM(fun se ->
    REWRITE_TAC[MATCH_MP th se])) THEN
  ASM_SIMP_TAC[infinite_adele_map; RESTRICTION;
               INFINITE_ADELE_RING_1_EVAL] THEN
  USE_THEN "h6" (MP_TAC o SPEC `s:A->complex`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rp")) THEN
  GEN_REWRITE_TAC LAND_CONV [REAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; GSYM CX_MUL; CX_INJ] THEN
  SUBGOAL_THEN `abs(Re((s:A->complex) a)) = Re(s a)` SUBST1_TAC THENL
   [USE_THEN "rp" MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN
  USE_THEN "rp" MP_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PART 4. The statement.                                                    *)
(*                                                                           *)
(* 4a. The general form: k any number field, a a nonzero integer of k that   *)
(* is real and positive at every embedding and congruent to 1 modulo an      *)
(* ideal mi, ul a set that contains the principal level of mi in the finite  *)
(* adelic group, f a function on GL2 of the adeles that is right invariant   *)
(* under ul. The proof follows that of ANN_HOROCYCLE_PRINCIPAL up to the     *)
(* idele e; then PART 3 and PART 2.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDANN2D_HOROCYCLE_PRINCIPAL_POSITIVE = prove
 (`!(k:A ring) a ul mi (f:ann2d_gl->complex) x y.
     number_field k /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     (!s. s IN complex_embeddings k ==> real(s a) /\ &0 < Re(s a)) /\
     ring_ideal (ring_of_integers k) mi /\
     ring_sub k a (ring_1 k) IN mi /\
     adelic_principal_level k mi INTER finite_adelic_gl_subgroup k
     SUBSET ul /\
     (!m u. m IN group_carrier(general_linear_group(adele_ring k)) /\
            u IN ul
            ==> f(ring_matrix_mul (adele_ring k) m u) = f m) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_horocycle k f x
           (ring_matrix_mul (adele_ring k)
              (group_mul (general_linear_group(adele_ring k))
                 (group_sum (general_linear_group(adele_ring k))
                    (cbd_ann_primes k a)
                    (\p. finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) p
                              (group_mul
                                 (general_linear_group
                                   (fraction_ring
                                     (adic_completion_ring
                                        (ring_of_integers k) p)))
                                 (group_zpow
                                    (general_linear_group
                                      (fraction_ring
                                        (adic_completion_ring
                                           (ring_of_integers k) p)))
                                    (ring_mat2
                                       (ring_fractionate
                                          (adic_completion_ring
                                             (ring_of_integers k) p)
                                          {b | ring_regular
                                                 (adic_completion_ring
                                                    (ring_of_integers k) p) b}
                                          (@wq. ring_irreducible
                                                  (adic_completion_ring
                                                     (ring_of_integers k) p)
                                                  wq))
                                       (ring_0
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_0
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_1
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p))))
                                    (-- &(num_of_int
                                           (dedekind_valuation
                                              (ring_of_integers k,k) I p a))))
                                 (group_zpow
                                    (general_linear_group
                                      (fraction_ring
                                        (adic_completion_ring
                                           (ring_of_integers k) p)))
                                    (ring_mat2
                                       (ring_1
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_0
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_0
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_fractionate
                                          (adic_completion_ring
                                             (ring_of_integers k) p)
                                          {b | ring_regular
                                                 (adic_completion_ring
                                                    (ring_of_integers k) p) b}
                                          (@wq. ring_irreducible
                                                  (adic_completion_ring
                                                     (ring_of_integers k) p)
                                                  wq)))
                                    (&0))))))
                 (group_sum (general_linear_group(adele_ring k))
                    (infinite_places k)
                    (\v. arch_gl_incl_at k v
                           (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0))
                                      (Cx(&1))))))
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_map (adele_map k)
                    (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                 y)) =
         cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` (LABEL_TAC "ak") THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (adele_map (k:A ring) a)`
  (LABEL_TAC "du") THENL
   [MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  (* The two invariances of psi = cbd_horocycle k f x; the second under the  *)
  (* elements of ul that lie in GL2 of the adeles.                           *)
  SUBGOAL_THEN
   `!t m. t IN ring_carrier(adele_ring (k:A ring)) /\
          m IN group_carrier(general_linear_group(adele_ring k))
          ==> cbd_horocycle k (f:ann2d_gl->complex) x
                (ring_matrix_mul (adele_ring k)
                   (ring_mat2 (ring_1(adele_ring k)) t
                              (ring_0(adele_ring k))
                              (ring_1(adele_ring k))) m) =
              cbd_horocycle k f x m`
  (LABEL_TAC "pL") THENL
   [MAP_EVERY X_GEN_TAC [`t:ann2d_adl`; `z0:ann2d_gl`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CBDANN2_HOROCYCLE_UNIPOTENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m u. m IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
          u IN ul INTER group_carrier(general_linear_group(adele_ring k))
          ==> cbd_horocycle k (f:ann2d_gl->complex) x
                (ring_matrix_mul (adele_ring k) m u) =
              cbd_horocycle k f x m`
  (LABEL_TAC "pR1") THENL
   [MAP_EVERY X_GEN_TAC [`z0:ann2d_gl`; `u:ann2d_gl`] THEN
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    MATCH_MP_TAC CBDANN2C_HOROCYCLE_RIGHT_INVARIANT THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:ann2d_gl` THEN DISCH_TAC THEN
    USE_THEN "h8" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adelic_principal_level (k:A ring) mi INTER finite_adelic_gl_subgroup k
    SUBSET
    (ul:ann2d_gl->bool) INTER
    group_carrier(general_linear_group(adele_ring k))`
  (LABEL_TAC "sub") THENL
   [SUBGOAL_THEN
     `finite_adelic_gl_subgroup (k:A ring) SUBSET
      (group_carrier(general_linear_group(adele_ring k)):ann2d_gl->bool)`
    MP_TAC THENL
     [REWRITE_TAC[SUBSET; finite_adelic_gl_subgroup; IN_ELIM_THM] THEN
      SIMP_TAC[];
      USE_THEN "h7" MP_TAC THEN SET_TAC[]];
    ALL_TAC] THEN
  (* The product over the primes of a.                                       *)
  MP_TAC(ISPECL [`k:A ring`; `a:A`] CBDANN2C_ANN_PRIMES) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pfin") (CONJUNCTS_THEN2
   (LABEL_TAC "ppr") (LABEL_TAC "pmem"))) THEN
  W(fun (asl,gl) ->
     let pq = lhand(rand(lhand gl)) in
     let fam = rand(lhand pq) in
     let p,body = dest_abs fam in
     let m = mk_abs(p,rand(rand body)) in
     MP_TAC(BETA_RULE(ISPECL
      [`k:A ring`; `cbd_ann_primes (k:A ring) a`; m] CBDANN2C_PRIME_SUM))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "ppr" (MP_TAC o SPEC `p:A->bool`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDANN2C_UNIFORMIZER) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[CBDANN2C_DIAG1_ZPOW_NEG] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; IN_GENERAL_LINEAR_GROUP_MAT2_UPPER;
                RING_0; RING_UNIT_1] THEN
    MATCH_MP_TAC RING_UNIT_INV THEN MATCH_MP_TAC RING_UNIT_POW THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:ann2d_adl` (CONJUNCTS_THEN2
   (LABEL_TAC "pe") (CONJUNCTS_THEN2 (LABEL_TAC "zpu") (CONJUNCTS_THEN2
    (LABEL_TAC "zpf") (LABEL_TAC "zpq"))))) THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k})
        ==> SND (zp:ann2d_adl) q =
            if a IN q
            then ring_inv
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) q))
                  (ring_pow
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) q))
                    (ring_fractionate
                       (adic_completion_ring (ring_of_integers k) q)
                       {b | ring_regular
                              (adic_completion_ring
                                 (ring_of_integers k) q) b}
                       (@wq. ring_irreducible
                               (adic_completion_ring
                                  (ring_of_integers k) q) wq))
                    (num_of_int
                      (dedekind_valuation (ring_of_integers k,k) I q a)))
            else ring_1 (fraction_ring
                          (adic_completion_ring
                             (ring_of_integers k) q))`
  (LABEL_TAC "zpq2") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    USE_THEN "zpq" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "pmem" (MP_TAC o SPEC `q:A->bool`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] CBDANN2C_UNIFORMIZER) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[CBDANN2C_DIAG1_ZPOW_NEG; RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  (* The product over the infinite places.                                   *)
  MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `\v:A->real. inv(v (a:A))`]
    CBDANN2C_PLACE_SUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `a:A`] INFINITE_PLACES_POS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[REAL_INV_EQ_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zq:ann2d_adl` (CONJUNCTS_THEN2
   (LABEL_TAC "qe") (CONJUNCTS_THEN2 (LABEL_TAC "zqu") (CONJUNCTS_THEN2
    (LABEL_TAC "zqs") (LABEL_TAC "zqf"))))) THEN
  (* The principal element.                                                  *)
  SUBGOAL_THEN
   `ring_matrix_map (adele_map (k:A ring))
      (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)) =
    ring_mat2 (adele_map k a) (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k))`
  (LABEL_TAC "dge") THENL
   [MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [RING_MATRIX_MAP_MAT2; MATCH_MP RING_HOMOMORPHISM_0 th;
      MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  USE_THEN "pe" SUBST1_TAC THEN USE_THEN "qe" SUBST1_TAC THEN
  USE_THEN "dge" SUBST1_TAC THEN
  (* The element is diag(e,1), e = (zp zq) a.                                *)
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (group_mul (general_linear_group(adele_ring k))
         (ring_mat2 (zp:ann2d_adl) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k)))
         (ring_mat2 (zq:ann2d_adl) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k))))
      (ring_matrix_mul (adele_ring k)
         (ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring k)))
         (y:ann2d_gl)) =
    ring_matrix_mul (adele_ring k)
      (ring_mat2
         (ring_mul (adele_ring k) (ring_mul (adele_ring k) zp zq)
                   (adele_map k a))
         (ring_0(adele_ring k)) (ring_0(adele_ring k))
         (ring_1(adele_ring k))) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[CBDANN2_GL_MUL] THEN
    SUBGOAL_THEN
     `ring_mat2 (zp:ann2d_adl) (ring_0(adele_ring (k:A ring)))
                (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_mat2 (zq:ann2d_adl) (ring_0(adele_ring k))
                (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k)) /\
      ring_mat2 (adele_map k a) (ring_0(adele_ring k))
                (ring_0(adele_ring k)) (ring_1(adele_ring k)) IN
      group_carrier(general_linear_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0;
                      RING_UNIT_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_DIAGONAL; RING_UNIT_IN_CARRIER;
                 RING_0; RING_1; RING_MUL; RING_MUL_RZERO; RING_MUL_LZERO;
                 RING_MUL_LID; RING_MUL_RID];
    ALL_TAC] THEN
  (* The idele e: a unit, congruent to 1 modulo mi at every prime            *)
  (* (CBDANN2C_ELEMENT), with archimedean part 1 (PART 3); then PART 2.      *)
  MP_TAC(ISPECL [`k:A ring`; `mi:A->bool`; `a:A`; `zp:ann2d_adl`;
                 `zq:ann2d_adl`] CBDANN2C_ELEMENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eeu") (CONJUNCTS_THEN2
   (LABEL_TAC "eeq") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `zp:ann2d_adl`; `zq:ann2d_adl`]
    CBDANN2D_ELEMENT_ARCH) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "eea") THEN
  MATCH_MP_TAC CBDANN2D_DIAGONAL_FINITE_UNIT_INVARIANT THEN
  MAP_EVERY EXISTS_TAC
   [`(ul:ann2d_gl->bool) INTER
     group_carrier(general_linear_group(adele_ring (k:A ring)))`;
    `mi:A->bool`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* 4b. When the only infinite place of k is real, every embedding of k is    *)
(* real (1a), and an element of an annihilator is real and positive at       *)
(* every embedding (the last clause of cbd_annihilator_element).             *)
(* ------------------------------------------------------------------------- *)

let CBDANN2D_EMBEDDINGS_REAL_POSITIVE = prove
 (`!(k:A ring) (ul:ann2d_gl->bool) mi a.
        (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
        cbd_annihilator_element k ul mi a
        ==> !s. s IN complex_embeddings k ==> real(s a) /\ &0 < Re(s a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `v:A->real` STRIP_ASSUME_TAC)
   (MP_TAC o REWRITE_RULE[cbd_annihilator_element])) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ai" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "a7" (el 6 (CONJUNCTS th))) THEN
  SUBGOAL_THEN `real_embeddings (k:A ring) = complex_embeddings k`
  (LABEL_TAC "re") THENL
   [MP_TAC(ISPEC `k:A ring` REAL_INFINITE_PLACES_EQ_INFINITE_PLACES) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(CONJUNCT1(ISPEC `k:A ring`
      REAL_COMPLEX_INFINITE_PLACES_SUBSET)) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(v:A->real) IN real_infinite_places k` THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    CONJ_TAC THENL
     [MP_TAC(CONJUNCT2(REWRITE_RULE[real_embeddings; IN_ELIM_THM] th)) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "ai" ACCEPT_TAC;
      USE_THEN "a7" MATCH_MP_TAC THEN ACCEPT_TAC th]));;

(* ------------------------------------------------------------------------- *)
(* 4c. ANN_HOROCYCLE_PRINCIPAL_REAL: 4a for the element of an annihilator    *)
(* (the ideal, the level and the congruence from cbd_annihilator_element,    *)
(* the positivity by 4b) and a pure test function of the level (right        *)
(* invariant under it).                                                      *)
(* ------------------------------------------------------------------------- *)

let ANN_HOROCYCLE_PRINCIPAL_REAL = prove
 (`!(k:A ring) a ul s mi s1
   (f:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex) x y.
     number_field k /\
     (?v. infinite_places k = {v} /\ v IN real_infinite_places k) /\
     a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
     cbd_level k s ul /\ cbd_annihilator_element k ul mi a /\
     (!p. p IN s ==> ~(a IN p)) /\
     cbd_pure_test_fn k (cbd_ktypes k) ul s1 f /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     y IN group_carrier(general_linear_group(adele_ring k))
     ==> cbd_horocycle k f x
           (ring_matrix_mul (adele_ring k)
              (group_mul (general_linear_group(adele_ring k))
                 (group_sum (general_linear_group(adele_ring k))
                    (cbd_ann_primes k a)
                    (\p. finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) p
                              (group_mul
                                 (general_linear_group
                                   (fraction_ring
                                     (adic_completion_ring
                                        (ring_of_integers k) p)))
                                 (group_zpow
                                    (general_linear_group
                                      (fraction_ring
                                        (adic_completion_ring
                                           (ring_of_integers k) p)))
                                    (ring_mat2
                                       (ring_fractionate
                                          (adic_completion_ring
                                             (ring_of_integers k) p)
                                          {b | ring_regular
                                                 (adic_completion_ring
                                                    (ring_of_integers k) p) b}
                                          (@wq. ring_irreducible
                                                  (adic_completion_ring
                                                     (ring_of_integers k) p)
                                                  wq))
                                       (ring_0
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_0
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_1
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p))))
                                    (-- &(num_of_int
                                           (dedekind_valuation
                                              (ring_of_integers k,k) I p a))))
                                 (group_zpow
                                    (general_linear_group
                                      (fraction_ring
                                        (adic_completion_ring
                                           (ring_of_integers k) p)))
                                    (ring_mat2
                                       (ring_1
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_0
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_0
                                         (fraction_ring
                                           (adic_completion_ring
                                              (ring_of_integers k) p)))
                                       (ring_fractionate
                                          (adic_completion_ring
                                             (ring_of_integers k) p)
                                          {b | ring_regular
                                                 (adic_completion_ring
                                                    (ring_of_integers k) p) b}
                                          (@wq. ring_irreducible
                                                  (adic_completion_ring
                                                     (ring_of_integers k) p)
                                                  wq)))
                                    (&0))))))
                 (group_sum (general_linear_group(adele_ring k))
                    (infinite_places k)
                    (\v. arch_gl_incl_at k v
                           (ring_mat2 (Cx(inv(v a))) (Cx(&0)) (Cx(&0))
                                      (Cx(&1))))))
              (ring_matrix_mul (adele_ring k)
                 (ring_matrix_map (adele_map k)
                    (ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)))
                 y)) =
         cbd_horocycle k f x y`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h6" (MP_TAC o REWRITE_RULE[cbd_annihilator_element]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "a6") (K ALL_TAC))))))) THEN
  USE_THEN "h8" (LABEL_TAC "bi" o REWRITE_RULE[is_bi_invariant_under] o
                 el 4 o CONJUNCTS o REWRITE_RULE[cbd_pure_test_fn]) THEN
  MATCH_MP_TAC CBDANN2D_HOROCYCLE_PRINCIPAL_POSITIVE THEN
  MAP_EVERY EXISTS_TAC [`ul:ann2d_gl->bool`; `mi:A->bool`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC CBDANN2D_EMBEDDINGS_REAL_POSITIVE THEN
    MAP_EVERY EXISTS_TAC [`ul:ann2d_gl->bool`; `mi:A->bool`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`z:ann2d_gl`; `u:ann2d_gl`] THEN STRIP_TAC THEN
    USE_THEN "bi" (MP_TAC o SPECL [`u:ann2d_gl`; `z:ann2d_gl`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[CBDANN2_GL_MUL] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type         *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "ann2d_adl";;
remove_type_abbrev "ann2d_gl";;
remove_type_abbrev "ann2d_fin";;

the_interface := cbd_ann_horocycle_real_saved_interface;;
type_invention_error := cbd_ann_horocycle_real_saved_tie;;
