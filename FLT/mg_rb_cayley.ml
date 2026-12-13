(* ========================================================================= *)
(* The quadratic equation of the Frobenius elements at the good primes on    *)
(* the torsion of a Hecke module at a maximal ideal m: when T_l = a_l(E)     *)
(* modulo m outside a finite set of primes, a Frobenius element f at a       *)
(* place over ANY prime q <> p of good reduction of the curve satisfies      *)
(* f f x - a_q(E) (f x) + q x = 0 on the m-torsion. No irreducibility of     *)
(* the p-torsion of the curve and no oddness of p are asked: the theorem     *)
(* CAYLEY_HAMILTON_FORALL_OF_FROBENIUS_QUADRATIC_OF_DENSE (FLT/              *)
(* modcurve_cayleydense.ml) is applied to the representation of the          *)
(* p-torsion of the curve with coefficients in the residue field of m, and   *)
(* its antecedents are established as in the proof of                        *)
(* EXISTS_TORSION_EMBEDDING_OF_CONGRUENCES (FLT/torsionembedding.ml),        *)
(* whose steps are repeated here without the parts on the irreducibility     *)
(* and on the complex conjugation. With the quadratic equation of the Hecke  *)
(* module itself this makes T_q act as a_q(E) on the m-torsion at the good   *)
(* primes q outside N p. Three theorems, no definitions, no premise.         *)
(* The numeral priorities are pinned after the needs lines; the interface is *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_rb_cayley_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
needs "FLT/torsionembedding.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckeqcoeffap.ml";;

let mg_rb_cayley_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

let EC_FROBENIUS_QUADRATIC_ON_HECKE_TORSION = prove
 (`!(K:A ring) (G:B group) (e:((num->num)->int)->B->B) (act:(A->A)->B->B)
    N p A1 A2 A3 A4 A6 (m:((num->num)->int)->bool) (s:num->bool)
    q (vq:A->bool) (wq:A->bool) (fq:A->A) (x0:B).
        algebraically_closed_field K /\ ring_char K = 0 /\
        galois_extension(subfield_generated K {},K) I /\
        group_module hecke_alg
          (galois_group(subfield_generated K {},K) I) (G,e) act /\
        ~(N = 0) /\ prime p /\
        torsion_frobenius_quadratic (subfield_generated K {},K) I N p
          (G,e) act /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        maximal_ideal hecke_alg m /\ ring_of_num hecke_alg p IN m /\
        FINITE s /\
        (!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (A1,A2,A3,A4,A6) l
             ==> ring_sub hecke_alg (hecke_gen l)
                   (ring_of_int hecke_alg (ec_ap (A1,A2,A3,A4,A6) l)) IN m) /\
        (?F0. F0 IN finite_galois_subfields
                    (subfield_generated K {},K) I /\
             !g. g IN group_carrier
                        (galois_group(subfield_generated K {},K) I) /\
                 (!x. x IN F0 ==> g x = x)
                 ==> !y. y IN hecke_torsion (G,e) m ==> act g y = y) /\
        prime q /\ ~(q = p) /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
        valuation_lies_over K (vq,wq) q /\
        is_frobenius_at (subfield_generated K {},K) I (vq,wq) q fq /\
        x0 IN hecke_torsion (G,e) m
        ==> group_mul G
              (group_div G (act fq (act fq x0))
                 (e (ring_of_int hecke_alg (ec_ap (A1,A2,A3,A4,A6) q))
                    (act fq x0)))
              (e (ring_of_num hecke_alg q) x0) = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`K:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
      `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`]
     GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`]
     EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  SUBGOAL_THEN `ring_ideal hecke_alg (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field (quotient_ring hecke_alg (m:((num->num)->int)->bool))`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (quotient_ring hecke_alg (m:((num->num)->int)->bool))
      = p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hecke_alg`; `m:((num->num)->int)->bool`; `p:num`]
      RING_CHAR_QUOTIENT_RING_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `prime p`)) THEN
    REWRITE_TAC[prime] THEN
    ASM_SMT_TAC[RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(integer_mod_ring p,(quotient_ring hecke_alg
      (m:((num->num)->int)->bool)))
                  (ring_of_int (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism((galois_group(subfield_generated (K:A ring) {},K)
     I),general_linear_group(integer_mod_ring p)) (ec_galois_rep
       (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
       `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`;
                   `P:(A#A)option`; `Q:(A#A)option`]
      EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[I_THM; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism((galois_group(subfield_generated (K:A ring) {},K)
     I),general_linear_group (quotient_ring hecke_alg
       (m:((num->num)->int)->bool))) (\g:A->A. ring_matrix_map (ring_of_int
       (quotient_ring hecke_alg (m:((num->num)->int)->bool))) ((ec_galois_rep
       (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `integer_mod_ring p` THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC `s' = (s:num->bool) UNION {l | l <= N * p} UNION
                   {l | &l <= abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))}` THEN
  SUBGOAL_THEN `FINITE(s':num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s'" THEN ASM_REWRITE_TAC[FINITE_UNION; FINITE_NUMSEG_LE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{l:num | l <=
        num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN s') ==> ~(l divides N * p) /\
        ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ~(l = p) /\
        ~(l IN s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN EXPAND_TAC "s'" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM; NOT_LE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
      ASM_REWRITE_TAC[INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `N * p < (p:num)` THEN REWRITE_TAC[NOT_LT] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(p:num) = 1 * p`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. ring_of_int (quotient_ring hecke_alg
      (m:((num->num)->int)->bool)) (x rem &p) = ring_of_int (quotient_ring
      hecke_alg (m:((num->num)->int)->bool)) x`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV) o
      (fun th -> [SYM th]) o
      check (fun th -> concl th = `ring_char (quotient_ring hecke_alg
          (m:((num->num)->int)->bool)) = p`)) THEN
    REWRITE_TAC[RING_OF_INT_REM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(hecke_alg,(quotient_ring hecke_alg
      (m:((num->num)->int)->bool)))
                  (ring_coset hecke_alg (m:((num->num)->int)->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l v w f. prime l /\ ~(l IN s') /\ valuation_lies_over K (v,w) l /\
              is_frobenius_at (subfield_generated (K:A ring) {},K) I
                  (v,w) l f
              ==> ring_coset hecke_alg m (hecke_gen l) =
                  ring_matrix_trace (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool)) ((\g:A->A. ring_matrix_map
                      (ring_of_int (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool))) ((ec_galois_rep
                      (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K
                      A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g)) f) /\
                  ring_coset hecke_alg m (ring_of_num hecke_alg l) =
                  ring_matrix_det (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool)) ((\g:A->A. ring_matrix_map
                      (ring_of_int (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool))) ((ec_galois_rep
                      (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K
                      A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g)) f)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~((l:num) divides N * p) /\
      ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
      ~(l = p) /\ ~(l IN (s:num->bool))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->A) IN group_carrier (galois_group(subfield_generated
        (K:A ring) {},K) I)` ASSUME_TAC THENL
     [UNDISCH_TAC `is_frobenius_at (subfield_generated (K:A ring) {},K)
         I (v:A->bool,w:A->bool) l
                     (f:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `l:num`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`; `v:A->bool`; `w:A->bool`; `f:A->A`]
      EC_GALOIS_REP_FROBENIUS) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (integer_mod_ring p) ((ec_galois_rep
        (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (f:A->A))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP] THEN
    SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`hecke_alg`; `m:((num->num)->int)->bool`;
                     `hecke_gen l`;
                     `ring_of_int hecke_alg (ec_ap(A1,A2,A3,A4,A6) l)`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_OF_INT; ec_good_prime_for] THEN DISCH_TAC THEN
      FIRST_ASSUM(REWRITE_TAC o
        (fun th -> [MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) o
        check (fun th -> rator(concl th) = `ring_homomorphism
          (hecke_alg,(quotient_ring hecke_alg (m:((num->num)->int)->bool)))`))
              THEN
      ASM_SIMP_TAC[ec_ap; ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN
      MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
          (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
          (m:((num->num)->int)->bool))`;
                     `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K
                         A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (f:A->A)`] RING_MATRIX_TRACE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(REWRITE_TAC o
        (fun th -> [GSYM RING_OF_INT_OF_NUM;
                    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) o
        check (fun th -> rator(concl th) = `ring_homomorphism
          (hecke_alg,(quotient_ring hecke_alg (m:((num->num)->int)->bool)))`))
              THEN
      MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
          (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
          (m:((num->num)->int)->bool))`;
                     `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K
                         A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (f:A->A)`] RING_MATRIX_DET_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
      `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`]
    EC_GALOIS_REP_FINITE_LEVEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[I_THM; PRIME_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_finite_level; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (K:A ring) {}`; `K:A
      ring`; `s0:A->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (K:A ring) {}`; `K:A
      ring`; `e1:A->bool`; `F0:A->bool`]
    FINITE_GALOIS_SUBFIELDS_UPPER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frobenius_power_dense K s'
     {g | g IN group_carrier (galois_group(subfield_generated (K:A ring)
         {},K) I) /\
          ring_matrix_map (ring_of_int (quotient_ring hecke_alg
              (m:((num->num)->int)->bool))) ((ec_galois_rep (K,ring_of_int K
              A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g) =
          group_id(general_linear_group (quotient_ring hecke_alg
              (m:((num->num)->int)->bool))) /\
          !y. y IN hecke_torsion (G:B group,e:((num->num)->int)->B->B) m
              ==> (act:(A->A)->B->B) g y = y}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FROBENIUS_POWER_DENSE_OF_LE_KER THEN
    EXISTS_TAC `e2:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `g:A->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(!x:A. x IN s0 ==> g x = x) /\ (!x:A. x IN F0 ==> g x = x)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`!x:A. x IN e2 ==> (g:A->A) x = x`; `(s0:A->bool) SUBSET e1`;
        `(e1:A->bool) SUBSET e2`; `(F0:A->bool) SUBSET e2`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K
           A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (g:A->A) =
     group_id(general_linear_group(integer_mod_ring p))`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_1 THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l:num. prime l /\ ~(l IN s') ==> ~(l divides (N:num) * p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!l. prime l /\ ~(l IN s') ==> ~(l divides N * p) /\
          ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ~(l = p) /\
          ~(l IN s)` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fq:A->A) IN group_carrier (galois_group(subfield_generated
      (K:A ring) {},K) I)` ASSUME_TAC THENL
   [UNDISCH_TAC `is_frobenius_at (subfield_generated (K:A ring) {},K)
       I (vq:A->bool,wq:A->bool) q (fq:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* Every element of the Galois group satisfies its characteristic         *)
  (* equation on the m-torsion; the element fq and the class x0.            *)
  MP_TAC(ISPECL [`K:A ring`; `G:B group`; `e:((num->num)->int)->B->B`;
                 `act:(A->A)->B->B`; `N:num`; `p:num`;
                 `m:((num->num)->int)->bool`;
                 `(\g:A->A. ring_matrix_map
                     (ring_of_int (quotient_ring hecke_alg
                     (m:((num->num)->int)->bool))) ((ec_galois_rep
                     (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K
                     A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g))`; `s':num->bool`]
    CAYLEY_HAMILTON_FORALL_OF_FROBENIUS_QUADRATIC_OF_DENSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`fq:A->A`; `x0:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RING_OF_INT; RING_OF_NUM] THEN
  (* Trace and determinant of fq on the p-torsion of the curve.             *)
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ec_good_prime_for] o
    check (fun th -> concl th = `ec_good_prime_for (A1,A2,A3,A4,A6) q`)) THEN
  MP_TAC(ISPECL [`K:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `vq:A->bool`; `wq:A->bool`; `fq:A->A`]
    EC_GALOIS_REP_FROBENIUS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (integer_mod_ring p) ((ec_galois_rep
      (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (fq:A->A))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    ALL_TAC] THEN
  FIRST_ASSUM(REWRITE_TAC o
    (fun th -> [GSYM RING_OF_INT_OF_NUM;
                MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) o
    check (fun th -> rator(concl th) = `ring_homomorphism
      (hecke_alg,(quotient_ring hecke_alg (m:((num->num)->int)->bool)))`))
          THEN
  ASM_SIMP_TAC[ec_ap; ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
      (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
      (m:((num->num)->int)->bool))`;
                 `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K
                     A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (fq:A->A)`] RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
      (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
      (m:((num->num)->int)->bool))`;
                 `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K
                     A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (fq:A->A)`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A cancellation in a group.                                                *)
(* ------------------------------------------------------------------------- *)

let GROUP_DIV_EQ_ID_OF_MUL_EQ_ID = prove
 (`!G (a:A) b c d.
        a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\
        group_mul G (group_div G a b) d = group_id G /\
        group_mul G (group_mul G a (group_inv G c)) d = group_id G
        ==> group_div G c b = group_id G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `group_div G (a:A) b`; `group_mul G (a:A) (group_inv G c)`;
    `d:A`] GROUP_MUL_RCANCEL) THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; GROUP_INV] THEN
  REWRITE_TAC[group_div] THEN
  ASM_SIMP_TAC[GROUP_MUL_LCANCEL; GROUP_INV] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator at a good prime q outside N p acts on the m-torsion    *)
(* as a_q(E): the quadratic equation above and the one of the Hecke module   *)
(* (torsion_frobenius_quadratic) at a Frobenius element f at a place over    *)
(* q, at the class act (f^-1) y.                                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_TORSION_EIGENVALUE_AT_GOOD_PRIME = prove
 (`!(K:A ring) (G:B group) (e:((num->num)->int)->B->B) (act:(A->A)->B->B)
    N p A1 A2 A3 A4 A6 (m:((num->num)->int)->bool) (s:num->bool) q (y:B).
        algebraically_closed_field K /\ ring_char K = 0 /\
        galois_extension(subfield_generated K {},K) I /\
        group_module hecke_alg
          (galois_group(subfield_generated K {},K) I) (G,e) act /\
        ~(N = 0) /\ prime p /\
        torsion_frobenius_quadratic (subfield_generated K {},K) I N p
          (G,e) act /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        maximal_ideal hecke_alg m /\ ring_of_num hecke_alg p IN m /\
        FINITE s /\
        (!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (A1,A2,A3,A4,A6) l
             ==> ring_sub hecke_alg (hecke_gen l)
                   (ring_of_int hecke_alg (ec_ap (A1,A2,A3,A4,A6) l)) IN m) /\
        (?F0. F0 IN finite_galois_subfields
                    (subfield_generated K {},K) I /\
             !g. g IN group_carrier
                        (galois_group(subfield_generated K {},K) I) /\
                 (!x. x IN F0 ==> g x = x)
                 ==> !y. y IN hecke_torsion (G,e) m ==> act g y = y) /\
        prime q /\ ~(q = p) /\ ~(q divides N) /\
        ec_good_prime_for (A1,A2,A3,A4,A6) q /\
        y IN hecke_torsion (G,e) m
        ==> e (ring_sub hecke_alg (hecke_gen q)
                (ring_of_int hecke_alg (ec_ap (A1,A2,A3,A4,A6) q))) y =
            group_id G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  (* A place over q and a Frobenius element f at it. *)
  MP_TAC(ISPECL [`K:A ring`; `q:num`] VALUATION_LIES_OVER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_TAC `mm:A->bool`)) THEN
  MP_TAC(ISPECL [`K:A ring`; `q:num`; `v:A->bool`; `mm:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->A`) THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier (galois_group (subfield_generated (K:A ring) {},K) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated (K:A ring) {},K) I
        (v:A->bool,mm:A->bool) q (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* The laws of the action; the class y and the ideal m. *)
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mod") (CONJUNCTS_THEN2
   (LABEL_TAC "acar") (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2
    (LABEL_TAC "amul") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "azero")
      (LABEL_TAC "asmul")))))))) THEN
  SUBGOAL_THEN
   `(y:B) IN group_carrier G /\
    (!t. t IN m ==> (e:((num->num)->int)->B->B) t y = group_id G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:B) IN hecke_torsion (G,e) m` THEN
    REWRITE_TAC[hecke_torsion; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:(num->num)->int. t IN m ==> t IN ring_carrier hecke_alg`
  (LABEL_TAC "msub") THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET o
      MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  (* The class x0 = act (f^-1) y of the m-torsion, with act f x0 = y. *)
  ABBREV_TAC
   `x0:B = (act:(A->A)->B->B)
             (group_inv (galois_group (subfield_generated (K:A ring) {},K) I)
                (f:A->A)) y` THEN
  SUBGOAL_THEN
   `group_inv (galois_group (subfield_generated (K:A ring) {},K) I)
      (f:A->A) IN
    group_carrier (galois_group (subfield_generated K {},K) I)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(x0:B) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN USE_THEN "acar" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x0:B) IN hecke_torsion (G,e) m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN
    X_GEN_TAC `t:(num->num)->int` THEN DISCH_TAC THEN EXPAND_TAC "x0" THEN
    USE_THEN "asmul" (MP_TAC o SPECL
     [`group_inv (galois_group (subfield_generated (K:A ring) {},K) I)
         (f:A->A)`; `t:(num->num)->int`; `y:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `(e:((num->num)->int)->B->B) t y = group_id G`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "azero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(act:(A->A)->B->B) f x0 = y` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN
    REMOVE_THEN "amul" (MP_TAC o SPECL
     [`f:A->A`;
      `group_inv (galois_group (subfield_generated (K:A ring) {},K) I)
         (f:A->A)`; `y:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_MUL_RINV];
    ALL_TAC] THEN
  (* The two quadratic equations at x0. *)
  MP_TAC(ISPECL
   [`K:A ring`; `G:B group`; `e:((num->num)->int)->B->B`;
    `act:(A->A)->B->B`; `N:num`; `p:num`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`; `m:((num->num)->int)->bool`; `s:num->bool`;
    `q:num`; `v:A->bool`; `mm:A->bool`; `f:A->A`; `x0:B`]
    EC_FROBENIUS_QUADRATIC_ON_HECKE_TORSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "mod" (fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_OF_NUM_SMUL th]) THEN
  DISCH_THEN(LABEL_TAC "ch") THEN
  SUBGOAL_THEN `group_pow G (x0:B) p = group_id G` ASSUME_TAC THENL
   [USE_THEN "mod" (MP_TAC o SPECL [`p:num`; `x0:B`] o
      MATCH_MP MODULE_OF_NUM_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `(x0:B) IN hecke_torsion (G,e) m` THEN
    REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`q:num`; `v:A->bool`; `mm:A->bool`; `f:A->A`; `x0:B`] o
    GEN_REWRITE_RULE I [torsion_frobenius_quadratic]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME] THEN
    EXISTS_TAC `1` THEN ASM_REWRITE_TAC[EXP_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fq") THEN
  (* The cancellation. *)
  SUBGOAL_THEN
   `hecke_gen q IN ring_carrier hecke_alg /\
    ring_of_int hecke_alg (ec_ap (A1,A2,A3,A4,A6) q) IN
    ring_carrier hecke_alg`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INT] THEN
    ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "mod" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th]) THEN
  MATCH_MP_TAC GROUP_DIV_EQ_ID_OF_MUL_EQ_ID THEN
  MAP_EVERY EXISTS_TAC
   [`(act:(A->A)->B->B) f y`; `group_pow G (x0:B) q`] THEN
  USE_THEN "mod" (fun th ->
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; GROUP_POW]));;

the_interface := mg_rb_cayley_saved_interface;;
type_invention_error := mg_rb_cayley_saved_tie;;
