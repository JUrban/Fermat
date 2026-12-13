(* ========================================================================= *)
(* The residual representation of an eigenform that is congruent to an       *)
(* elliptic curve.                                                           *)
(*                                                                           *)
(* Setting: k an algebraically closed field of characteristic 0, Galois over *)
(* its prime subfield (qbar_setting k); an integral model (A1,..,A6) with    *)
(* nonzero discriminant; an odd prime p with irreducible p-torsion; a        *)
(* normalized eigenform fm of weight two on gamma0 M and a maximal ideal m   *)
(* of the ring of all algebraic integers over p such that the coefficients   *)
(* of fm at the good primes l not dividing M p are congruent to the ec_ap    *)
(* of the model modulo m (ec_residually_modular_of_level).                   *)
(*                                                                           *)
(* The Galois representations of the eigenforms of weight two over complete  *)
(* discrete valuation rings (JONE_EIGENFORM_GALOIS_REP of                    *)
(* FLT/mg_top_g1.ml) are used ONCE, in the proof of                          *)
(* ML_RESREP_EIGENFORM_ADIC_RATIONAL; ML_RESREP_EIGENFORM_ADIC and the main  *)
(* theorems other than ML_NEWFORM_RM rest on that statement.                 *)
(*                                                                           *)
(* The main theorems:                                                        *)
(*   ML_LL_UNR          a prime q <> p not dividing M is unramified in the   *)
(*                      p-torsion (ML_RESREP_LL_UNR_RATIONAL: the same with  *)
(*                      the curve written through an embedding h of the      *)
(*                      rational field);                                     *)
(*   ML_RM_EXC          the congruence outside a finite set of primes gives  *)
(*                      it at all good primes not dividing M p;              *)
(*   ML_NEWFORM_RM      the newform of fm: level M0 | M, congruent at the    *)
(*                      good primes not dividing M p (without the            *)
(*                      hypothesis);                                         *)
(*   ML_NEWFORM_RM_ALL  the same, congruent at the good primes not dividing  *)
(*                      M0 p;                                                *)
(*   ML_NEWFORM_ADIC    the adic representation of that newform over a       *)
(*                      complete discrete valuation ring, with residual      *)
(*                      representation equivalent to the p-torsion, hence    *)
(*                      absolutely irreducible and unipotent on inertia at   *)
(*                      the primes other than p.                             *)
(* Beside them: ML_RESREP_EIGENFORM_ADIC (the adic representation of an      *)
(* eigenform at m; no curve in it) and the core in the three forms           *)
(* ML_RESREP_CORE, ML_RESREP_UNRAMIFIED, ML_RESREP_CONGRUENCE, for any adic  *)
(* representation with the Frobenius traces of fm (they do not rest on       *)
(* that theorem).                                                            *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  1. The coefficients of fm lie in a subring s0 of the algebraic integers  *)
(*     inside the integer span of a finite set (FLT/rds_integral.ml);        *)
(*     the completion of the ring of integers of its number field at a       *)
(*     prime over the kernel of the quotient map of m is a complete          *)
(*     discrete valuation ring o1 with a monomorphism iota1 from s0 such     *)
(*     that iota1 x is a unit exactly when x is not in m                     *)
(*     (FLT/rds_algebra.ml; ML_RESREP_EIGENFORM_DVR).                        *)
(*  2. That theorem, used once, gives a complete discrete valuation ring O   *)
(*     over o1 and an adic representation rho over O, unramified at the      *)
(*     primes l not dividing M p, with trace iota(a_l) and determinant l at  *)
(*     the Frobenius elements there, and iota x lies in the maximal ideal j  *)
(*     exactly when x lies in m (ML_RESREP_EIGENFORM_ADIC; the method of     *)
(*     FLT/rds_residual.ml, keeping the ring).                               *)
(*  3. The p-torsion, base changed to the residue field of O, is absolutely  *)
(*     irreducible (irreducible and odd), with trace ec_ap and determinant l *)
(*     at the Frobenius elements of the good primes (ML_RESREP_EC_RESIDUAL). *)
(*  4. The core, for ANY such (O, j, iota, rho): the reduction of rho and    *)
(*     the p-torsion have the same characteristic polynomials at the         *)
(*     Frobenius elements outside a finite set, so they are equivalent       *)
(*     (ML_RESREP_CORE, by GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND of  *)
(*     FLT/galrepfrob.ml). Hence the p-torsion is unramified where rho       *)
(*     is (ML_RESREP_UNRAMIFIED), and the traces at a Frobenius element at   *)
(*     any good l not dividing M p agree, which is the congruence at l       *)
(*     (ML_RESREP_CONGRUENCE).                                               *)
(*                                                                           *)
(* The first section has general lemmas.                                     *)
(* No new definitions.                                                       *)
(*                                                                           *)
(* Loading. FLT/rds_residual.ml comes first, so that its chain is read       *)
(* as in a fresh load of that file; it is needed for                         *)
(* RING_MATRIX_CHARPOLY_QUADRATIC_TRACE_DET,                                 *)
(* GALOIS_BASE_RATIONAL_PRIME_SUBFIELD and                                   *)
(* ALGEBRAIC_EXTENSION_RATIONAL_OF_PRIME_SUBFIELD, and it brings             *)
(* FLT/mg_top_g1.ml (JONE_EIGENFORM_GALOIS_REP), rds_algebra.ml,             *)
(* rds_integral.ml and galrepfrob.ml. Then, after prioritize_int, _num,      *)
(* _real, _complex (the complex numbers on top):                             *)
(*   Elliptic/ecoddtame.ml          EC_GALOIS_REP_ODD                        *)
(*   Elliptic/ecgalcond.ml          EC_GALOIS_REP_UNIPOTENT_ON_INERTIA       *)
(*   Elliptic/ecfreyp.ml            SER_PLACE_EXISTS                         *)
(*   FLT/galrepindex2.ml       GALOIS_REP_ODD_IRREDUCIBLE_IMP_               *)
(*                                  ABSOLUTELY_IRREDUCIBLE                   *)
(*   FLT/mfnotions.ml          ec_residually_modular_of_level                *)
(*   FLT/mf_newformnotions.ml  NORMNEW_GAMMA0_NORMALIZED_EIGENFORM           *)
(* (the three files of Elliptic/ set their own priorities). Every file of    *)
(* the closure is then read under the numeral priorities that a fresh load   *)
(* of the needs line that brings it gives it. type_invention_error is        *)
(* switched off before every needs line and put back after the last one.     *)
(* For its own text the file calls prioritize_int, _complex, _num, _real     *)
(* (real on top) with type_invention_error on, and restores the interface    *)
(* and the flag at the end.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 29 theorems of this file are kept.  *)

let ml_frame_resrep_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/rds_residual.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "Elliptic/ecoddtame.ml";;
type_invention_error := false;;
needs "Elliptic/ecgalcond.ml";;
type_invention_error := false;;
needs "Elliptic/ecfreyp.ml";;
type_invention_error := false;;
needs "FLT/galrepindex2.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/mf_newformnotions.ml";;
type_invention_error := ml_frame_resrep_saved_tie;;

let ml_frame_resrep_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The quotient of a ring by an ideal that contains a nonzero natural number *)
(* n has nonzero characteristic (it divides n).                              *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_RING_CHAR_NONZERO = prove
 (`!(r:A ring) (j:A->bool) (n:num).
        ring_ideal r j /\ ring_of_num r n IN j /\ ~(n = 0)
        ==> ~(ring_char(quotient_ring r j) = 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`quotient_ring (r:A ring) j`; `n:num`] RING_OF_NUM_EQ_0) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring (r:A ring) j`; `ring_coset (r:A ring) j`]
   RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* COMPLETE_DVR_OF_RESIDUE_HOMOMORPHISM of FLT/rds_algebra.ml for a          *)
(* homomorphism into any integral domain of nonzero characteristic, with a   *)
(* monomorphism iota and "iota x is a unit iff ph0 x is not 0" (what         *)
(* NUMBER_FIELD_COMPLETE_DVR_OF_RESIDUE_HOMOMORPHISM gives).                 *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_DVR_OF_DOMAIN_HOMOMORPHISM = prove
 (`!(s0:complex->bool) (l:K ring) (ph0:complex->K) (b:complex->bool).
        s0 subring_of complex_ring /\ FINITE b /\
        (!x. x IN s0
             ==> ?c:complex->int. x = vsum b (\y. Cx(real_of_int(c y)) * y)) /\
        integral_domain l /\ ~(ring_char l = 0) /\
        ring_homomorphism(subring_generated complex_ring s0,l) ph0
        ==> ?(o1:(num->complex->bool) ring) iota.
              DVR o1 /\ ring_char o1 = 0 /\
              (!j. maximal_ideal o1 j
                   ==> adically_complete o1 j /\
                       FINITE(ring_carrier(quotient_ring o1 j))) /\
              ring_monomorphism(subring_generated complex_ring s0,o1) iota /\
              !x. x IN s0 ==> (ring_unit o1 (iota x) <=> ~(ph0 x = ring_0 l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s0:complex->bool`; `b:complex->bool`]
    COMPLEX_SUBRING_FINITE_INTEGER_SPAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s0:complex->bool) SUBSET
    ring_carrier(subfield_generated complex_ring s0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:complex->bool) subring_of (subfield_generated complex_ring s0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBRING_OF_SUBFIELD_GENERATED_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:complex->bool) SUBSET
    ring_carrier(ring_of_integers(subfield_generated complex_ring s0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; RING_OF_INTEGERS_CARRIER; IN_ELIM_THM;
                RING_OF_INT_SUBFIELD_GENERATED] THEN
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
      `ring_carrier(subfield_generated complex_ring (s0:complex->bool))`;
      `x:complex`] INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                SUBRING_SUBFIELD_GENERATED;
                SUBRING_GENERATED_BY_SUBFIELD_GENERATED; SUBSET;
                FORALL_IN_IMAGE; RING_OF_INT_IN_SUBFIELD_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated complex_ring (s0:complex->bool)`; `l:K ring`;
    `s0:complex->bool`; `ph0:complex->K`]
   NUMBER_FIELD_COMPLETE_DVR_OF_RESIDUE_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[SUBRING_GENERATED_SUBFIELD_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* The same at a maximal ideal m of the ring of all algebraic integers that  *)
(* contains a nonzero natural number p: a subring s0 of the complex numbers  *)
(* inside the integer span of a finite set consists of algebraic integers    *)
(* and has a monomorphism iota into a complete discrete valuation ring o1 of *)
(* characteristic 0 with finite residue field such that iota x is a unit     *)
(* exactly when x is not in m (so the maximal ideal of o1 lies over the      *)
(* intersection of m with s0). The homomorphism is the quotient map of m,    *)
(* into a field of nonzero characteristic.                                   *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_DVR_OF_ALGEBRAIC_INTEGERS_MAXIMAL_IDEAL = prove
 (`!(s0:complex->bool) (b:complex->bool) (m:complex->bool) (p:num).
        s0 subring_of complex_ring /\ FINITE b /\
        (!x. x IN s0
             ==> ?c:complex->int. x = vsum b (\y. Cx(real_of_int(c y)) * y)) /\
        maximal_ideal (ring_of_integers complex_ring) m /\
        ~(p = 0) /\ Cx(&p) IN m
        ==> s0 SUBSET ring_carrier(ring_of_integers complex_ring) /\
            ?(o1:(num->complex->bool) ring) iota.
              DVR o1 /\ ring_char o1 = 0 /\
              (!j. maximal_ideal o1 j
                   ==> adically_complete o1 j /\
                       FINITE(ring_carrier(quotient_ring o1 j))) /\
              ring_monomorphism(subring_generated complex_ring s0,o1) iota /\
              !x. x IN s0 ==> (ring_unit o1 (iota x) <=> ~(x IN m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s0:complex->bool`; `b:complex->bool`]
    COMPLEX_SUBRING_FINITE_INTEGER_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(s0:complex->bool) SUBSET ring_carrier(ring_of_integers complex_ring)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; RING_OF_INTEGERS_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `ring_of_num (ring_of_integers complex_ring) p = Cx(&p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED;
                COMPLEX_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s0:complex->bool`;
    `quotient_ring (ring_of_integers complex_ring) (m:complex->bool)`;
    `ring_coset (ring_of_integers complex_ring) (m:complex->bool)`;
    `b:complex->bool`] COMPLETE_DVR_OF_DOMAIN_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN
      ASM_SIMP_TAC[FIELD_QUOTIENT_RING];
      MATCH_MP_TAC QUOTIENT_RING_CHAR_NONZERO THEN EXISTS_TAC `p:num` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`subring_generated complex_ring (s0:complex->bool)`;
        `ring_of_integers complex_ring`;
        `quotient_ring (ring_of_integers complex_ring) (m:complex->bool)`;
        `\x:complex. x`;
        `ring_coset (ring_of_integers complex_ring) (m:complex->bool)`]
       RING_HOMOMORPHISM_COMPOSE) THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
      REWRITE_TAC[o_DEF; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[ring_of_integers] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_MONO THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM]];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:complex) IN ring_carrier(ring_of_integers complex_ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* A representation is unramified at q exactly when its base change along a  *)
(* ring monomorphism is (GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE is one half):  *)
(* ring_matrix_map of a monomorphism is injective on matrices over the ring. *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE_MONOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N) q.
        ring_monomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r
        ==> (galois_rep_unramified_at (k,l) h (general_linear_group b)
               (\t. ring_matrix_map f (r t)) q <=>
             galois_rep_unramified_at (k,l) h (general_linear_group a) r q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `t:B->B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:R ring`; `b:S ring`; `f:R->S`; `(r:(B->B)->R^N^N) t`;
    `ring_matrix_1 (a:R ring):R^N^N`] RING_MATRIX_MAP_INJECTIVE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_1] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(t:B->B) IN group_carrier
        (inertia_group (k:A ring,l:B ring) h (subring_generated l v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ASM_SIMP_TAC[RING_MATRIX_MAP_1] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:B->bool`; `m:B->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Trace and determinant of the image of a Frobenius element at a good prime *)
(* q under the representation on the n-torsion, after the base change to a   *)
(* ring whose characteristic divides n (EC_GALOIS_REP_FROBENIUS with         *)
(* ring_of_int applied; the form of EC_GALOIS_REP_FROBENIUS_MAP of           *)
(* FLT/ecq1inputs.ml for an integral model).                                 *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_FROBENIUS_BASE_CHANGE = prove
 (`!(k:A ring) (kf:K ring) A1 A2 A3 A4 A6 q n P Q v m f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(n = 0) /\ ~(q divides n) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) n (P,Q) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f /\
        ring_char kf divides n
        ==> ring_matrix_trace kf
              (ring_matrix_map (ring_of_int kf)
                (ec_galois_rep
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) n (P,Q) f)) =
            ring_of_int kf
              (ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                        A4 rem &q,A6 rem &q)) /\
            ring_matrix_det kf
              (ring_matrix_map (ring_of_int kf)
                (ec_galois_rep
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) n (P,Q) f)) =
            ring_of_num kf q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `q:num`;
    `n:num`; `P:(A#A)option`; `Q:(A#A)option`; `v:A->bool`; `m:A->bool`;
    `f:A->A`] EC_GALOIS_REP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `n:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring n)
      (ec_galois_rep
        (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
         ring_of_int k A4,ring_of_int k A6) n (P,Q) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I
        ((v:A->bool),(m:A->bool)) q (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring n,kf) (ring_of_int (kf:K ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring n`; `kf:K ring`; `ring_of_int (kf:K ring)`;
    `ec_galois_rep
      (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
       ring_of_int k A4,ring_of_int k A6) n (P,Q) f`]
   RING_MATRIX_DET_MAP) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring n`; `kf:K ring`; `ring_of_int (kf:K ring)`;
    `ec_galois_rep
      (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
       ring_of_int k A4,ring_of_int k A6) n (P,Q) f`]
   RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[RING_OF_INT_REM_CHAR_DIVIDES; RING_OF_INT_OF_NUM; ec_trace;
               CARD_INTEGER_MOD_RING]);;

(* ------------------------------------------------------------------------- *)
(* Natural numbers and integers lie in every subring of the complex numbers. *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_SUBRING_NUM_INT = prove
 (`!s:complex->bool.
        s subring_of complex_ring
        ==> (!n. Cx(&n) IN s) /\ (!n. Cx(real_of_int n) IN s)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN GEN_TAC THENL
   [MP_TAC(ISPECL [`subring_generated complex_ring (s:complex->bool)`;
                   `n:num`] RING_OF_NUM);
    MP_TAC(ISPECL [`subring_generated complex_ring (s:complex->bool)`;
                   `n:int`] RING_OF_INT)] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_OF_NUM_SUBRING_GENERATED; RING_OF_INT_SUBRING_GENERATED;
               COMPLEX_RING_OF_NUM; COMPLEX_RING_OF_INT]);;

(* ------------------------------------------------------------------------- *)
(* The natural numbers that divide a nonzero integer are finitely many.      *)
(* The quotient of a ring by a maximal ideal that contains the prime p has   *)
(* characteristic p.                                                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_NUM_INT_DIVISORS = prove
 (`!n:int. ~(n = &0) ==> FINITE {d:num | (&d:int) divides n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`int_of_num`; `{d:int | d divides n}`] FINITE_IMAGE_INJ) THEN
  ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_DIVISORS_FINITE; IN_ELIM_THM]);;

let QUOTIENT_RING_CHAR_PRIME = prove
 (`!(r:A ring) (j:A->bool) (p:num).
        maximal_ideal r j /\ prime p /\ ring_of_num r p IN j
        ==> ring_char(quotient_ring r j) = p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_char(quotient_ring (r:A ring) j) divides p` MP_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_ring (r:A ring) j`; `ring_coset (r:A ring) j`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [prime]) THEN
  DISCH_THEN(MP_TAC o SPEC `ring_char(quotient_ring (r:A ring) j)` o
    CONJUNCT2) THEN
  REWRITE_TAC[RING_CHAR_EQ_1] THEN
  MP_TAC(ISPEC `quotient_ring (r:A ring) j` FIELD_IMP_NONTRIVIAL_RING) THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism on the subring generated by t is one on the subring        *)
(* generated by a subset s of t.                                             *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT = prove
 (`!(r:A ring) (r':B ring) (f:A->B) s t.
        ring_homomorphism(subring_generated r t,r') f /\ s SUBSET t
        ==> ring_homomorphism(subring_generated r s,r') f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (r:A ring) s`; `subring_generated (r:A ring) t`;
    `r':B ring`; `\x:A. x`; `f:A->B`] RING_HOMOMORPHISM_COMPOSE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBRING_GENERATED_MONO; o_DEF; ETA_AX]);;

(* ========================================================================= *)
(* The eigenform side: the coefficient ring and its completion.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A normalized eigenform f of weight two on gamma0 M and a maximal ideal m  *)
(* of the ring of all algebraic integers that contains p: there are a        *)
(* subring s0 of the algebraic integers that contains every coefficient of   *)
(* f, a complete discrete valuation ring o1 of characteristic 0 with finite  *)
(* residue field and a monomorphism iota from s0 to o1 such that iota x is a *)
(* unit exactly when x is not in m. (s0 is the ring generated by the         *)
(* coefficients and the values of the trivial character; it lies in the      *)
(* integer span of a finite set by                                           *)
(* GAMMA1_EIGENFORM_WITH_QCOEFF_FINITELY_GENERATED of                        *)
(* FLT/rds_integral.ml.) No hypothesis on Galois representations.            *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_EIGENFORM_DVR = prove
 (`!M (f:complex->complex) (m:complex->bool) p.
        ~(M = 0) /\ gamma0_normalized_eigenform M 2 f /\
        maximal_ideal (ring_of_integers complex_ring) m /\
        ~(p = 0) /\ Cx(&p) IN m
        ==> ?(s0:complex->bool) (o1:(num->complex->bool) ring) iota.
              s0 subring_of complex_ring /\
              s0 SUBSET ring_carrier(ring_of_integers complex_ring) /\
              (!n. qcoefficient (&1) f n IN s0) /\
              DVR o1 /\ ring_char o1 = 0 /\
              (!j. maximal_ideal o1 j
                   ==> adically_complete o1 j /\
                       FINITE(ring_carrier(quotient_ring o1 j))) /\
              ring_monomorphism(subring_generated complex_ring s0,o1) iota /\
              (!x. x IN s0 ==> (ring_unit o1 (iota x) <=> ~(x IN m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `EVEN 2` ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `2`; `f:complex->complex`]
    GAMMA0_NORMALIZED_EIGENFORM_GAMMA1_EIGENFORM_WITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M:num`; `2`; `chi_0 M`; `f:complex->complex`]
    GAMMA1_EIGENFORM_WITH_QCOEFF_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN
  ABBREV_TAC
   `af = ring_carrier(subring_generated complex_ring
          ({qcoefficient (&1) (f:complex->complex) n | n IN (:num)} UNION
           {chi_0 M n | n IN (:num)}))` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(af:complex->bool) subring_of complex_ring` ASSUME_TAC THENL
   [EXPAND_TAC "af" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. qcoefficient (&1) (f:complex->complex) n IN af`
  ASSUME_TAC THENL
   [EXPAND_TAC "af" THEN GEN_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_UNION; IN_ELIM_THM;
                IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`af:complex->bool`; `b:complex->bool`; `m:complex->bool`; `p:num`]
   COMPLETE_DVR_OF_ALGEBRAIC_INTEGERS_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `o1:(num->complex->bool) ring`
     (X_CHOOSE_THEN `iota:complex->num->complex->bool` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`af:complex->bool`; `o1:(num->complex->bool) ring`;
    `iota:complex->num->complex->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The adic Galois representation of an eigenform of level M at a maximal    *)
(* ideal of the algebraic integers.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The one use of JONE_EIGENFORM_GALOIS_REP, at the trivial character, the   *)
(* finite set {p}, the inclusion of s0 and all coefficients of f. Everything *)
(* that it gives is kept (DS_EIGENFORM_GALOIS_REP_ADIC of                    *)
(* FLT/rds_residual.ml keeps what the residual representation needs):        *)
(* the ring o2 is a complete discrete valuation ring of characteristic 0.    *)
(* The Galois side is as in that theorem: the rational field with an         *)
(* embedding h.                                                              *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_EIGENFORM_ADIC_RATIONAL = prove
 (`!(k:A ring) (h:real->A) (o1:(num->complex->bool) ring)
    (s0:complex->bool) (iota1:complex->num->complex->bool)
    M (f:complex->complex) p.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ gamma0_normalized_eigenform M 2 f /\
        prime p /\ DVR o1 /\ ring_char o1 = 0 /\
        (!j. maximal_ideal o1 j
             ==> adically_complete o1 j /\
                 FINITE(ring_carrier(quotient_ring o1 j))) /\
        ~(ring_unit o1 (ring_of_num o1 p)) /\
        s0 subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring s0,o1) iota1 /\
        (!n. qcoefficient (&1) f n IN s0)
        ==> ?(o2:(num->num->complex->bool) ring) i
             (r:(A->A)->(num->num->complex->bool)^2^2).
              DVR o2 /\ ring_char o2 = 0 /\
              (!j. maximal_ideal o2 j
                   ==> adically_complete o2 j /\
                       FINITE(ring_carrier(quotient_ring o2 j))) /\
              ring_monomorphism(o1,o2) i /\
              (!x. x IN ring_carrier o1 /\ ring_unit o2 (i x)
                   ==> ring_unit o1 x) /\
              (!j. maximal_ideal o2 j
                   ==> galois_rep_adic (rational_field,k) h o2 j r) /\
              (!l v m t.
                 prime l /\ ~(l divides M) /\ ~(l = p) /\
                 valuation_lies_over k (v,m) l /\
                 is_frobenius_at (rational_field,k) h (v,m) l t
                 ==> ring_matrix_charpoly o2 (r t) =
                     poly_add o2
                      (poly_sub o2 (poly_pow o2 (poly_var o2 one) 2)
                        (poly_mul o2
                          (poly_const o2 (i (iota1 (qcoefficient (&1) f l))))
                          (poly_var o2 one)))
                      (poly_const o2
                        (i (ring_mul o1 (iota1 (chi_0 M l))
                                        (ring_of_num o1 l))))) /\
              (!l. prime l /\ ~(l divides M) /\ ~(l = p)
                   ==> galois_rep_unramified_at (rational_field,k) h
                         (general_linear_group o2) r l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`M:num`; `2`; `f:complex->complex`]
    GAMMA0_NORMALIZED_EIGENFORM_GAMMA1_EIGENFORM_WITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `o1:(num->complex->bool) ring`;
    `subring_generated complex_ring (s0:complex->bool)`;
    `M:num`; `chi_0 M`; `f:complex->complex`; `p:num`; `{p:num}`;
    `\x:complex. x`; `iota1:complex->num->complex->bool`;
    `qcoefficient (&1) (f:complex->complex)`; `chi_0 M`]
   JONE_EIGENFORM_GALOIS_REP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; FINITE_SING; IN_SING;
                 RING_HOMOMORPHISM_INCLUSION;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    TRY(GEN_TAC THEN REWRITE_TAC[chi_0] THEN COND_CASES_TAC THEN
        ASM_SMT_TAC[subring_of; COMPLEX_RING_CLAUSES]);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `o2:(num->num->complex->bool) ring`
   (X_CHOOSE_THEN `i:(num->complex->bool)->num->num->complex->bool`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(o1,o2:(num->num->complex->bool) ring)
      (i:(num->complex->bool)->num->num->complex->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_algebra]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`o2:(num->num->complex->bool) ring`;
    `i:(num->complex->bool)->num->num->complex->bool`;
    `r:(A->A)->(num->num->complex->bool)^2^2`] THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
  ASM_REWRITE_TAC[IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* The determinant constant of the text at the trivial character: at a prime *)
(* l not dividing M the value chi_0 M l is 1, so the constant is l.          *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_TRIVIAL_CHARACTER_DET = prove
 (`!(o1:R ring) (o2:S ring) (s0:complex->bool) (iota1:complex->R) (i:R->S)
    M l.
        s0 subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring s0,o1) iota1 /\
        ring_homomorphism(o1,o2) i /\ prime l /\ ~(l divides M)
        ==> i (ring_mul o1 (iota1 (chi_0 M l)) (ring_of_num o1 l)) =
            ring_of_num o2 l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `chi_0 M l = Cx(&1)` SUBST1_TAC THENL
   [REWRITE_TAC[chi_0] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring (s0:complex->bool)`; `o1:R ring`;
    `iota1:complex->R`] RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[el 2 (CONJUNCTS SUBRING_GENERATED);
                  COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[RING_MUL_LID; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`o1:R ring`; `o2:S ring`; `i:R->S`]
    RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The same representation over the prime subfield, with traces and          *)
(* determinants at the Frobenius elements (the method of                     *)
(* DS_EIGENFORM_GALOIS_REP_ADIC_PRIME_SUBFIELD of FLT/rds_residual.ml):      *)
(* k has an embedding h of the rational field, it is algebraic over the      *)
(* rational field by h, the Galois group is the same (GALOIS_GROUP_RATIONAL) *)
(* and with it the adic representations, the Frobenius elements and the      *)
(* unramified representations.                                               *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_EIGENFORM_ADIC_PRIME_SUBFIELD = prove
 (`!(k:A ring) (o1:(num->complex->bool) ring) (s0:complex->bool)
    (iota1:complex->num->complex->bool) M (f:complex->complex) p.
        qbar_setting k /\
        ~(M = 0) /\ gamma0_normalized_eigenform M 2 f /\
        prime p /\ DVR o1 /\ ring_char o1 = 0 /\
        (!j. maximal_ideal o1 j
             ==> adically_complete o1 j /\
                 FINITE(ring_carrier(quotient_ring o1 j))) /\
        ~(ring_unit o1 (ring_of_num o1 p)) /\
        s0 subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring s0,o1) iota1 /\
        (!n. qcoefficient (&1) f n IN s0)
        ==> ?(o2:(num->num->complex->bool) ring) i
             (r:(A->A)->(num->num->complex->bool)^2^2).
              DVR o2 /\ ring_char o2 = 0 /\
              (!j. maximal_ideal o2 j
                   ==> adically_complete o2 j /\
                       FINITE(ring_carrier(quotient_ring o2 j))) /\
              ring_monomorphism(o1,o2) i /\
              (!x. x IN ring_carrier o1 /\ ring_unit o2 (i x)
                   ==> ring_unit o1 x) /\
              (!j. maximal_ideal o2 j
                   ==> galois_rep_adic (subfield_generated k {},k) I
                         o2 j r) /\
              (!l v m t.
                 prime l /\ ~(l divides M) /\ ~(l = p) /\
                 valuation_lies_over k (v,m) l /\
                 is_frobenius_at (subfield_generated k {},k) I (v,m) l t
                 ==> ring_matrix_trace o2 (r t) =
                     i (iota1 (qcoefficient (&1) f l)) /\
                     ring_matrix_det o2 (r t) = ring_of_num o2 l) /\
              (!l. prime l /\ ~(l divides M) /\ ~(l = p)
                   ==> galois_rep_unramified_at (subfield_generated k {},k)
                         I (general_linear_group o2) r l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [QBAR_SETTING_ALGEBRAIC]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    ALGEBRAIC_EXTENSION_RATIONAL_OF_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the notions over the rational field are those over the prime subfield *)
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
   (INST_TYPE [`:(num->num->complex->bool)^2^2`,`:C`]
      GALOIS_BASE_RATIONAL_PRIME_SUBFIELD)) THEN
  MP_TAC(ISPECL
   [`rational_field`; `subfield_generated (k:A ring) {}`; `k:A ring`;
    `h:real->A`; `I:A->A`]
   (INST_TYPE [`:num->num->complex->bool`,`:R`; `:2`,`:N`]
      QGA_GALOIS_REP_BASE_EQ)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun thq -> DISCH_THEN(fun thg ->
    MP_TAC(ISPECL
     [`k:A ring`; `h:real->A`; `o1:(num->complex->bool) ring`;
      `s0:complex->bool`; `iota1:complex->num->complex->bool`; `M:num`;
      `f:complex->complex`; `p:num`]
      ML_RESREP_EIGENFORM_ADIC_RATIONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 thq)); thg])) THEN
  DISCH_THEN(X_CHOOSE_THEN `o2:(num->num->complex->bool) ring`
   (X_CHOOSE_THEN `i:(num->complex->bool)->num->num->complex->bool`
    (X_CHOOSE_THEN `r:(A->A)->(num->num->complex->bool)^2^2`
      STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(o1,o2:(num->num->complex->bool) ring)
      (i:(num->complex->bool)->num->num->complex->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group (subfield_generated (k:A ring) {},k) I,
      general_linear_group (o2:(num->num->complex->bool) ring))
     (r:(A->A)->(num->num->complex->bool)^2^2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `?j. maximal_ideal (o2:(num->num->complex->bool) ring) j`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `DVR (o2:(num->num->complex->bool) ring)` THEN
      SIMP_TAC[DVR; local_ring; EXISTS_UNIQUE_THM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:(num->num->complex->bool)->bool` o
      check (fun th -> can (find_term (fun u ->
        is_const u && fst(dest_const u) = "galois_rep_adic")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`o2:(num->num->complex->bool) ring`;
    `i:(num->complex->bool)->num->num->complex->bool`;
    `r:(A->A)->(num->num->complex->bool)^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  (* trace and determinant from the characteristic polynomial *)
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC RING_MATRIX_CHARPOLY_QUADRATIC_TRACE_DET THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I
        ((v:A->bool),(m:A->bool)) l (t:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `o1:(num->complex->bool) ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated complex_ring (s0:complex->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    REWRITE_TAC[RING_OF_NUM];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`l:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ML_RESREP_TRIVIAL_CHARACTER_DET THEN
    EXISTS_TAC `s0:complex->bool` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adic representation of a normalized eigenform f of weight two on      *)
(* gamma0 M at a maximal ideal m of the ring of all algebraic integers that  *)
(* contains the prime p: a subring s0 of the algebraic integers with all     *)
(* coefficients of f, a complete discrete valuation ring O of                *)
(* characteristic 0 with maximal ideal j and finite residue field, a         *)
(* monomorphism iota from s0 to O with iota x in j exactly when x is in m,   *)
(* and an adic representation rho over O that is unramified at the primes l  *)
(* not dividing M other than p, with trace iota(qcoefficient (&1) f l) and   *)
(* determinant l at the Frobenius elements there.                            *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_EIGENFORM_ADIC = prove
 (`!(k:A ring) M (f:complex->complex) (m:complex->bool) p.
        qbar_setting k /\ ~(M = 0) /\ gamma0_normalized_eigenform M 2 f /\
        maximal_ideal (ring_of_integers complex_ring) m /\
        prime p /\ Cx(&p) IN m
        ==> ?(s0:complex->bool) (O:(num->num->complex->bool) ring) j iota
             (rho:(A->A)->(num->num->complex->bool)^2^2).
              s0 subring_of complex_ring /\
              s0 SUBSET ring_carrier(ring_of_integers complex_ring) /\
              (!n. qcoefficient (&1) f n IN s0) /\
              DVR O /\ maximal_ideal O j /\ adically_complete O j /\
              FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
              ring_of_num O p IN j /\
              ring_monomorphism(subring_generated complex_ring s0,O) iota /\
              (!x. x IN s0 ==> (iota x IN j <=> x IN m)) /\
              galois_rep_adic (subfield_generated k {},k) I O j rho /\
              (!l. prime l /\ ~(l divides M) /\ ~(l = p)
                   ==> galois_rep_unramified_at (subfield_generated k {},k)
                         I (general_linear_group O) rho l) /\
              (!l v m' t.
                 prime l /\ ~(l divides M) /\ ~(l = p) /\
                 valuation_lies_over k (v,m') l /\
                 is_frobenius_at (subfield_generated k {},k) I (v,m') l t
                 ==> ring_matrix_trace O (rho t) =
                     iota(qcoefficient (&1) f l) /\
                     ring_matrix_det O (rho t) = ring_of_num O l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL
   [`M:num`; `f:complex->complex`; `m:complex->bool`; `p:num`]
   ML_RESREP_EIGENFORM_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->bool`
   (X_CHOOSE_THEN `o1:(num->complex->bool) ring`
    (X_CHOOSE_THEN `iota1:complex->num->complex->bool`
      STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated complex_ring s0,o1)
      (iota1:complex->num->complex->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `s0:complex->bool` COMPLEX_SUBRING_NUM_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* p is not a unit of o1 *)
  SUBGOAL_THEN
   `~(ring_unit o1 (ring_of_num (o1:(num->complex->bool) ring) p))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated complex_ring (s0:complex->bool)`;
      `o1:(num->complex->bool) ring`; `iota1:complex->num->complex->bool`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; COMPLEX_RING_OF_NUM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the representation over o2 *)
  MP_TAC(ISPECL
   [`k:A ring`; `o1:(num->complex->bool) ring`; `s0:complex->bool`;
    `iota1:complex->num->complex->bool`; `M:num`; `f:complex->complex`;
    `p:num`] ML_RESREP_EIGENFORM_ADIC_PRIME_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `o2:(num->num->complex->bool) ring`
   (X_CHOOSE_THEN `i:(num->complex->bool)->num->num->complex->bool`
    (X_CHOOSE_THEN `r:(A->A)->(num->num->complex->bool)^2^2`
      STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `ring_homomorphism(o1,o2:(num->num->complex->bool) ring)
      (i:(num->complex->bool)->num->num->complex->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the maximal ideal j of o2: the non-units *)
  SUBGOAL_THEN `local_ring (o2:(num->num->complex->bool) ring)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (o2:(num->num->complex->bool) ring)` THEN
    SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. maximal_ideal (o2:(num->num->complex->bool) ring) j`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `local_ring (o2:(num->num->complex->bool) ring)` THEN
    SIMP_TAC[local_ring; EXISTS_UNIQUE_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN j <=>
        y IN ring_carrier (o2:(num->num->complex->bool) ring) /\
        ~ring_unit o2 y`
  (LABEL_TAC "jdef") THENL
   [MP_TAC(ISPECL
     [`o2:(num->num->complex->bool) ring`;
      `j:(num->num->complex->bool)->bool`]
     LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adically_complete (o2:(num->num->complex->bool) ring) j /\
    FINITE(ring_carrier(quotient_ring o2 j)) /\
    galois_rep_adic (subfield_generated (k:A ring) {},k) I o2 j
      (r:(A->A)->(num->num->complex->bool)^2^2)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* p lies in j *)
  SUBGOAL_THEN `ring_of_num (o2:(num->num->complex->bool) ring) p IN j`
  ASSUME_TAC THENL
   [USE_THEN "jdef" (fun th -> REWRITE_TAC[th; RING_OF_NUM]) THEN
    MP_TAC(ISPECL
     [`o1:(num->complex->bool) ring`; `o2:(num->num->complex->bool) ring`;
      `i:(num->complex->bool)->num->num->complex->bool`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_unit o1 (ring_of_num (o1:(num->complex->bool) ring) p))` THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  (* the composite of iota1 and i *)
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated complex_ring s0,
                      o2:(num->num->complex->bool) ring)
      (\x:complex. (i:(num->complex->bool)->num->num->complex->bool)
                   ((iota1:complex->num->complex->bool) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated complex_ring (s0:complex->bool)`;
      `o1:(num->complex->bool) ring`; `o2:(num->num->complex->bool) ring`;
      `iota1:complex->num->complex->bool`;
      `i:(num->complex->bool)->num->num->complex->bool`]
     RING_MONOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  (* iota x lies in j exactly when x lies in m *)
  SUBGOAL_THEN
   `!x. x IN s0
        ==> ((i:(num->complex->bool)->num->num->complex->bool)
              ((iota1:complex->num->complex->bool) x) IN j <=> x IN m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(iota1:complex->num->complex->bool) x IN ring_carrier o1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated complex_ring (s0:complex->bool)` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(i:(num->complex->bool)->num->num->complex->bool)
        ((iota1:complex->num->complex->bool) x) IN ring_carrier o2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `o1:(num->complex->bool) ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "jdef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_unit o2
        ((i:(num->complex->bool)->num->num->complex->bool)
          ((iota1:complex->num->complex->bool) x)) <=>
      ring_unit o1 (iota1 x)`
    SUBST1_TAC THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `o1:(num->complex->bool) ring` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "jdef" (K ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`s0:complex->bool`; `o2:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`;
    `\x:complex. (i:(num->complex->bool)->num->num->complex->bool)
                 ((iota1:complex->num->complex->bool) x)`;
    `r:(A->A)->(num->num->complex->bool)^2^2`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The side of the curve: the representation on the p-torsion, over the      *)
(* field with p elements and after base change to a field of characteristic  *)
(* p.                                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The theorems of Elliptic/ in their general field form (k, l, h), at the   *)
(* prime subfield of k with the inclusion and the integral model: the        *)
(* representation on the p-torsion is a residual representation, it is odd,  *)
(* it is irreducible exactly when ec_mod_rep_irreducible holds, and it is    *)
(* unramified at q exactly when the torsion is (the pattern of               *)
(* EC_GALOIS_REP_RESTRICT_INDEX_2 in Elliptic/ecindextwo.ml).                *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_EC_REP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q.
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> residual_galois_rep (subfield_generated k {},k) I
              (integer_mod_ring p)
              (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p (P,Q)) /\
            galois_rep_odd (subfield_generated k {},k) I
              (integer_mod_ring p)
              (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p (P,Q)) /\
            (galois_rep_irreducible (subfield_generated k {},k) I
               (integer_mod_ring p)
               (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                               ring_of_int k A3,ring_of_int k A4,
                               ring_of_int k A6) p (P,Q)) <=>
             ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p) /\
            (!q. galois_rep_unramified_at (subfield_generated k {},k) I
                   (general_linear_group(integer_mod_ring p))
                   (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6) p (P,Q)) q <=>
                 ec_galois_unramified_at (subfield_generated k {},k) I
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) p q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[qbar_setting; ec_mod_rep_irreducible] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_RESIDUAL)) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_ODD)) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_IRREDUCIBLE_REP)) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_UNRAMIFIED_AT_REP)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The p-torsion after base change to a field kf of characteristic p (along  *)
(* ring_of_int kf): a residual representation, absolutely irreducible when   *)
(* the p-torsion is irreducible and p is odd (irreducible and odd give       *)
(* absolutely irreducible over the field with p elements:                    *)
(* GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_IRREDUCIBLE of                  *)
(* FLT/galrepindex2.ml; then the base change), with trace                    *)
(* ec_ap (A1,..,A6) q and determinant q at the Frobenius elements of the     *)
(* good primes q other than p.                                               *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_EC_RESIDUAL = prove
 (`!(k:A ring) (kf:K ring) A1 A2 A3 A4 A6 p P Q.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
        field kf /\ ring_char kf = p /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> residual_galois_rep (subfield_generated k {},k) I kf
              (\t. ring_matrix_map (ring_of_int kf)
                     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) p (P,Q) t)) /\
            galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf
              (\t. ring_matrix_map (ring_of_int kf)
                     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) p (P,Q) t)) /\
            (!q v m t.
                prime q /\ ~(q = p) /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
                valuation_lies_over k (v,m) q /\
                is_frobenius_at (subfield_generated k {},k) I (v,m) q t
                ==> ring_matrix_trace kf
                      (ring_matrix_map (ring_of_int kf)
                        (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) p (P,Q) t)) =
                    ring_of_int kf (ec_ap (A1,A2,A3,A4,A6) q) /\
                    ring_matrix_det kf
                      (ring_matrix_map (ring_of_int kf)
                        (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                        ring_of_int k A3,ring_of_int k A4,
                                        ring_of_int k A6) p (P,Q) t)) =
                    ring_of_num kf q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] ML_RESREP_EC_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring p,kf) (ring_of_int (kf:K ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated (k:A ring) {},k) I
      (integer_mod_ring p)
      (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6) p (P,Q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ODD_IRREDUCIBLE_IMP_ABSOLUTELY_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR] THEN
    UNDISCH_TAC `qbar_setting (k:A ring)` THEN
    SIMP_TAC[QBAR_SETTING_ALGEBRAIC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RESIDUAL_GALOIS_REP_BASE_CHANGE THEN
    EXISTS_TAC `integer_mod_ring p` THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE THEN
    EXISTS_TAC `integer_mod_ring p` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[GSYM TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING];
    REWRITE_TAC[ec_good_prime_for; ec_ap] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN MATCH_MP_TAC EC_GALOIS_REP_FROBENIUS_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; DIVIDES_REFL; PRIME_IMP_NZ]]);;

(* ========================================================================= *)
(* The residual representation of an adic representation with the Frobenius  *)
(* traces of an eigenform that is congruent to the curve.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A homomorphism c from a subring s0 of the complex numbers that vanishes   *)
(* exactly on the elements of an ideal m of the algebraic integers: an       *)
(* element x of s0 is congruent to the integer n modulo m exactly when       *)
(* c x is the image of n.                                                    *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_CONGRUENCE_HOM = prove
 (`!(kf:K ring) (s0:complex->bool) (c:complex->K) (m:complex->bool) x n.
        s0 subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring s0,kf) c /\
        (!y. y IN s0 ==> (c y = ring_0 kf <=> y IN m)) /\
        x IN s0
        ==> (ring_sub (ring_of_integers complex_ring) x
               (Cx(real_of_int n)) IN m <=>
             c x = ring_of_int kf n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `s0:complex->bool` COMPLEX_SUBRING_NUM_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s0:complex->bool`]
    CARRIER_SUBRING_GENERATED_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_of_integers; RING_SUB_SUBRING_GENERATED] THEN
  SUBGOAL_THEN
   `ring_sub complex_ring x (Cx(real_of_int n)) IN (s0:complex->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_sub complex_ring x (Cx(real_of_int n))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring (s0:complex->bool)`; `kf:K ring`;
    `c:complex->K`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:complex`; `Cx(real_of_int n)`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring (s0:complex->bool)`; `kf:K ring`;
    `c:complex->K`] RING_HOMOMORPHISM_RING_OF_INT) THEN
  ASM_REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED; COMPLEX_RING_OF_INT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN REWRITE_TAC[RING_OF_INT] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `subring_generated complex_ring (s0:complex->bool)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Reduction of an adic representation rho over a ring O modulo a maximal    *)
(* ideal j that contains the prime p, when the traces and determinants at    *)
(* the Frobenius elements of the primes l not dividing M other than p are    *)
(* iota(a l) and l, for a homomorphism iota from a subring s0 of the complex *)
(* numbers: the quotient is a field of characteristic p, the composite of    *)
(* iota and the quotient map is a homomorphism that vanishes at x exactly    *)
(* when iota x is in j, the reduction is a residual representation, and its  *)
(* traces and determinants at those Frobenius elements are the images.       *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_ADIC_RESIDUAL = prove
 (`!(k:A ring) (O:R ring) (j:R->bool) (s0:complex->bool) (iota:complex->R)
    (rho:(A->A)->R^2^2) (a:num->complex) M p.
        maximal_ideal O j /\ prime p /\ ring_of_num O p IN j /\
        s0 subring_of complex_ring /\
        ring_homomorphism(subring_generated complex_ring s0,O) iota /\
        galois_rep_adic (subfield_generated k {},k) I O j rho /\
        (!l v m' t.
           prime l /\ ~(l divides M) /\ ~(l = p) /\
           valuation_lies_over k (v,m') l /\
           is_frobenius_at (subfield_generated k {},k) I (v,m') l t
           ==> ring_matrix_trace O (rho t) = iota(a l) /\
               ring_matrix_det O (rho t) = ring_of_num O l)
        ==> field(quotient_ring O j) /\
            ring_char(quotient_ring O j) = p /\
            ring_homomorphism
             (subring_generated complex_ring s0,quotient_ring O j)
             (\x. ring_coset O j (iota x)) /\
            (!x. x IN s0
                 ==> (ring_coset O j (iota x) = ring_0(quotient_ring O j) <=>
                      iota x IN j)) /\
            residual_galois_rep (subfield_generated k {},k) I
              (quotient_ring O j)
              (\t. ring_matrix_map (ring_coset O j) (rho t)) /\
            (!l v m' t.
               prime l /\ ~(l divides M) /\ ~(l = p) /\
               valuation_lies_over k (v,m') l /\
               is_frobenius_at (subfield_generated k {},k) I (v,m') l t
               ==> ring_matrix_trace (quotient_ring O j)
                     (ring_matrix_map (ring_coset O j) (rho t)) =
                   ring_coset O j (iota(a l)) /\
                   ring_matrix_det (quotient_ring O j)
                     (ring_matrix_map (ring_coset O j) (rho t)) =
                   ring_of_num (quotient_ring O j) l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`O:R ring`; `j:R->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `O:R ring`;
    `j:R->bool`; `rho:(A->A)->R^2^2`] GALOIS_REP_ADIC_RESIDUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING];
    MATCH_MP_TAC QUOTIENT_RING_CHAR_PRIME THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`subring_generated complex_ring (s0:complex->bool)`; `O:R ring`;
      `quotient_ring (O:R ring) j`; `iota:complex->R`;
      `ring_coset (O:R ring) j`] RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    MATCH_MP_TAC RING_COSET_EQ_IDEAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated complex_ring (s0:complex->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m':A->bool`; `t:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (O:R ring) ((rho:(A->A)->R^2^2) t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (k:A ring) {},k) I` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I
        ((v:A->bool),(m':A->bool)) l (t:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `quotient_ring (O:R ring) j`; `ring_coset (O:R ring) j`;
    `(rho:(A->A)->R^2^2) t`] RING_MATRIX_DET_MAP) THEN
  MP_TAC(ISPECL
   [`O:R ring`; `quotient_ring (O:R ring) j`; `ring_coset (O:R ring) j`;
    `(rho:(A->A)->R^2^2) t`] RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m':A->bool`; `t:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`O:R ring`; `quotient_ring (O:R ring) j`; `ring_coset (O:R ring) j`]
   RING_HOMOMORPHISM_RING_OF_NUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The core. Let the p-torsion of the curve be irreducible, p odd, and let   *)
(* rho be an adic representation over a ring O with a maximal ideal j over   *)
(* p whose traces and determinants at the Frobenius elements of the primes l *)
(* not dividing M other than p are iota(qcoefficient (&1) fm l) and l, where *)
(* iota is a homomorphism from a subring s0 of the complex numbers that      *)
(* holds the coefficients, with iota x in j exactly when x is in m. If the   *)
(* coefficients of fm are congruent modulo m to those of the curve at the    *)
(* good primes l not dividing M p outside a finite set Sp, then the          *)
(* reduction of rho modulo j is equivalent to the p-torsion of the curve     *)
(* over the residue field: both are residual representations with the same   *)
(* characteristic polynomials at the Frobenius elements outside a finite     *)
(* set, and the p-torsion is absolutely irreducible                          *)
(* (GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND of                         *)
(* FLT/galrepfrob.ml). No hypothesis on fm beyond its coefficients, and      *)
(* none on the existence of rho.                                             *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_CORE = prove
 (`!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) M
    (fm:complex->complex) (m:complex->bool) (Sp:num->bool)
    (s0:complex->bool) (O:R ring) (j:R->bool) (iota:complex->R)
    (rho:(A->A)->R^2^2) P Q.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
        ~(M = 0) /\ FINITE Sp /\
        (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
             ~(l divides M) /\ ~(l = p) /\ ~(l IN Sp)
             ==> ring_sub (ring_of_integers complex_ring)
                 (qcoefficient (&1) fm l)
                   (Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l))) IN m) /\
        s0 subring_of complex_ring /\ (!n. qcoefficient (&1) fm n IN s0) /\
        maximal_ideal O j /\ ring_of_num O p IN j /\
        ring_homomorphism(subring_generated complex_ring s0,O) iota /\
        (!x. x IN s0 ==> (iota x IN j <=> x IN m)) /\
        galois_rep_adic (subfield_generated k {},k) I O j rho /\
        (!l v m' t.
           prime l /\ ~(l divides M) /\ ~(l = p) /\
           valuation_lies_over k (v,m') l /\
           is_frobenius_at (subfield_generated k {},k) I (v,m') l t
           ==> ring_matrix_trace O (rho t) = iota(qcoefficient (&1) fm l) /\
               ring_matrix_det O (rho t) = ring_of_num O l) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> galois_rep_equiv (subfield_generated k {},k) I (quotient_ring O j)
              (\t. ring_matrix_map (ring_of_int (quotient_ring O j))
                     (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                     ring_of_int k A3,ring_of_int k A4,
                                     ring_of_int k A6) p (P,Q) t))
              (\t. ring_matrix_map (ring_coset O j) (rho t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `O:R ring`; `j:R->bool`; `s0:complex->bool`;
    `iota:complex->R`; `rho:(A->A)->R^2^2`;
    `qcoefficient (&1) (fm:complex->complex)`; `M:num`; `p:num`]
   ML_RESREP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (O:R ring) j`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
   ML_RESREP_EC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  (* the congruence in the residue field *)
  SUBGOAL_THEN
   `!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
        ~(l divides M) /\ ~(l = p) /\ ~(l IN Sp)
        ==> ring_coset (O:R ring) j
              ((iota:complex->R) (qcoefficient (&1) (fm:complex->complex) l)) =
            ring_of_int (quotient_ring O j) (ec_ap (A1,A2,A3,A4,A6) l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (O:R ring) j`; `s0:complex->bool`;
      `\x:complex. ring_coset (O:R ring) j ((iota:complex->R) x)`;
      `m:complex->bool`; `qcoefficient (&1) (fm:complex->complex) l`;
      `ec_ap (A1,A2,A3,A4,A6) l`] ML_RESREP_CONGRUENCE_HOM) THEN
    ASM_SIMP_TAC[] THEN
    TRY(DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep])) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (O:R ring) j`;
    `\t:A->A. ring_matrix_map (ring_of_int (quotient_ring (O:R ring) j))
                (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q) t)`;
    `\t:A->A. ring_matrix_map (ring_coset (O:R ring) j)
                ((rho:(A->A)->R^2^2) t)`;
    `{l:num | l divides M} UNION {p} UNION
     {l:num | (&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)} UNION
     Sp`]
   GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_SING; FINITE_DIVISORS;
               FINITE_NUM_INT_DIVISORS] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m':A->bool`; `t:A->A`] THEN
  REWRITE_TAC[IN_UNION; IN_SING; IN_ELIM_THM; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ec_good_prime_for (A1,A2,A3,A4,A6) l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ec_good_prime_for]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:A->A) IN
    group_carrier (galois_group (subfield_generated (k:A ring) {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I
        ((v:A->bool),(m':A->bool)) l (t:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`quotient_ring (O:R ring) j`;
    `ring_matrix_map (ring_of_int (quotient_ring (O:R ring) j))
       (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                       ring_of_int k A3,ring_of_int k A4,
                       ring_of_int k A6) p (P,Q) t)`;
    `ring_matrix_map (ring_coset (O:R ring) j) ((rho:(A->A)->R^2^2) t)`]
   RING_MATRIX_CHARPOLY_EQ_2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`galois_group (subfield_generated (k:A ring) {},k) I`;
        `quotient_ring (O:R ring) j`;
        `\t:A->A. ring_matrix_map (ring_of_int (quotient_ring (O:R ring) j))
                (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q) t)`;
        `t:A->A`] GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX);
      MP_TAC(ISPECL
       [`galois_group (subfield_generated (k:A ring) {},k) I`;
        `quotient_ring (O:R ring) j`;
        `\t:A->A. ring_matrix_map (ring_coset (O:R ring) j)
                    ((rho:(A->A)->R^2^2) t)`;
        `t:A->A`] GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX)] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m':A->bool`; `t:A->A`])) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A basis of the p-torsion exists (EC_TORSION_BASIS_EXISTS for the integral *)
(* model over an algebraically closed field of characteristic 0).            *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_BASIS_EXISTS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p.
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p
        ==> ?P Q. ec_torsion_basis
                   (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int k A6) p (P,Q)`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EC_TORSION_BASIS_EXISTS THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* First consequence of the core: where rho is unramified, the p-torsion of  *)
(* the curve is. The reduction of rho is unramified at q, so is the          *)
(* equivalent base change of the p-torsion, and the base change is along a   *)
(* monomorphism of the field with p elements.                                *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_UNRAMIFIED = prove
 (`!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) M
    (fm:complex->complex) (m:complex->bool) (Sp:num->bool)
    (s0:complex->bool) (O:R ring) (j:R->bool) (iota:complex->R)
    (rho:(A->A)->R^2^2) q.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
        ~(M = 0) /\ FINITE Sp /\
        (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
             ~(l divides M) /\ ~(l = p) /\ ~(l IN Sp)
             ==> ring_sub (ring_of_integers complex_ring)
                 (qcoefficient (&1) fm l)
                   (Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l))) IN m) /\
        s0 subring_of complex_ring /\ (!n. qcoefficient (&1) fm n IN s0) /\
        maximal_ideal O j /\ ring_of_num O p IN j /\
        ring_homomorphism(subring_generated complex_ring s0,O) iota /\
        (!x. x IN s0 ==> (iota x IN j <=> x IN m)) /\
        galois_rep_adic (subfield_generated k {},k) I O j rho /\
        (!l v m' t.
           prime l /\ ~(l divides M) /\ ~(l = p) /\
           valuation_lies_over k (v,m') l /\
           is_frobenius_at (subfield_generated k {},k) I (v,m') l t
           ==> ring_matrix_trace O (rho t) = iota(qcoefficient (&1) fm l) /\
               ring_matrix_det O (rho t) = ring_of_num O l) /\
        galois_rep_unramified_at (subfield_generated k {},k) I
          (general_linear_group O) rho q
        ==> ec_galois_unramified_at (subfield_generated k {},k) I
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`]
   ML_RESREP_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M:num`; `fm:complex->complex`; `m:complex->bool`; `Sp:num->bool`;
    `s0:complex->bool`; `O:R ring`; `j:R->bool`; `iota:complex->R`;
    `rho:(A->A)->R^2^2`; `P:(A#A)option`; `Q:(A#A)option`]
   ML_RESREP_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `O:R ring`; `j:R->bool`; `s0:complex->bool`;
    `iota:complex->R`; `rho:(A->A)->R^2^2`;
    `qcoefficient (&1) (fm:complex->complex)`; `M:num`; `p:num`]
   ML_RESREP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (O:R ring) j`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
   ML_RESREP_EC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] ML_RESREP_EC_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))] THEN
    ASSUME_TAC(CONJUNCT1 th)) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep])) THEN
  (* the base change of the p-torsion is along a monomorphism *)
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `quotient_ring (O:R ring) j`;
    `ring_of_int (quotient_ring (O:R ring) j)`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,
                    ring_of_int k A6) p (P,Q)`;
    `q:num`] GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INTEGER_MOD_RING_OF_INT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  (* it is equivalent to the reduction of rho, which is unramified *)
  MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_EQUIV THEN
  EXISTS_TAC
   `\t:A->A. ring_matrix_map (ring_coset (O:R ring) j)
               ((rho:(A->A)->R^2^2) t)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_SYM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE THEN
    EXISTS_TAC `O:R ring` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]]);;

(* ------------------------------------------------------------------------- *)
(* Second consequence of the core: the congruence holds at EVERY good prime  *)
(* l not dividing M p (also at those of the exceptional set Sp). At a        *)
(* Frobenius element at l the equivalent representations have the same       *)
(* trace: the image of qcoefficient (&1) fm l on one side, of ec_ap on the   *)
(* other.                                                                    *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_CONGRUENCE = prove
 (`!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) M
    (fm:complex->complex) (m:complex->bool) (Sp:num->bool)
    (s0:complex->bool) (O:R ring) (j:R->bool) (iota:complex->R)
    (rho:(A->A)->R^2^2) l.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
        ~(M = 0) /\ FINITE Sp /\
        (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
             ~(l divides M) /\ ~(l = p) /\ ~(l IN Sp)
             ==> ring_sub (ring_of_integers complex_ring)
                 (qcoefficient (&1) fm l)
                   (Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l))) IN m) /\
        s0 subring_of complex_ring /\ (!n. qcoefficient (&1) fm n IN s0) /\
        maximal_ideal O j /\ ring_of_num O p IN j /\
        ring_homomorphism(subring_generated complex_ring s0,O) iota /\
        (!x. x IN s0 ==> (iota x IN j <=> x IN m)) /\
        galois_rep_adic (subfield_generated k {},k) I O j rho /\
        (!l v m' t.
           prime l /\ ~(l divides M) /\ ~(l = p) /\
           valuation_lies_over k (v,m') l /\
           is_frobenius_at (subfield_generated k {},k) I (v,m') l t
           ==> ring_matrix_trace O (rho t) = iota(qcoefficient (&1) fm l) /\
               ring_matrix_det O (rho t) = ring_of_num O l) /\
        prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\
        ~(l divides M) /\ ~(l = p)
        ==> ring_sub (ring_of_integers complex_ring) (qcoefficient (&1) fm l)
              (Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l))) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `p:num`]
   ML_RESREP_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M:num`; `fm:complex->complex`; `m:complex->bool`; `Sp:num->bool`;
    `s0:complex->bool`; `O:R ring`; `j:R->bool`; `iota:complex->R`;
    `rho:(A->A)->R^2^2`; `P:(A#A)option`; `Q:(A#A)option`]
   ML_RESREP_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `O:R ring`; `j:R->bool`; `s0:complex->bool`;
    `iota:complex->R`; `rho:(A->A)->R^2^2`;
    `qcoefficient (&1) (fm:complex->complex)`; `M:num`; `p:num`]
   ML_RESREP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (O:R ring) j`; `A1:int`; `A2:int`; `A3:int`;
    `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
   ML_RESREP_EC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  (* a Frobenius element at l *)
  MP_TAC(ISPECL [`k:A ring`; `l:num`] SER_PLACE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_TAC `m':A->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`; `v:A->bool`; `m':A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A->A`) THEN
  SUBGOAL_THEN
   `(t:A->A) IN
    group_carrier (galois_group (subfield_generated (k:A ring) {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated (k:A ring) {},k) I
        ((v:A->bool),(m':A->bool)) l (t:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  (* the congruence is an equation in the residue field *)
  MP_TAC(ISPECL
   [`quotient_ring (O:R ring) j`; `s0:complex->bool`;
    `\x:complex. ring_coset (O:R ring) j ((iota:complex->R) x)`;
    `m:complex->bool`; `qcoefficient (&1) (fm:complex->complex) l`;
    `ec_ap (A1,A2,A3,A4,A6) l`] ML_RESREP_CONGRUENCE_HOM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  (* equal traces at the Frobenius element *)
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [residual_galois_rep])) THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `quotient_ring (O:R ring) j`;
    `\t:A->A. ring_matrix_map (ring_of_int (quotient_ring (O:R ring) j))
                (ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p (P,Q) t)`;
    `\t:A->A. ring_matrix_map (ring_coset (O:R ring) j)
                ((rho:(A->A)->R^2^2) t)`;
    `t:A->A`] GALOIS_REP_EQUIV_CHARPOLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL
   [`l:num`; `v:A->bool`; `m':A->bool`; `t:A->A`])) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* The main theorems.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ML_LL_UNR: a prime q other than p that does not divide the level M of a   *)
(* form congruent to the curve is unramified in the p-torsion.               *)
(* ------------------------------------------------------------------------- *)

let ML_LL_UNR = prove
 (`!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) M q.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
       ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ec_semistable_model
       (A1,A2,A3,A4,A6) /\ ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
       ~(M = 0) /\ ec_residually_modular_of_level (A1,A2,A3,A4,A6) p (M)
       /\ prime q /\ ~(q = p) /\
     ~(q divides M)
     ==> ec_galois_unramified_at (subfield_generated k {},k) I
       (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,ring_of_int k
       A4,ring_of_int k A6) p q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE I [ec_residually_modular_of_level]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:complex->complex`
   (X_CHOOSE_THEN `m:complex->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `fm:complex->complex`; `m:complex->bool`; `p:num`]
   ML_RESREP_EIGENFORM_ADIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->bool`
   (X_CHOOSE_THEN `O:(num->num->complex->bool) ring`
    (X_CHOOSE_THEN `j:(num->num->complex->bool)->bool`
     (X_CHOOSE_THEN `iota:complex->num->num->complex->bool`
      (X_CHOOSE_THEN `rho:(A->A)->(num->num->complex->bool)^2^2`
        STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M:num`; `fm:complex->complex`; `m:complex->bool`; `{}:num->bool`;
    `s0:complex->bool`; `O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`;
    `iota:complex->num->num->complex->bool`;
    `rho:(A->A)->(num->num->complex->bool)^2^2`; `q:num`]
   ML_RESREP_UNRAMIFIED) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* ML_RM_EXC: an eigenform of level M that is congruent to the curve at the  *)
(* good primes not dividing M p outside a finite set Sp is congruent to it   *)
(* at all of them: the curve is residually modular of level M.               *)
(* ------------------------------------------------------------------------- *)

let ML_RM_EXC = prove
 (`!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) M
  (fm:complex->complex) m Sp.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
       ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ec_semistable_model
       (A1,A2,A3,A4,A6) /\ ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
       ~(M = 0) /\ gamma0_normalized_eigenform M 2 fm /\
     maximal_ideal (ring_of_integers complex_ring) m /\ Cx(&p) IN m /\
     FINITE Sp /\
     (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\ ~(l divides
       M) /\ ~(l = p) /\
          ~(l IN Sp)
          ==> qcoefficient (&1) fm l IN
              ring_carrier(ring_of_integers complex_ring) /\
              ring_sub (ring_of_integers complex_ring) (qcoefficient (&1) fm l)
                       (Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l))) IN m)
     ==> ec_residually_modular_of_level (A1,A2,A3,A4,A6) p (M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ec_residually_modular_of_level] THEN
  MAP_EVERY EXISTS_TAC [`fm:complex->complex`; `m:complex->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `fm:complex->complex`; `m:complex->bool`; `p:num`]
   ML_RESREP_EIGENFORM_ADIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->bool`
   (X_CHOOSE_THEN `O:(num->num->complex->bool) ring`
    (X_CHOOSE_THEN `j:(num->num->complex->bool)->bool`
     (X_CHOOSE_THEN `iota:complex->num->num->complex->bool`
      (X_CHOOSE_THEN `rho:(A->A)->(num->num->complex->bool)^2^2`
        STRIP_ASSUME_TAC))))) THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(s0:complex->bool) SUBSET
      ring_carrier(ring_of_integers complex_ring)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M:num`; `fm:complex->complex`; `m:complex->bool`; `Sp:num->bool`;
    `s0:complex->bool`; `O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`;
    `iota:complex->num->num->complex->bool`;
    `rho:(A->A)->(num->num->complex->bool)^2^2`; `l:num`]
   ML_RESREP_CONGRUENCE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The newform of the eigenform of a residually modular curve: a normalized  *)
(* newform f0 of a level M0 dividing M with the coefficients of the          *)
(* eigenform at the primes not dividing M (NEWFORM_OF_EIGEN of               *)
(* FLT/mf_newforms.ml), so congruent to the curve at the good primes         *)
(* not dividing M p. No Galois representation is used.                       *)
(* ------------------------------------------------------------------------- *)

let ML_RESREP_NEWFORM_RM = prove
 (`!(p:num) (a1:int) (a2:int) (a3:int) (a4:int) (a6:int) M.
     ~(M = 0) /\ ec_residually_modular_of_level (a1,a2,a3,a4,a6) p M
     ==> ?M0 (f0:complex->complex) (mi:complex->bool).
            M0 divides M /\ newform M0 2 f0 /\
                qcoefficient (&1) f0 1 = Cx(&1) /\
            gamma0_normalized_eigenform M0 2 f0 /\
            maximal_ideal (ring_of_integers complex_ring) mi /\
            Cx(&p) IN mi /\
            (!l. prime l /\ ec_good_prime_for (a1,a2,a3,a4,a6) l /\
                 ~(l divides M) /\ ~(l = p)
                 ==> qcoefficient (&1) f0 l IN
                     ring_carrier (ring_of_integers complex_ring) /\
                     ring_sub (ring_of_integers complex_ring)
                       (qcoefficient (&1) f0 l)
                       (Cx(real_of_int(ec_ap (a1,a2,a3,a4,a6) l))) IN mi)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [ec_residually_modular_of_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `fm:complex->complex`
   (X_CHOOSE_THEN `m:complex->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [gamma0_normalized_eigenform]) THEN
  MP_TAC(SPEC `2` NEWFORM_OF_EIGEN) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(MP_TAC o SPECL [`M:num`; `fm:complex->complex`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `2`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      EXISTS_TAC `qcoefficient (&1) (fm:complex->complex) n` THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKE THEN
      EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[ARITH]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num`
   (X_CHOOSE_THEN `f0:complex->complex` STRIP_ASSUME_TAC)) THEN
  (* the coefficients at the primes not dividing M *)
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M)
        ==> qcoefficient (&1) (f0:complex->complex) l =
            qcoefficient (&1) (fm:complex->complex) l`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0) /\ coprime(l,M)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`M:num`; `2`; `fm:complex->complex`; `l:num`;
      `qcoefficient (&1) (f0:complex->complex) l`] HECKE_EIGEN_QCOEFF_GAMMA0)
      THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides M` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`M0:num`; `f0:complex->complex`; `m:complex->bool`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [normnew]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NORMNEW_GAMMA0_NORMALIZED_EIGENFORM THEN
    ASM_REWRITE_TAC[ARITH];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ML_NEWFORM_RM_ALL: the same newform is congruent to the curve at every    *)
(* good prime not dividing M0 p (the primes dividing M are an exceptional    *)
(* set for the level M0).                                                    *)
(* ------------------------------------------------------------------------- *)

let ML_NEWFORM_RM_ALL = prove
 (`!(k:A ring) (p:num) (A1:int) (A2:int) (A3:int) (A4:int) (A6:int) M.
     qbar_setting k /\ prime p /\ ~(p = 2) /\
       ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ ec_semistable_model
       (A1,A2,A3,A4,A6) /\ ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) p /\
       ~(M = 0) /\ ec_residually_modular_of_level (A1,A2,A3,A4,A6) p (M)
     ==> ?M0 (f0:complex->complex) (mi:complex->bool).
            M0 divides M /\ newform M0 2 f0 /\
                qcoefficient (&1) f0 1 = Cx(&1) /\
            gamma0_normalized_eigenform M0 2 f0 /\
            maximal_ideal (ring_of_integers complex_ring) mi /\
            Cx(&p) IN mi /\
            (!l. prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\ ~(l
              divides M0) /\ ~(l = p)
                 ==> qcoefficient (&1) f0 l IN
                     ring_carrier (ring_of_integers complex_ring) /\
                     ring_sub (ring_of_integers complex_ring)
                       (qcoefficient (&1) f0 l)
                       (Cx(real_of_int(ec_ap (A1,A2,A3,A4,A6) l))) IN mi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `M:num`]
   ML_RESREP_NEWFORM_RM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num`
   (X_CHOOSE_THEN `f0:complex->complex`
    (X_CHOOSE_THEN `mi:complex->bool` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(M0 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides M` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`M0:num`; `f0:complex->complex`; `mi:complex->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `M0:num`; `f0:complex->complex`; `mi:complex->bool`;
    `p:num`] ML_RESREP_EIGENFORM_ADIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->bool`
   (X_CHOOSE_THEN `O:(num->num->complex->bool) ring`
    (X_CHOOSE_THEN `j:(num->num->complex->bool)->bool`
     (X_CHOOSE_THEN `iota:complex->num->num->complex->bool`
      (X_CHOOSE_THEN `rho:(A->A)->(num->num->complex->bool)^2^2`
        STRIP_ASSUME_TAC))))) THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(s0:complex->bool) SUBSET
      ring_carrier(ring_of_integers complex_ring)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `p:num`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `M0:num`; `f0:complex->complex`; `mi:complex->bool`;
    `{d:num | d divides M}`;
    `s0:complex->bool`; `O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`;
    `iota:complex->num->num->complex->bool`;
    `rho:(A->A)->(num->num->complex->bool)^2^2`; `l:num`]
   ML_RESREP_CONGRUENCE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_frame_resrep_saved_interface;;
type_invention_error := ml_frame_resrep_saved_tie;;
