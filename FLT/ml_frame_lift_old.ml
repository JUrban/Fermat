(* ========================================================================= *)
(* Modularity lifting, the frame: lifting the residual representation of a   *)
(* semistable elliptic curve that is multiplicative at p. Part 1: the        *)
(* lemmas on the side of the curve.                                          *)
(*                                                                           *)
(* Setting: qb an algebraically closed field of characteristic 0, Galois     *)
(* over its prime subfield (qbar_setting qb); an integral model (A1,..,A6)   *)
(* with nonzero discriminant, semistable, with irreducible p-torsion for an  *)
(* odd prime p that divides the discriminant.                                *)
(*                                                                           *)
(* What the file contains.                                                   *)
(*   ML_LIFT_CHAIN       an enumeration without repetition of the primes     *)
(*                       q <> p that are bad for the model and unramified in *)
(*                       the p-torsion (the primes that the ladder inserts). *)
(*   ML_LIFT_FRAME       the finite set Smin (p and the primes ramified in   *)
(*                       the p-torsion), the set Sp of the ideals they       *)
(*                       generate, and a place of qb over every prime.       *)
(*   ML_LIFT_COEFF_RING  the coefficient ring: for a normalized eigenform    *)
(*                       and a maximal ideal mi over p of the algebraic      *)
(*                       integers, a complete discrete valuation ring of     *)
(*                       characteristic 0 with finite residue field that     *)
(*                       receives the ring of the coefficients, with mi as   *)
(*                       the preimage of its maximal ideal, and holds a      *)
(*                       primitive p-th root of unity and a square root of   *)
(*                       every natural number below p; ML_LIFT_COEFF_DATA:   *)
(*                       the same with the residue field, the residue map    *)
(*                       and a homomorphism from the p-adic integers.        *)
(*   ML_LIFT_TATE_MULT   the Tate module of the curve over the coefficient   *)
(*                       ring, conjugated so that it reduces to the          *)
(*                       p-torsion in a GIVEN basis: adic, unramified at the *)
(*                       good primes other than p, cyclotomic determinant,   *)
(*                       ordinary at p, unipotent on inertia at the bad      *)
(*                       primes other than p, trace ec_ap at the Frobenius   *)
(*                       elements of the good primes.                        *)
(*   ML_LIFT_DELTA       the determinant character: a function delta' with   *)
(*                       values in the coefficient ring that factors through *)
(*                       the restriction to the maximal extension unramified *)
(*                       outside Sp, lifts the determinant of the residual   *)
(*                       representation and is cyclotomic.                   *)
(*   ML_LIFT_RES_ORDINARY, ML_LIFT_RES_FLAT, ML_LIFT_RES_TANGENT             *)
(*                       the residual representation at p: ordinary; a flat  *)
(*                       Galois module at the place as soon as it has a flat *)
(*                       adic lift; the flat tangent bound.                  *)
(*   ML_LIFT_HINGE       from an eigenform whose coefficients are the traces *)
(*                       of a representation with the Frobenius traces of    *)
(*                       the curve to the equality of the coefficients at    *)
(*                       the good primes other than p.                       *)
(* General lemmas stand where they are used:                                 *)
(* GALOIS_REP_ADIC_EQUIV, GALOIS_REP_ADIC_IMP_HOMOMORPHISM,                  *)
(* COMPLEX_INTEGER_SPAN_ADJOIN_ROOT, COMPLEX_INTEGER_SPAN_ADJOIN_ROOTS,      *)
(* RING_QUADRATIC_SPLITS_OF_SQUARE_ROOTS. No new definitions.                *)
(*                                                                           *)
(* How the proofs go: see the comments of the sections.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 19 theorems of this file are kept.  *)

let ml_frame_lift_old_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_frame_resrep.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_tate.ml";;
type_invention_error := false;;
needs "FLT/ml_frame_exact_traces.ml";;
type_invention_error := false;;
needs "Elliptic/ecflatadic.ml";;
type_invention_error := false;;
needs "FLT/adicresidue.ml";;
type_invention_error := false;;
needs "FLT/kummerfinite.ml";;
type_invention_error := false;;
needs "FLT/unipotentflat.ml";;
type_invention_error := false;;
needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/twprimesq.ml";;
needs "FLT/contduality.ml";;
needs "FLT/gslocalization.ml";;
needs "FLT/sunit_h3.ml";;
needs "FLT/gseuler.ml";;
needs "FLT/gstail.ml";;
needs "FLT/poitoutate.ml";;
needs "FLT/gsselmer.ml";;
needs "FLT/levelbounds.ml";;
needs "FLT/tamepowers.ml";;
needs "FLT/ordline.ml";;
needs "FLT/flatordline.ml";;
needs "FLT/ordinaryline_lemmas.ml";;
type_invention_error := false;;
needs "FLT/datumord.ml";;
type_invention_error := ml_frame_lift_old_saved_tie;;

let ml_frame_lift_old_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ========================================================================= *)
(* The sets of primes and the places.                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A good prime q <> p is unramified in the p-torsion (the theorem           *)
(* EC_GALOIS_REP_UNRAMIFIED of Elliptic/ecgalfrob.ml for a basis, and the    *)
(* bridge ML_RESREP_EC_REP between the representation and the torsion).      *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_UNR_GOOD = prove
 (`!(qb:A ring) p q A1 A2 A3 A4 A6.
        qbar_setting qb /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ prime q /\ ~(q = p) /\
        ec_good_prime_for (A1,A2,A3,A4,A6) q
        ==> ec_galois_unramified_at (subfield_generated qb {},qb) I
              (qb,ring_of_int qb A1,ring_of_int qb A2,ring_of_int qb A3,
               ring_of_int qb A4,ring_of_int qb A6) p q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_good_prime_for] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`] ML_RESREP_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:(A#A)option`; `Q:(A#A)option`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
    ML_RESREP_EC_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MATCH_MP_TAC EC_GALOIS_REP_UNRAMIFIED THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* Smin = p and the primes q <> p that are ramified in the p-torsion (they   *)
(* divide the discriminant, so they are finitely many); Sp = the ideals that *)
(* the elements of Smin generate in the integers of the prime subfield; a    *)
(* place of qb over every prime (SER_PLACE_EXISTS of Elliptic/ecfreyp.ml).   *)
(* These are the parameter clauses of the minimal R = T theorems.            *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_FRAME = prove
 (`!(qb:A ring) p A1 A2 A3 A4 A6.
        qbar_setting qb /\ prime p /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)
        ==> ?(Sp:(A->bool)->bool) Smin (Vq:num->A->bool) (M:num->A->bool).
              FINITE Sp /\
              ideal_generated (ring_of_integers(subfield_generated qb {}))
                {ring_of_num qb p} IN Sp /\
              FINITE Smin /\ p IN Smin /\
              (!q. q IN Smin
                   ==> prime q /\
                       ideal_generated
                        (ring_of_integers(subfield_generated qb {}))
                        {ring_of_num qb q} IN Sp) /\
              (!q. prime q ==> valuation_lies_over qb (Vq q,M q) q) /\
              (!P. P IN Sp
                   ==> ?q. q IN Smin /\
                           P = ideal_generated
                                (ring_of_integers(subfield_generated qb {}))
                                {ring_of_num qb q}) /\
              (!q. prime q /\ ~(q = p)
                   ==> (q IN Smin <=>
                        ~ec_galois_unramified_at
                          (subfield_generated qb {},qb) I
                          (qb,ring_of_int qb A1,ring_of_int qb A2,
                           ring_of_int qb A3,ring_of_int qb A4,
                           ring_of_int qb A6) p q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  ABBREV_TAC
   `sm = p INSERT
         {q | prime q /\ ~(q = p) /\
              ~ec_galois_unramified_at (subfield_generated (qb:A ring) {},qb)
                 I (qb,ring_of_int qb A1,ring_of_int qb A2,
                    ring_of_int qb A3,ring_of_int qb A4,
                    ring_of_int qb A6) p q}` THEN
  SUBGOAL_THEN `FINITE(sm:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sm" THEN REWRITE_TAC[FINITE_INSERT] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{d:num | (&d:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)}` THEN
    ASM_SIMP_TAC[FINITE_NUM_INT_DIVISORS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ML_LIFT_UNR_GOOD; ec_good_prime_for];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(Vq:num->A->bool) (M:num->A->bool).
        !q. prime q ==> valuation_lies_over (qb:A ring) (Vq q,M q) q`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `q:num` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC SER_PLACE_EXISTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE (\q. ideal_generated
                 (ring_of_integers(subfield_generated (qb:A ring) {}))
                 {ring_of_num qb q}) (sm:num->bool)`;
    `sm:num->bool`; `Vq:num->A->bool`; `M:num->A->bool`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `p:num` THEN
    EXPAND_TAC "sm" THEN REWRITE_TAC[IN_INSERT];
    FIRST_ASSUM ACCEPT_TAC;
    EXPAND_TAC "sm" THEN REWRITE_TAC[IN_INSERT];
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(q:num) IN sm` THEN EXPAND_TAC "sm" THEN
      REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `q:num` THEN
      ASM_REWRITE_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[FORALL_IN_IMAGE] THEN MESON_TAC[];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN EXPAND_TAC "sm" THEN
    ASM_REWRITE_TAC[IN_INSERT; IN_ELIM_THM]]);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An adic representation stays adic under conjugation (galois_rep_equiv):   *)
(* the conjugate is the composition with the inner automorphism of the       *)
(* general linear group, and where the reduction of the one is the identity  *)
(* so is the reduction of the other.                                         *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_EQUIV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r1:(B->B)->R^N^N) r2.
        ring_ideal a j /\
        galois_rep_adic (k,l) h a j r1 /\
        galois_rep_equiv (k,l) h a r1 r2
        ==> galois_rep_adic (k,l) h a j r2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_adic; galois_rep_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "cont"))
   (X_CHOOSE_THEN `c:R^N^N`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))))) THEN
  SUBGOAL_THEN
   `!ga. ga IN group_carrier(galois_group(k:A ring,l:B ring) h)
        ==> (r2:(B->B)->R^N^N) ga =
            group_conjugation (general_linear_group a) c (r1 ga)`
  (LABEL_TAC "eqg") THENL
   [REWRITE_TAC[group_conjugation; GENERAL_LINEAR_GROUP] THEN
    USE_THEN "eq" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!ga. ga IN group_carrier(galois_group(k:A ring,l:B ring) h)
        ==> (r1:(B->B)->R^N^N) ga IN group_carrier(general_linear_group a)`
  (LABEL_TAC "r1in") THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o REWRITE_RULE[GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `group_conjugation (general_linear_group (a:R ring)) (c:R^N^N) o
      (r1:(B->B)->R^N^N)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `general_linear_group (a:R ring):(R^N^N)group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION];
      ASM_SIMP_TAC[o_THM; group_conjugation; GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_adic_continuous] THEN X_GEN_TAC `n:num` THEN
  USE_THEN "cont" (MP_TAC o SPEC `n:num` o
    REWRITE_RULE[galois_rep_adic_continuous]) THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "lev"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `ga:B->B` THEN STRIP_TAC THEN
  USE_THEN "lev" (MP_TAC o SPEC `ga:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group a,
      general_linear_group (quotient_ring a (ideal_pow a j n)))
     (ring_matrix_map (ring_coset (a:R ring) (ideal_pow a j n)):
      R^N^N->(R->bool)^N^N)`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  USE_THEN "r1in" (MP_TAC o SPEC `ga:B->B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "eqg" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[group_conjugation] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LID; GROUP_MUL_RINV]);;

(* ========================================================================= *)
(* The Tate module over the coefficient ring.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A homomorphism fz from the p-adic integers to a ring l maps the ideal (p) *)
(* into every ideal of l that contains the natural number p.                 *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_PADIC_IDEAL = prove
 (`!(l:L ring) j (fz:(num->int->bool)->L) p.
        prime p /\ ring_homomorphism (padic_integer_ring p,l) fz /\
        ring_ideal l j /\ ring_of_num l p IN j
        ==> IMAGE fz (ideal_generated (padic_integer_ring p)
                        {padic_integer_map p (&p)}) SUBSET j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `ideal_generated (l:L ring)
      (IMAGE (fz:(num->int->bool)->L) {padic_integer_map p (&p)})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE THEN
    ASM_SIMP_TAC[SING_SUBSET; PADIC_INTEGER_MAP_RING_OF_INT; RING_OF_INT];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[IMAGE_CLAUSES; SING_SUBSET;
                 PADIC_INTEGER_MAP_RING_OF_INT] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* The Tate module, mapped to l by fz and reduced by a homomorphism pl to a  *)
(* ring k of characteristic p, is the p-torsion in the basis (P 1,Q 1),      *)
(* mapped to k by ring_of_int (EC_TATE_REP_RESIDUAL of Elliptic/ecgalq.ml:   *)
(* entry by entry the two differ by an element of the ideal (p), which the   *)
(* composite homomorphism kills).                                            *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TATE_RESIDUAL = prove
 (`!(qb:A ring) (l:L ring) (k:K ring) (pl:L->K) (fz:(num->int->bool)->L)
    A1 A2 A3 A4 A6 p P Q ga.
        qbar_setting qb /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ ring_homomorphism (l,k) pl /\ ring_char k = p /\
        ring_homomorphism (padic_integer_ring p,l) fz /\
        ec_tate_bases (qb,ring_of_int qb A1,ring_of_int qb A2,
                       ring_of_int qb A3,ring_of_int qb A4,
                       ring_of_int qb A6) p (P,Q) /\
        ga IN group_carrier(galois_group(subfield_generated qb {},qb) I)
        ==> ring_matrix_map pl
             (ring_matrix_map fz
               (ec_tate_rep (qb,ring_of_int qb A1,ring_of_int qb A2,
                             ring_of_int qb A3,ring_of_int qb A4,
                             ring_of_int qb A6) p (P,Q) ga)) =
            ring_matrix_map (ring_of_int k)
             (ec_galois_rep (qb,ring_of_int qb A1,ring_of_int qb A2,
                             ring_of_int qb A3,ring_of_int qb A4,
                             ring_of_int qb A6) p (P 1,Q 1) ga)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
    `ring_of_int qb A1:A`; `ring_of_int qb A2:A`; `ring_of_int qb A3:A`;
    `ring_of_int qb A4:A`; `ring_of_int qb A6:A`; `p:num`;
    `P:num->(A#A)option`; `Q:num->(A#A)option`; `ga:A->A`]
   EC_TATE_REP_RESIDUAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "res") THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`] ML_EXACT_TATE_ADIC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[galois_rep_adic; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(MP_TAC o SPEC `ga:A->A` o CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ring_matrix] o CONJUNCT1) THEN
  ABBREV_TAC
   `jp = ideal_generated (padic_integer_ring p)
                         {padic_integer_map p (&p)}` THEN
  ABBREV_TAC `psi = (pl:L->K) o (fz:(num->int->bool)->L)` THEN
  SUBGOAL_THEN `ring_homomorphism (padic_integer_ring p,k:K ring) psi`
  ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN jp ==> (psi:(num->int->bool)->K) x = ring_0 k`
  (LABEL_TAC "kill") THENL
   [MP_TAC(ISPECL [`k:K ring`; `{ring_0 (k:K ring)}`;
                   `psi:(num->int->bool)->K`; `p:num`]
      ML_LIFT_PADIC_IDEAL) THEN
    ASM_REWRITE_TAC[RING_IDEAL_0; IN_SING; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. (pl:L->K) ((fz:(num->int->bool)->L) x) = psi x`
  ASSUME_TAC THENL [EXPAND_TAC "psi" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `i':num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  USE_THEN "res" (MP_TAC o AP_TERM
    `(\mm:((num->int->bool)->bool)^2^2. mm$i$i')`) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o lhand o snd) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "jp" THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED;
                 PADIC_INTEGER_MAP_RING_OF_INT; RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "kill" (MP_TAC o C MATCH_MP th)) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 PADIC_INTEGER_MAP_RING_OF_INT; RING_OF_INT;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
  REWRITE_TAC[RING_OF_INT] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `padic_integer_ring p` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The matrices of the Tate module have their entries in the p-adic integers *)
(* (the representation is a homomorphism to the general linear group).       *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_TATE_MATRIX = prove
 (`!(qb:A ring) A1 A2 A3 A4 A6 p P Q ga.
        qbar_setting qb /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\
        ec_tate_bases (qb,ring_of_int qb A1,ring_of_int qb A2,
                       ring_of_int qb A3,ring_of_int qb A4,
                       ring_of_int qb A6) p (P,Q) /\
        ga IN group_carrier(galois_group(subfield_generated qb {},qb) I)
        ==> ring_matrix (padic_integer_ring p)
             (ec_tate_rep (qb,ring_of_int qb A1,ring_of_int qb A2,
                           ring_of_int qb A3,ring_of_int qb A4,
                           ring_of_int qb A6) p (P,Q) ga)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`] ML_EXACT_TATE_ADIC) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[galois_rep_adic; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(MP_TAC o SPEC `ga:A->A` o CONJUNCT1 o CONJUNCT1) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The determinant character.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let rw be a homomorphism of the Galois group to GL2(l) with cyclotomic    *)
(* determinant that reduces to r, and let r factor through the restriction   *)
(* res to the maximal extension unramified outside Sp, (p) in Sp. Then       *)
(*   delta' f = det (rw h),  h any element of the Galois group with the      *)
(*                           restriction of f,                               *)
(* has its values in l on the group G' of that extension, lifts the          *)
(* determinant of r there, factors through res, and is cyclotomic through    *)
(* res: the roots of unity of p-power order lie in the extension (ROOT_OF_   *)
(* UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE of FLT/kummerfinite.ml), so h acts       *)
(* on them as f does. These are the clauses of the R = T theorems on the     *)
(* character delta'.                                                         *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_DELTA = prove
 (`!(qb:A ring) (Sp:(A->bool)->bool) (G':(A->A)group) (res:(A->A)->A->A)
    p (k:K ring) (r:(A->A)->K^2^2) (l:L ring) (pl:L->K)
    (rw:(A->A)->L^2^2).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        G' = galois_group
              (subfield_generated qb {},subfield_generated qb
                (maximal_unramified_outside (subfield_generated qb {},qb) I
                  Sp)) I /\
        res = (\f x. if x IN maximal_unramified_outside
                (subfield_generated qb {},qb) I Sp then f x else x) /\
        prime p /\
        ideal_generated (ring_of_integers(subfield_generated qb {}))
          {ring_of_num qb p} IN Sp /\
        field k /\ ring_homomorphism (l,k) pl /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group k) r /\
        (!ga. r ga = r (res ga)) /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group l) rw /\
        (!ga. ga IN group_carrier(galois_group(subfield_generated qb {},qb) I)
             ==> ring_matrix_map pl (rw ga) = r ga) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl) rw p
        ==> ?delta':(A->A)->L.
              (!ga. ga IN group_carrier G'
                   ==> delta' ga IN ring_carrier l /\
                       module_det k (free_module k {i | i < 2})
                         (matrix_action k r ga) = pl (delta' ga)) /\
              (!f. delta' f = delta' (res f)) /\
              (!f e c.
                   f IN group_carrier
                         (galois_group(subfield_generated qb {},qb) I) /\
                   (!z. z IN ring_carrier qb /\
                        ring_pow qb z (p EXP e) = ring_1 qb
                        ==> f z = ring_pow qb z c)
                   ==> ring_sub l (delta' (res f)) (ring_of_num l c) IN
                       ideal_generated l {ring_of_num l (p EXP e)})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (fun th ->
    if is_forall(concl th) && is_eq(snd(dest_forall(concl th)))
    then ASSUME_TAC(GSYM th)
    else if is_eq(concl th) && is_var(lhs(concl th)) &&
            mem (fst(dest_var(lhs(concl th)))) ["res"; "G'"]
    then ASSUME_TAC(SYM th)
    else ASSUME_TAC th)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPEC `qb:A ring` NUMBER_FIELD_PRIME_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`;
                 `Sp:(A->bool)->bool`]
    GALOIS_GROUP_UNRAMIFIED_OUTSIDE_RESTRICTION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(LABEL_TAC "onto" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!(f:A->A) x.
        (res:(A->A)->A->A) f x =
        if x IN maximal_unramified_outside
                 (subfield_generated (qb:A ring) {},qb) I
                 (Sp:(A->bool)->bool)
        then f x else x`
  (LABEL_TAC "resdef") THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) && is_var(rhs(concl th)) &&
         fst(dest_var(rhs(concl th))) = "res"
      then REWRITE_TAC[SYM th] else NO_TAC);
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    mem (fst(dest_var(rhs(concl th)))) ["res"; "G'"]))) THEN
  SUBGOAL_THEN `!f:A->A. (res:(A->A)->A->A) (res f) = res f`
  (LABEL_TAC "idem") THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    USE_THEN "resdef" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A.
        f IN group_carrier
              (galois_group(subfield_generated (qb:A ring) {},qb) I)
        ==> (@h. h IN group_carrier
                       (galois_group(subfield_generated qb {},qb) I) /\
                 (res:(A->A)->A->A) h = res f) IN
            group_carrier(galois_group(subfield_generated qb {},qb) I) /\
            res (@h. h IN group_carrier
                           (galois_group(subfield_generated qb {},qb) I) /\
                     res h = res f) = res f`
  (LABEL_TAC "sel") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `f:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\f:A->A. ring_matrix_det (l:L ring)
      ((rw:(A->A)->L^2^2)
       (@h. h IN group_carrier
                  (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
            (res:(A->A)->A->A) h = res f))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `ga:A->A` THEN DISCH_TAC THEN REWRITE_TAC[RING_MATRIX_DET] THEN
    SUBGOAL_THEN
     `?hz:A->A.
        hz IN group_carrier
               (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
        (res:(A->A)->A->A) hz = ga`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "onto" (MP_TAC o SPEC `ga:A->A` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MESON_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "ga")) THEN
    USE_THEN "idem" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sel" (MP_TAC o SPEC `hz:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `h1 = @h:A->A.
             h IN group_carrier
                   (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
             (res:(A->A)->A->A) h = res (hz:A->A)` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(r:(A->A)->K^2^2) h1 = r (hz:A->A)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `matrix_action k (r:(A->A)->K^2^2) ((res:(A->A)->A->A) hz) =
      matrix_action k r h1`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; matrix_action] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`k:K ring`; `galois_group(subfield_generated (qb:A ring) {},qb) I`;
      `r:(A->A)->K^2^2`; `h1:A->A`] MODULE_DET_MATRIX_ACTION)) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_matrix (l:L ring) ((rw:(A->A)->L^2^2) h1)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (galois_group(subfield_generated (qb:A ring) {},qb) I,
          general_linear_group (l:L ring)) (rw:(A->A)->L^2^2)` THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  IN_GENERAL_LINEAR_GROUP] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`;
                   `(rw:(A->A)->L^2^2) h1`] RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `f:A->A` THEN USE_THEN "idem" (fun th -> REWRITE_TAC[th]);
    MAP_EVERY X_GEN_TAC [`f:A->A`; `e:num`; `c:num`] THEN STRIP_TAC THEN
    USE_THEN "idem" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sel" (MP_TAC o SPEC `f:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `h1 = @h:A->A.
             h IN group_carrier
                   (galois_group(subfield_generated (qb:A ring) {},qb) I) /\
             (res:(A->A)->A->A) h = res (f:A->A)` THEN
    STRIP_TAC THEN ASM_CASES_TAC `e = 0` THENL
     [ASM_REWRITE_TAC[EXP; RING_OF_NUM_1] THEN
      SUBGOAL_THEN `ideal_generated (l:L ring) {ring_1 l} = ring_carrier l`
      SUBST1_TAC THENL
       [SIMP_TAC[IDEAL_GENERATED_SING_EQ_CARRIER; RING_1; RING_UNIT_1];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_MATRIX_DET; RING_OF_NUM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`e:num`; `h1:A->A`; `c:num`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [galois_rep_det_cyclotomic]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(z:A) IN maximal_unramified_outside
                (subfield_generated (qb:A ring) {},qb) I
                (Sp:(A->bool)->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ROOT_OF_UNITY_MAXIMAL_UNRAMIFIED_OUTSIDE THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `e:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h1:A->A) z = (f:A->A) z` SUBST1_TAC THENL
     [SUBGOAL_THEN `(res:(A->A)->A->A) h1 z = res f z` MP_TAC THENL
       [AP_THM_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "resdef" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The residual representation at p.                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A representation r that agrees on the Galois group with the p-torsion in  *)
(* a basis (P0,Q0), mapped to a field k of characteristic p, is ordinary at  *)
(* a multiplicative prime p (EC_GALOIS_REP_ORDINARY_AT of Elliptic/          *)
(* ecgalcond.ml over the field with p elements; base change; the predicate   *)
(* depends on the values on the Galois group only).                          *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_RES_ORDINARY = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) A1 A2 A3 A4 A6 p
    (P0:(A#A)option) (Q0:(A#A)option).
        qbar_setting qb /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_semistable_model (A1,A2,A3,A4,A6) /\
        prime p /\ ~(p = 2) /\ ~ec_good_prime_for (A1,A2,A3,A4,A6) p /\
        field k /\ ring_char k = p /\
        ec_torsion_basis (qb,ring_of_int qb A1,ring_of_int qb A2,
                          ring_of_int qb A3,ring_of_int qb A4,
                          ring_of_int qb A6) p (P0,Q0) /\
        (!ga. ga IN group_carrier(galois_group(subfield_generated qb {},qb) I)
             ==> r ga = ring_matrix_map (ring_of_int k)
                        (ec_galois_rep (qb,ring_of_int qb A1,ring_of_int qb A2,
                                        ring_of_int qb A3,ring_of_int qb A4,
                                        ring_of_int qb A6) p (P0,Q0) ga))
        ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I k r p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  SUBGOAL_THEN
   `(&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6) /\
    ~((&p:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~ec_good_prime_for (A1,A2,A3,A4,A6) p` THEN
    REWRITE_TAC[ec_good_prime_for] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ec_semistable_model (A1,A2,A3,A4,A6)` THEN
    REWRITE_TAC[ec_semistable_model] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P0:(A#A)option`; `Q0:(A#A)option`]
    ML_RESREP_EC_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[residual_galois_rep] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`qb:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `P0:(A#A)option`; `Q0:(A#A)option`]
    EC_GALOIS_REP_ORDINARY_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring p,k:K ring) (ring_of_int k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  ABBREV_TAC
   `rb = \ga:A->A. ring_matrix_map (ring_of_int (k:K ring))
           (ec_galois_rep (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,
                           ring_of_int qb A3,ring_of_int qb A4,
                           ring_of_int qb A6) p (P0,Q0) ga)` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (qb:A ring) {},qb) I,
      general_linear_group (k:K ring)) (rb:(A->A)->K^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "rb" THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `integer_mod_ring p` THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_ORDINARY_AT_EQUIV THEN
  EXISTS_TAC `rb:(A->A)->K^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_OF_EQ THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "rb" THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
      `integer_mod_ring p`; `k:K ring`; `ring_of_int (k:K ring)`;
      `ec_galois_rep (qb:A ring,ring_of_int qb A1,ring_of_int qb A2,
                      ring_of_int qb A3,ring_of_int qb A4,
                      ring_of_int qb A6) p (P0:(A#A)option,Q0:(A#A)option)`;
      `p:num`] GALOIS_REP_ORDINARY_AT_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If r has a lift rho over a local ring Th with residue map pT onto the     *)
(* finite field k that is flat at p (galois_rep_flat_at), then r is a flat   *)
(* Galois module at every place over p, in the form in which the minimal     *)
(* R = T theorem takes it. The definition of galois_rep_flat_at gives a flat *)
(* module over the quotient of Th by the kernel J of pT; the map induced by  *)
(* pT on the quotient carries it to k (FLAT_GALOIS_MODULE_FREE_PUSHFORWARD   *)
(* of FLT/flatrep.ml, as in the proof of GALOIS_REP_FLAT_AT_BASE_CHANGE      *)
(* there); FLAT_GALOIS_MODULE_PLACE_OF_RAT_LOCALIZED of FLT/ladderord        *)
(* .ml passes from the localization of Z at p to the valuation ring of the   *)
(* decomposition field.                                                      *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_RES_FLAT = prove
 (`!(qb:A ring) p (v:A->bool) (m:A->bool) (k:K ring) (r:(A->A)->K^2^2)
    (Th:T ring) (pT:T->K) (rho:(A->A)->T^2^2).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ valuation_lies_over qb (v,m) p /\
        FINITE(ring_carrier k) /\ residue_map (Th,k) pT /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group Th) rho /\
        galois_rep_flat_at (subfield_generated qb {},qb) I Th
          (ring_kernel (Th,k) pT) rho p /\
        (!f. f IN group_carrier(galois_group(subfield_generated qb {},qb) I)
             ==> ring_matrix_map pT (rho f) = r f)
        ==> flat_galois_module
             (subring_generated qb
               (v INTER
                fixed_field qb
                 (group_carrier
                   (decomposition_group(subfield_generated qb {},qb) I
                     (m INTER ring_carrier(ring_of_integers qb))))),
              qb) I
             (FST(free_module k {i | i < 2})) (matrix_action k r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FLAT_GALOIS_MODULE_PLACE_OF_RAT_LOCALIZED THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
  ABBREV_TAC `J = ring_kernel (Th:T ring,k:K ring) pT` THEN
  SUBGOAL_THEN `ring_ideal (Th:T ring) J` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [galois_rep_flat_at]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `J:T->bool`)) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Th:T ring`; `k:K ring`; `k:K ring`; `J:T->bool`;
                 `pT:T->K`; `\x:K. x`; `pT:T->K`]
    RING_QUOTIENT_LIFT_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; SUBSET_REFL]; ALL_TAC] THEN
  ABBREV_TAC `q = ring_quotient_lift (Th:T ring) J (pT:T->K)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "qv") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  MP_TAC(ISPECL [`qb:A ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!ga. ga IN group_carrier
               (galois_group(subfield_generated (qb:A ring) {},qb) I)
        ==> ring_matrix (Th:T ring) ((rho:(A->A)->T^2^2) ga) /\
            (r:(A->A)->K^2^2) ga = ring_matrix_map (pT:T->K) (rho ga)`
  (LABEL_TAC "rg") THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated qb (rat_localized_at qb p:A->bool)`; `qb:A ring`;
    `\x:A. x`; `2`; `quotient_ring (Th:T ring) J`; `k:K ring`;
    `q:(T->bool)->K`;
    `matrix_action (quotient_ring (Th:T ring) J)
       (\ga:A->A. ring_matrix_map (ring_coset Th J)
                   ((rho:(A->A)->T^2^2) ga))`;
    `matrix_action (k:K ring) (r:(A->A)->K^2^2)`]
   FLAT_GALOIS_MODULE_FREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  CONJ_TAC THEN X_GEN_TAC `ga:A->A` THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`k:K ring`; `r:(A->A)->K^2^2`; `ga:A->A`]
     MODULE_HOMOMORPHISM_MATRIX_ACTION)) THEN
    USE_THEN "rg" (MP_TAC o SPEC `ga:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN EXISTS_TAC `Th:T ring` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    X_GEN_TAC `w:num->T->bool` THEN STRIP_TAC THEN
    USE_THEN "rg" (MP_TAC o SPEC `ga:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rgeq")) THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`quotient_ring (Th:T ring) J`; `k:K ring`; `q:(T->bool)->K`;
      `\ga:A->A. ring_matrix_map (ring_coset (Th:T ring) J)
                  ((rho:(A->A)->T^2^2) ga)`;
      `ga:A->A`; `w:num->T->bool`] MATRIX_ACTION_RESIDUE)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
      EXISTS_TAC `Th:T ring` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:T` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `Th:T ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[matrix_action] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "rgeq" SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix] o check
     (fun th -> can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "ring_matrix")) (concl th) &&
                not (is_forall(concl th)))) THEN
    DISCH_TAC THEN REWRITE_TAC[CART_EQ] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `i1:num` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* The flat tangent bound of the minimal R = T theorem, from FLAT_TANGENT_   *)
(* BOUND_QBAR_UNCOND of FLT/unipotentflat.ml: the residual                   *)
(* representation is a discrete module of the decomposition group (it has    *)
(* finite level), flat at the place, and its determinant there is the        *)
(* cyclotomic character modulo p (it has a lift rw with cyclotomic           *)
(* determinant: GALOIS_REP_DET_CYCLOTOMIC_CHARACTER of FLT/galrep.ml).       *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_RES_TANGENT = prove
 (`!(qb:A ring) p (v:A->bool) (m:A->bool) (k:K ring) (r:(A->A)->K^2^2)
    (l:L ring) (pl:L->K) (rw:(A->A)->L^2^2).
        ring_char qb = 0 /\ algebraically_closed_field qb /\
        galois_extension(subfield_generated qb {},qb) I /\
        prime p /\ ~(p = 2) /\ valuation_lies_over qb (v,m) p /\
        field k /\ FINITE(ring_carrier k) /\ ring_char k = p /\
        residual_galois_rep (subfield_generated qb {},qb) I k r /\
        residue_map (l,k) pl /\
        flat_galois_module
         (subring_generated qb
           (v INTER
            fixed_field qb
             (group_carrier
               (decomposition_group(subfield_generated qb {},qb) I
                 (m INTER ring_carrier(ring_of_integers qb))))),
          qb) I
         (FST(free_module k {i | i < 2})) (matrix_action k r) /\
        group_homomorphism
         (galois_group(subfield_generated qb {},qb) I,
          general_linear_group l) rw /\
        (!ga. ga IN group_carrier(galois_group(subfield_generated qb {},qb) I)
             ==> ring_matrix_map pl (rw ga) = r ga) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I l
          (ring_kernel (l,k) pl) rw p
        ==> flat_tangent_bound qb (v,m) k (matrix_action k r) pl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(ISPECL
   [`qb:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `k:K ring`;
    `decomposition_group (subfield_generated (qb:A ring) {},qb) I
       (m INTER ring_carrier(ring_of_integers qb))`;
    `subtopology (krull_topology(subfield_generated (qb:A ring) {},qb) I)
       (group_carrier
         (decomposition_group (subfield_generated qb {},qb) I
           (m INTER ring_carrier(ring_of_integers qb))))`;
    `matrix_action (k:K ring) (r:(A->A)->K^2^2)`; `l:L ring`; `pl:L->K`]
   FLAT_TANGENT_BOUND_QBAR) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `galois_group(subfield_generated (qb:A ring) {},qb) I`;
      `krull_topology(subfield_generated (qb:A ring) {},qb) I`;
      `free_module (k:K ring) {i:num | i < 2}`;
      `matrix_action (k:K ring) (r:(A->A)->K^2^2)`;
      `group_carrier
        (decomposition_group (subfield_generated (qb:A ring) {},qb) I
          (m INTER ring_carrier(ring_of_integers qb)))`]
     DISCRETE_GROUP_MODULE_SUBGROUP) THEN
    REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED;
                SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
     [`galois_group(subfield_generated (qb:A ring) {},qb) I`;
      `krull_topology(subfield_generated (qb:A ring) {},qb) I`;
      `k:K ring`; `r:(A->A)->K^2^2`] DISCRETE_GROUP_MODULE_MATRIX_ACTION)) THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`I:A->A`; `subfield_generated (qb:A ring) {}`; `qb:A ring`;
      `general_linear_group (k:K ring):(K^2^2)group`; `r:(A->A)->K^2^2`]
     GALOIS_REP_FINITE_LEVEL_OPEN) THEN
    ASM_REWRITE_TAC[group_kernel; GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  X_GEN_TAC `ga:A->A` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[decomposition_group] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP
    (REWRITE_RULE[SUBSET] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)) THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_2] (ISPECL
   [`k:K ring`; `galois_group(subfield_generated (qb:A ring) {},qb) I`;
    `r:(A->A)->K^2^2`; `ga:A->A`] MODULE_DET_MATRIX_ACTION)) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(r:(A->A)->K^2^2) ga = ring_matrix_map (pl:L->K) ((rw:(A->A)->L^2^2) ga)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (l:L ring) ((rw:(A->A)->L^2^2) ga)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`;
                 `(rw:(A->A)->L^2^2) ga`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `l:L ring`;
    `ring_kernel (l:L ring,k:K ring) pl`; `rw:(A->A)->L^2^2`; `p:num`]
   GALOIS_REP_DET_CYCLOTOMIC_CHARACTER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`qb:A ring`; `p EXP n`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[DIVIDES_ZERO; EXP_EQ_0; PRIME_IMP_NZ] THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `ga:A->A`] o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[EXP_1] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ideal_generated (l:L ring) {ring_of_num l p} SUBSET
    ring_kernel (l,k:K ring) pl`
  MP_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; SING_SUBSET] THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; RING_OF_NUM] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (l:L ring,k:K ring) pl`)] THEN
    ASM_SMT_TAC[RING_OF_NUM_CHAR];
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o MATCH_MP th))] THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                (ASSUME `ring_homomorphism (l:L ring,k:K ring) pl`);
               RING_MATRIX_DET; RING_OF_INT;
               MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
                (ASSUME `ring_homomorphism (l:L ring,k:K ring) pl`)] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
  REWRITE_TAC[RING_OF_INT] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[RING_MATRIX_DET]);;

(* ------------------------------------------------------------------------- *)
(* An adic representation is a homomorphism.                                 *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_IMP_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N).
        galois_rep_adic (k,l) h a j r
        ==> group_homomorphism (galois_group(k,l) h,general_linear_group a) r`,
  SIMP_TAC[galois_rep_adic]);;

(* ========================================================================= *)
(* The coefficient ring.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A subring s of the complex numbers inside the integer span of a finite    *)
(* set b, and z with a positive power in s: the ring generated by z and s    *)
(* lies in the integer span of the finite set of the y * z^i, y in b, i < n. *)
(* (The additive group generated by the x * z^i, x in s, i < n, is stable    *)
(* under multiplication by z and by s:                                       *)
(* SUBRING_GENERATED_SUBSET_SUBGROUP_GENERATED.)                             *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_INTEGER_SPAN_ADJOIN_ROOT = prove
 (`!(s:complex->bool) (b:complex->bool) (z:complex) n.
        s subring_of complex_ring /\ FINITE b /\
        (!x. x IN s
             ==> ?c:complex->int. x = vsum b (\y. Cx(real_of_int(c y)) * y)) /\
        ~(n = 0) /\ z pow n IN s
        ==> ?b'. FINITE b' /\
                 !x. x IN ring_carrier
                           (subring_generated complex_ring (z INSERT s))
                     ==> ?c:complex->int.
                            x = vsum b' (\y. Cx(real_of_int(c y)) * y)`,
  let smul = REWRITE_RULE[COMPLEX_RING_CLAUSES]
              (ISPEC `complex_ring` IN_SUBRING_MUL) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span")
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  EXISTS_TAC
   `IMAGE (\u:complex#num. FST u * (z:complex) pow (SND u))
          (b CROSS {i | i < n})` THEN
  ABBREV_TAC
   `bz = IMAGE (\u:complex#num. FST u * (z:complex) pow (SND u))
               (b CROSS {i | i < n})` THEN
  SUBGOAL_THEN `FINITE(bz:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "bz" THEN MATCH_MP_TAC FINITE_IMAGE THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y i. y IN b /\ i < n ==> y * (z:complex) pow i IN bz`
  (LABEL_TAC "bzin") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "bz" THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`y:complex`; `i:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `bz:complex->bool` COMPLEX_INTEGER_SPAN_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `wz = {x | ?c:complex->int.
                 x = vsum (bz:complex->bool)
                          (\y. Cx(real_of_int(c y)) * y)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier
              (subring_generated complex_ring ((z:complex) INSERT s))
        ==> x IN (wz:complex->bool)`
  MP_TAC THENL
   [ALL_TAC; EXPAND_TAC "wz" THEN REWRITE_TAC[IN_ELIM_THM]] THEN
  REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `group_carrier
     (subgroup_generated (ring_additive_group complex_ring)
       {x * (z:complex) pow i | x,i | x IN s /\ i < n})` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    MAP_EVERY X_GEN_TAC [`x:complex`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "span" (MP_TAC o SPEC `x:complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex->int` SUBST1_TAC) THEN
    EXPAND_TAC "wz" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`\y:complex. y * (z:complex) pow i`; `c:complex->int`;
      `b:complex->bool`; `bz:complex->bool`] COMPLEX_INTEGER_SPAN_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "bzin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:complex->int` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC]] THEN
  MATCH_MP_TAC SUBRING_GENERATED_SUBSET_SUBGROUP_GENERATED THEN
  ABBREV_TAC
   `gz = group_carrier
          (subgroup_generated (ring_additive_group complex_ring)
            {x * (z:complex) pow i | x,i | x IN s /\ i < n})` THEN
  SUBGOAL_THEN
   `!x i. x IN s /\ i < n ==> x * (z:complex) pow i IN gz`
  (LABEL_TAC "gzin") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "gz" THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV;
                IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`x:complex`; `i:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&1) IN (s:complex->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `s:complex->bool`] IN_SUBRING_1) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_INSERT] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `Cx(&1) = Cx(&1) * (z:complex) pow 0` SUBST1_TAC THENL
     [REWRITE_TAC[complex_pow; COMPLEX_MUL_LID]; ALL_TAC] THEN
    USE_THEN "gzin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT_NZ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x0:complex` (X_CHOOSE_THEN `i:num`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ASM_CASES_TAC `SUC i < n` THENL
     [SUBGOAL_THEN
       `(z:complex) * x0 * z pow i = x0 * z pow (SUC i)` SUBST1_TAC THENL
       [REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
      USE_THEN "gzin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(z:complex) * x0 * z pow i = (x0 * z pow n) * z pow 0`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `n = SUC i` SUBST1_TAC THENL
         [UNDISCH_TAC `~(SUC i < n)` THEN UNDISCH_TAC `(i:num) < n` THEN
          ARITH_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[complex_pow] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      USE_THEN "gzin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT_NZ] THEN
      MATCH_MP_TAC smul THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    USE_THEN "gzin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC smul THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for a finite set t of elements, each with a positive power in s: *)
(* the ring generated by s and t lies in the integer span of a finite set.   *)
(* Induction on t.                                                           *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_INTEGER_SPAN_ADJOIN_ROOTS = prove
 (`!t:complex->bool.
        FINITE t
        ==> !(s:complex->bool) (b:complex->bool).
              s subring_of complex_ring /\ FINITE b /\
              (!x. x IN s
                   ==> ?c:complex->int.
                          x = vsum b (\y. Cx(real_of_int(c y)) * y)) /\
              (!z. z IN t ==> ?n. ~(n = 0) /\ z pow n IN s)
              ==> ?b'. FINITE b' /\
                       !x. x IN ring_carrier
                                 (subring_generated complex_ring (s UNION t))
                           ==> ?c:complex->int.
                                  x = vsum b' (\y. Cx(real_of_int(c y)) * y)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `b:complex->bool` THEN
    ASM_SIMP_TAC[UNION_EMPTY; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `t:complex->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`s:complex->bool`; `b:complex->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span")
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)
       (LABEL_TAC "tpow"))))) THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`s:complex->bool`; `b:complex->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "span" ACCEPT_TAC; USE_THEN "tpow" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span1"))) THEN
  ABBREV_TAC
   `s1 = ring_carrier
          (subring_generated complex_ring ((s:complex->bool) UNION t))` THEN
  SUBGOAL_THEN `!y. y IN s \/ y IN t ==> y IN (s1:complex->bool)`
  (LABEL_TAC "s1in") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "s1" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated complex_ring
      ((s:complex->bool) UNION (z INSERT t))) SUBSET
    ring_carrier(subring_generated complex_ring (z INSERT s1))`
  (LABEL_TAC "incl") THENL
   [MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_INSERT] THEN
    X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_INSERT] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC
     (DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
     [DISJ2_TAC THEN USE_THEN "s1in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      DISJ2_TAC THEN USE_THEN "s1in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s1:complex->bool`; `b1:complex->bool`; `z:complex`; `n:num`]
   COMPLEX_INTEGER_SPAN_ADJOIN_ROOT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "s1" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED];
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "span1" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "s1in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b2:complex->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span2")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
  USE_THEN "span2" MATCH_MP_TAC THEN
  USE_THEN "incl" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coefficient ring. A normalized eigenform f0 of weight two and a       *)
(* maximal ideal mi over p of the ring of all algebraic integers: a subring  *)
(* s1 of the complex numbers that holds the coefficients of f0, a primitive  *)
(* p-th root of unity and a square root of every natural number below p, and *)
(* a monomorphism iota of s1 into a complete discrete valuation ring l of    *)
(* characteristic 0 with finite residue field such that iota x is a unit     *)
(* exactly when x is not in mi. (The ring of the coefficients lies in the    *)
(* integer span of a finite set: GAMMA1_EIGENFORM_WITH_QCOEFF_FINITELY_      *)
(* GENERATED of FLT/rds_integral.ml; the roots are adjoined by the           *)
(* lemma above; COMPLETE_DVR_OF_ALGEBRAIC_INTEGERS_MAXIMAL_IDEAL of          *)
(* FLT/ml_frame_resrep.ml completes.)                                        *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_COEFF_RING = prove
 (`!p M0 (f0:complex->complex) (mi:complex->bool).
        prime p /\ ~(M0 = 0) /\ gamma0_normalized_eigenform M0 2 f0 /\
        maximal_ideal (ring_of_integers complex_ring) mi /\ Cx(&p) IN mi
        ==> ?(s1:complex->bool) (l:(num->complex->bool)ring)
             (iota:complex->num->complex->bool).
              s1 subring_of complex_ring /\
              (!n. qcoefficient (&1) f0 n IN s1) /\
              (?z. z IN s1 /\ z pow p = Cx(&1) /\ ~(z = Cx(&1))) /\
              (!d. d < p ==> ?w. w IN s1 /\ w pow 2 = Cx(&d)) /\
              DVR l /\ ring_char l = 0 /\
              (!j. maximal_ideal l j
                   ==> adically_complete l j /\
                       FINITE(ring_carrier(quotient_ring l j))) /\
              ring_monomorphism(subring_generated complex_ring s1,l) iota /\
              (!x. x IN s1 ==> (ring_unit l (iota x) <=> ~(x IN mi)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `EVEN 2` ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  MP_TAC(ISPECL [`M0:num`; `2`; `f0:complex->complex`]
    GAMMA0_NORMALIZED_EIGENFORM_GAMMA1_EIGENFORM_WITH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`M0:num`; `2`; `chi_0 M0`; `f0:complex->complex`]
    GAMMA1_EIGENFORM_WITH_QCOEFF_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN
  ABBREV_TAC
   `af = ring_carrier(subring_generated complex_ring
          ({qcoefficient (&1) (f0:complex->complex) n | n IN (:num)} UNION
           {chi_0 M0 n | n IN (:num)}))` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span"))) THEN
  SUBGOAL_THEN `(af:complex->bool) subring_of complex_ring` ASSUME_TAC THENL
   [EXPAND_TAC "af" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. qcoefficient (&1) (f0:complex->complex) n IN af`
  (LABEL_TAC "afq") THENL
   [EXPAND_TAC "af" THEN GEN_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_UNION; IN_ELIM_THM;
                IN_UNIV] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `af:complex->bool` COMPLEX_SUBRING_NUM_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "afn" o CONJUNCT1) THEN
  ABBREV_TAC `zt = cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &p))` THEN
  ABBREV_TAC
   `ts = (zt:complex) INSERT IMAGE (\d. Cx(sqrt(&d))) {d | d < p}` THEN
  MP_TAC(ISPEC `ts:complex->bool` COMPLEX_INTEGER_SPAN_ADJOIN_ROOTS) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[FINITE_INSERT] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    DISCH_THEN(MP_TAC o SPECL [`af:complex->bool`; `b:complex->bool`])] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "span" ACCEPT_TAC;
      EXPAND_TAC "ts" THEN
      REWRITE_TAC[FORALL_IN_INSERT; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "zt" THEN
        ASM_SIMP_TAC[COMPLEX_ROOT_UNITY] THEN
        USE_THEN "afn" (fun th -> REWRITE_TAC[th]);
        X_GEN_TAC `d:num` THEN DISCH_TAC THEN EXISTS_TAC `2` THEN
        REWRITE_TAC[ARITH; GSYM CX_POW] THEN
        SIMP_TAC[SQRT_POW_2; REAL_POS] THEN
        USE_THEN "afn" (fun th -> REWRITE_TAC[th])]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "span1"))) THEN
  ABBREV_TAC
   `s1 = ring_carrier
          (subring_generated complex_ring ((af:complex->bool) UNION ts))` THEN
  SUBGOAL_THEN `(s1:complex->bool) subring_of complex_ring` ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN af \/ y IN ts ==> y IN (s1:complex->bool)`
  (LABEL_TAC "s1in") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "s1" THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. qcoefficient (&1) (f0:complex->complex) n IN s1`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "s1in" MATCH_MP_TAC THEN DISJ1_TAC THEN
    USE_THEN "afq" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN (s1:complex->bool) /\ z pow p = Cx(&1) /\ ~(z = Cx(&1))`
  ASSUME_TAC THENL
   [EXISTS_TAC `zt:complex` THEN REPEAT CONJ_TAC THENL
     [USE_THEN "s1in" MATCH_MP_TAC THEN DISJ2_TAC THEN EXPAND_TAC "ts" THEN
      REWRITE_TAC[IN_INSERT];
      EXPAND_TAC "zt" THEN ASM_SIMP_TAC[COMPLEX_ROOT_UNITY];
      EXPAND_TAC "zt" THEN
      ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ_1; DIVIDES_ONE] THEN
      ASM_SMT_TAC[PRIME_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d < p ==> ?w. w IN (s1:complex->bool) /\ w pow 2 = Cx(&d)`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN EXISTS_TAC `Cx(sqrt(&d))` THEN
    CONJ_TAC THENL
     [USE_THEN "s1in" MATCH_MP_TAC THEN DISJ2_TAC THEN EXPAND_TAC "ts" THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN DISJ2_TAC THEN
      EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM CX_POW] THEN SIMP_TAC[SQRT_POW_2; REAL_POS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s1:complex->bool`; `b1:complex->bool`; `mi:complex->bool`; `p:num`]
   COMPLETE_DVR_OF_ALGEBRAIC_INTEGERS_MAXIMAL_IDEAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "span1" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:(num->complex->bool)ring`
   (X_CHOOSE_THEN `iota:complex->num->complex->bool` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`s1:complex->bool`; `l:(num->complex->bool)ring`;
    `iota:complex->num->complex->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In a ring of odd prime characteristic p in which every natural number     *)
(* below p is a square, every monic quadratic with coefficients from the     *)
(* integers splits: there are x, y with sum a and product b. (h = (p + 1) /  *)
(* 2 is one half; the discriminant a^2 - 4 b is a natural number below p in  *)
(* the ring, t^2 say; x = h (a + t), y = h (a - t).)                         *)
(* ------------------------------------------------------------------------- *)

let RING_QUADRATIC_SPLITS_OF_SQUARE_ROOTS = prove
 (`!(k:K ring) p.
        ring_char k = p /\ prime p /\ ~(p = 2) /\
        (!d. d < p
             ==> ?t. t IN ring_carrier k /\ ring_mul k t t = ring_of_num k d)
        ==> !a b. ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                        ring_add k x y = ring_of_int k a /\
                        ring_mul k x y = ring_of_int k b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sq")))) THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `?h:K. h IN ring_carrier k /\ ring_add k h h = ring_1 k`
  (X_CHOOSE_THEN `h:K` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `?m. (p:num) + 1 = 2 * m`
    (X_CHOOSE_THEN `m:num` (LABEL_TAC "pm")) THENL
     [REWRITE_TAC[GSYM EVEN_EXISTS; EVEN_ADD; ARITH; NOT_EVEN] THEN
      ASM_MESON_TAC[PRIME_ODD];
      ALL_TAC] THEN
    EXISTS_TAC `ring_of_num (k:K ring) m` THEN
    REWRITE_TAC[RING_OF_NUM; GSYM RING_OF_NUM_ADD; GSYM MULT_2] THEN
    USE_THEN "pm" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
    MP_TAC(ISPEC `k:K ring` RING_OF_NUM_CHAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[RING_ADD_LZERO; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d. d < p /\
        ring_of_num (k:K ring) d = ring_of_int k (a * a - (b + b + b + b))`
  (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THENL
   [MP_TAC(SPECL [`a * a - (b + b + b + b):int`; `&p:int`] INT_DIVISION) THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ; PRIME_IMP_NZ; INT_ABS_NUM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` (LABEL_TAC "dd")) THEN
    EXISTS_TAC `d:num` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
      USE_THEN "dd" (SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
      USE_THEN "dd" (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k:K ring`; `a * a - (b + b + b + b):int`]
        RING_OF_INT_REM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "sq" (MP_TAC o SPEC `d:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:K` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_ADD] THEN
  ABBREV_TAC `xa = ring_of_int (k:K ring) a` THEN
  ABBREV_TAC `xb = ring_of_int (k:K ring) b` THEN
  SUBGOAL_THEN `(xa:K) IN ring_carrier k /\ (xb:K) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["xa"; "xb"] THEN REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k h (ring_add k xa t):K`;
    `ring_mul k h (ring_sub k xa t):K`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_SUB] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL(RING_RULE
     `ring_add (k:K ring) h h = ring_1 k
      ==> ring_add k (ring_mul k h (ring_add k xa t))
                     (ring_mul k h (ring_sub k xa t)) = xa`)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_mul (k:K ring) (ring_mul k h (ring_add k xa t))
                          (ring_mul k h (ring_sub k xa t)) =
      ring_mul k (ring_mul k h h)
                 (ring_sub k (ring_mul k xa xa) (ring_mul k t t))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPEC_ALL(RING_RULE
     `ring_mul (k:K ring) (ring_mul k h h)
       (ring_sub k (ring_mul k xa xa)
         (ring_sub k (ring_mul k xa xa)
           (ring_add k xb (ring_add k xb (ring_add k xb xb))))) =
      ring_mul k (ring_mul k (ring_add k h h) (ring_add k h h)) xb`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient data of the lifts: the ring l of ML_LIFT_COEFF_RING with  *)
(* its residue field kf = l / j (j the maximal ideal) and the residue map    *)
(* pl, a homomorphism fz from the p-adic integers, the embedding iota of the *)
(* ring of the coefficients, the congruence clause (x is congruent to the    *)
(* integer a modulo mi exactly when iota x reduces to a: ML_RESREP_          *)
(* CONGRUENCE_HOM), a primitive p-th root of unity in l, and the splitting   *)
(* of the quadratics over the prime field in kf.                             *)
(* ------------------------------------------------------------------------- *)

let ML_LIFT_COEFF_DATA = prove
 (`!p M0 (f0:complex->complex) (mi:complex->bool).
    prime p /\ ~(p = 2) /\ ~(M0 = 0) /\
    gamma0_normalized_eigenform M0 2 f0 /\
    maximal_ideal (ring_of_integers complex_ring) mi /\ Cx(&p) IN mi
    ==> ?(l:(num->complex->bool)ring) (kf:((num->complex->bool)->bool)ring)
         (pl:(num->complex->bool)->(num->complex->bool)->bool)
         (fz:(num->int->bool)->num->complex->bool)
         (iota:complex->num->complex->bool).
          field kf /\ FINITE(ring_carrier kf) /\ ring_char kf = p /\
          (!a b. a IN ring_carrier(integer_mod_ring p) /\
                 b IN ring_carrier(integer_mod_ring p)
                 ==> ?x y. x IN ring_carrier kf /\ y IN ring_carrier kf /\
                           ring_add kf x y = ring_of_int kf a /\
                           ring_mul kf x y = ring_of_int kf b) /\
          residue_map (l,kf) pl /\ noetherian_ring l /\
          adically_complete l (ring_kernel (l,kf) pl) /\ PID l /\
          ~field l /\ DVR l /\ ring_char l = 0 /\
          ring_homomorphism (padic_integer_ring p,l) fz /\
          ring_monomorphism
           (subring_generated complex_ring
             {qcoefficient (&1) f0 n | n IN (:num)},l) iota /\
          (!x a. x IN ring_carrier
                       (subring_generated complex_ring
                         {qcoefficient (&1) f0 n | n IN (:num)})
                 ==> (ring_sub (ring_of_integers complex_ring) x
                        (Cx(real_of_int a)) IN mi <=>
                      pl (iota x) = ring_of_int kf a)) /\
          (?z. z IN ring_carrier l /\ ring_pow l z p = ring_1 l /\
               ~(z = ring_1 l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `M0:num`; `f0:complex->complex`; `mi:complex->bool`]
    ML_LIFT_COEFF_RING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:complex->bool`
   (X_CHOOSE_THEN `l:(num->complex->bool)ring`
    (X_CHOOSE_THEN `iota:complex->num->complex->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s1q")
      (CONJUNCTS_THEN2 (LABEL_TAC "s1z") (CONJUNCTS_THEN2 (LABEL_TAC "s1w")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "cmp") (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "unit")))))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  SUBGOAL_THEN `?j. maximal_ideal (l:(num->complex->bool)ring) j`
  (X_CHOOSE_TAC `j:(num->complex->bool)->bool`) THENL
   [UNDISCH_TAC `local_ring (l:(num->complex->bool)ring)` THEN
    SIMP_TAC[local_ring; EXISTS_UNIQUE_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  USE_THEN "cmp" (MP_TAC o SPEC `j:(num->complex->bool)->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `s1:complex->bool` COMPLEX_SUBRING_NUM_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "s1n" o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x. x IN s1
        ==> (iota:complex->num->complex->bool) x IN ring_carrier l`
  (LABEL_TAC "iin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated complex_ring (s1:complex->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s1
        ==> ((iota:complex->num->complex->bool) x IN j <=> x IN mi)`
  (LABEL_TAC "ij") THENL
   [X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:(num->complex->bool)ring`; `j:(num->complex->bool)->bool`]
     LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (iota:complex->num->complex->bool) (Cx(&n)) = ring_of_num l n`
  (LABEL_TAC "inum") THENL
   [MP_TAC(ISPECL
     [`subring_generated complex_ring (s1:complex->bool)`;
      `l:(num->complex->bool)ring`; `iota:complex->num->complex->bool`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED; COMPLEX_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (l:(num->complex->bool)ring) p IN j`
  ASSUME_TAC THENL
   [USE_THEN "inum" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "ij" (MP_TAC o SPEC `Cx(&p)`) THEN
    ANTS_TAC THENL
     [USE_THEN "s1n" MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (quotient_ring (l:(num->complex->bool)ring) j)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_char (quotient_ring (l:(num->complex->bool)ring) j) = p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QUOTIENT_RING_CHAR_PRIME THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l:(num->complex->bool)ring,quotient_ring l j)
      (ring_coset l j)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated complex_ring s1,
      quotient_ring (l:(num->complex->bool)ring) j)
     (\x. ring_coset l j ((iota:complex->num->complex->bool) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subring_generated complex_ring (s1:complex->bool)`;
      `l:(num->complex->bool)ring`;
      `quotient_ring (l:(num->complex->bool)ring) j`;
      `iota:complex->num->complex->bool`;
      `ring_coset (l:(num->complex->bool)ring) j`]
     RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_coset l j ((iota:complex->num->complex->bool) (Cx(&n))) =
        ring_of_num (quotient_ring (l:(num->complex->bool)ring) j) n`
  (LABEL_TAC "cnum") THENL
   [USE_THEN "inum" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_NUM THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN s1
          ==> (iota:complex->num->complex->bool) (x pow n) =
              ring_pow l (iota x) n`
  (LABEL_TAC "ipow") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated complex_ring (s1:complex->bool)`;
      `l:(num->complex->bool)ring`; `iota:complex->num->complex->bool`]
     RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED; COMPLEX_RING_POW] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN s1 /\ y IN s1 /\
          (iota:complex->num->complex->bool) x = iota y
          ==> x = y`
  (LABEL_TAC "iinj") THENL
   [UNDISCH_TAC
     `ring_monomorphism
       (subring_generated complex_ring s1,l:(num->complex->bool)ring)
       (iota:complex->num->complex->bool)` THEN
    ASM_SIMP_TAC[ring_monomorphism; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier
              (subring_generated complex_ring
                {qcoefficient (&1) (f0:complex->complex) n | n IN (:num)})
        ==> x IN s1`
  (LABEL_TAC "qsub") THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `l:(num->complex->bool)ring`; `j:(num->complex->bool)->bool`]
   PADIC_INTEGER_RING_HOMOMORPHISM_EXISTS_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `fz:(num->int->bool)->num->complex->bool`) THEN
  SUBGOAL_THEN
   `!x n. x IN s1
          ==> ring_coset l j ((iota:complex->num->complex->bool) (x pow n)) =
              ring_pow (quotient_ring (l:(num->complex->bool)ring) j)
                       (ring_coset l j (iota x)) n`
  (LABEL_TAC "cpow") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated complex_ring (s1:complex->bool)`;
      `quotient_ring (l:(num->complex->bool)ring) j`;
      `\x. ring_coset l j ((iota:complex->num->complex->bool) x)`]
     RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED; COMPLEX_RING_POW] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`l:(num->complex->bool)ring`;
    `quotient_ring (l:(num->complex->bool)ring) j`;
    `ring_coset (l:(num->complex->bool)ring) j`;
    `fz:(num->int->bool)->num->complex->bool`;
    `iota:complex->num->complex->bool`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`quotient_ring (l:(num->complex->bool)ring) j`; `p:num`]
     RING_QUADRATIC_SPLITS_OF_SQUARE_ROOTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      USE_THEN "s1w" (MP_TAC o SPEC `d:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w2"))) THEN
      EXISTS_TAC
       `ring_coset l j ((iota:complex->num->complex->bool) w)` THEN
      SUBGOAL_THEN
       `ring_coset l j ((iota:complex->num->complex->bool) w) IN
        ring_carrier(quotient_ring l j)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `l:(num->complex->bool)ring` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`quotient_ring (l:(num->complex->bool)ring) j`;
        `ring_coset l j ((iota:complex->num->complex->bool) w)`]
       RING_POW_2) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "cpow" (MP_TAC o SPECL [`w:complex`; `2`]) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "w2" SUBST1_TAC THEN USE_THEN "cnum" MATCH_ACCEPT_TAC;
      DISCH_THEN MATCH_ACCEPT_TAC];
    REWRITE_TAC[residue_map] THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET; RING_KERNEL_RING_COSET] THEN
    MP_TAC(ISPECL
     [`l:(num->complex->bool)ring`; `j:(num->complex->bool)->bool`]
     LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PID_IMP_NOETHERIAN_RING THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_SIMP_TAC[RING_KERNEL_RING_COSET];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
      EXISTS_TAC `s1:complex->bool` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIV];
      MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN STRIP_TAC THEN
      USE_THEN "iinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN USE_THEN "qsub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`x:complex`; `a:int`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (l:(num->complex->bool)ring) j`; `s1:complex->bool`;
      `\y. ring_coset l j ((iota:complex->num->complex->bool) y)`;
      `mi:complex->bool`; `x:complex`; `a:int`]
     ML_RESREP_CONGRUENCE_HOM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `y:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL];
      USE_THEN "qsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "s1z" (X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(iota:complex->num->complex->bool) z0` THEN
    SUBGOAL_THEN
     `(iota:complex->num->complex->bool) (Cx(&1)) = ring_1 l`
    ASSUME_TAC THENL
     [USE_THEN "inum" (fun th -> REWRITE_TAC[th; RING_OF_NUM_1]);
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "iin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ipow" (MP_TAC o SPECL [`z0:complex`; `p:num`]) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_REWRITE_TAC[RING_OF_NUM_1];
      DISCH_TAC THEN UNDISCH_TAC `~(z0 = Cx(&1))` THEN REWRITE_TAC[] THEN
      USE_THEN "iinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_OF_NUM_1] THEN
      USE_THEN "s1n" MATCH_ACCEPT_TAC]]);;

the_interface := ml_frame_lift_old_saved_interface;;
type_invention_error := ml_frame_lift_old_saved_tie;;
