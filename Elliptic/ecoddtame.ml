(* ========================================================================= *)
(* Complex conjugation and the mod-p representation, two consequences of     *)
(* Frobenius density, and the tame eigenvector at a supersingular prime.     *)
(*                                                                           *)
(*   a nontrivial involution c of the Galois group of an algebraically       *)
(*   closed field of characteristic 0 has det rho_{E,n}(c) = -1 and          *)
(*   trace rho_{E,p}(c) = 0, so rho_{E,p} is odd                             *)
(*   (EC_GALOIS_REP_DET_INVOLUTION, EC_GALOIS_REP_ODD,                       *)
(*   EC_GALOIS_REP_INVOLUTION_TRACE)                                         *)
(*   under Frobenius density (an explicit hypothesis): for E over Q, a       *)
(*   prime p and a finite set S, some good prime q outside S has p | a_q     *)
(*   and p | q + 1 (EC_EXISTS_PRIME_TRACE_DVD_ADD_ONE); for p odd and        *)
(*   rho_{E,p} irreducible, not all good primes l = 1 mod pN outside a       *)
(*   finite set have a_l = 2 mod p (EC_NOT_FORALL_TRACE_TWO)                 *)
(*   an irreducible 2-dimensional representation over a field of             *)
(*   characteristic <> 2 with an element of trace 0 and det -1 is            *)
(*   absolutely irreducible (FRD_ABSOLUTELY_IRREDUCIBLE)                     *)
(*   at a supersingular prime p and for z with z^(p^2 - 1) = p, rho_{E,p}    *)
(*   has a nonzero eigenvector over the residue field on which inertia       *)
(*   acts by the p-th power of the tame character of z                       *)
(*   (EC_SUPERSINGULAR_TAME_EIGENVECTOR)                                     *)
(*                                                                           *)
(* FLT/complexconj.ml is loaded with type_invention_error off; the flag      *)
(* is restored afterwards.                                                   *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecfrobdens.ml";;
needs "Elliptic/ecgalq3.ml";;
needs "Elliptic/ecformalw.ml";;
needs "Elliptic/ectorsval.ml";;
let ecoddtame_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/complexconj.ml";;
type_invention_error := ecoddtame_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecoddtame_iface = !the_interface;;
let ellport_ecoddtame_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation: det -1, oddness and trace 0; good primes q           *)
(* with p | a_q and q = -1 mod p under Frobenius density.                    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Involutions in the Galois group: det -1, oddness and trace 0.             *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_REP_DET_INVOLUTION = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 n P Q c.
        field k /\ algebraically_closed_field l /\ ring_char l = 0 /\
        ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        c IN group_carrier(galois_group(k,l) h) /\
        group_mul (galois_group(k,l) h) c c = group_id (galois_group(k,l) h) /\
        ~(c = group_id (galois_group(k,l) h))
        ==> ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) c) =
            ring_neg (integer_mod_ring n) (ring_1(integer_mod_ring n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `n:num`; `P:(B#B)option`; `Q:(B#B)option`;
                 `c:B->B`] EC_GALOIS_REP_INVOLUTION) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:B->B`;
                         `z:B`; `n:num`]
      GALOIS_GROUP_INVOLUTION_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

let EC_GALOIS_REP_ODD = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ algebraically_closed_field l /\ ring_char l = 0 /\
        ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> galois_rep_odd (k,l) h (integer_mod_ring p)
              (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[galois_rep_odd] THEN
  X_GEN_TAC `c:B->B` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                       `a3:A`; `a4:A`; `a6:A`; `p:num`; `P:(B#B)option`;
                       `Q:(B#B)option`; `c:B->B`]
    EC_GALOIS_REP_DET_INVOLUTION) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ]);;

let EC_GALOIS_REP_INVOLUTION_TRACE = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q c.
        field k /\ algebraically_closed_field l /\ ring_char l = 0 /\
        ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        c IN group_carrier(galois_group(k,l) h) /\
        group_mul (galois_group(k,l) h) c c = group_id (galois_group(k,l) h) /\
        ~(c = group_id (galois_group(k,l) h))
        ==> ring_matrix_trace (integer_mod_ring p)
              (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) c) =
            ring_0(integer_mod_ring p) /\
            ring_matrix_det (integer_mod_ring p)
              (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) c) =
            ring_neg (integer_mod_ring p) (ring_1(integer_mod_ring p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:B->B) o c = I` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_mul (galois_group(k,l) (h:A->B)) c c =
      group_id (galois_group(k,l) h)` THEN
    REWRITE_TAC[CONJUNCT2 GALOIS_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:(B#B)option`; `Q:(B#B)option`;
                 `c:B->B`] EC_GALOIS_REP_INVOLUTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:B->B`;
                         `z:B`; `p:num`]
      GALOIS_GROUP_INVOLUTION_ROOT_OF_UNITY) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Group and matrix lemmas: the powers of an involution, trace and det of    *)
(* conjugates in GL_N, and trace 0 and det -1 of r(f) for r into GL_2 with   *)
(* r(c) = r(d f^j d^-1) and r(c^i) = r(d f d^-1), c an involution.           *)
(* ------------------------------------------------------------------------- *)

let INV_GROUP_POW_INVOLUTION = prove
 (`!G (x:A) n.
        x IN group_carrier G /\ group_mul G x x = group_id G
        ==> group_pow G x n = x \/ group_pow G x n = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN REWRITE_TAC[group_pow] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

let INV_GL_CONJUGATION_TRACE_DET = prove
 (`!(a:R ring) (x:R^N^N) y.
        x IN group_carrier(general_linear_group a) /\
        y IN group_carrier(general_linear_group a)
        ==> ring_matrix_trace a
              (group_conjugation (general_linear_group a) x y) =
            ring_matrix_trace a y /\
            ring_matrix_det a
              (group_conjugation (general_linear_group a) x y) =
            ring_matrix_det a y`,
  REWRITE_TAC[group_conjugation; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE; RING_MATRIX_DET_CONJUGATE]);;

let INV_MAT2_ID_INVOLUTION = prove
 (`!a:R ring.
        ring_1 a = ring_neg a (ring_1 a)
        ==> ring_matrix_trace a (ring_matrix_1 a:R^2^2) = ring_0 a /\
            ring_matrix_det a (ring_matrix_1 a:R^2^2) =
            ring_neg a (ring_1 a)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[RING_MATRIX_DET_1; RING_MATRIX_1_MAT2] THEN
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_1] THEN
  CONJ_TAC THENL [POP_ASSUM MP_TAC THEN RING_TAC; FIRST_ASSUM ACCEPT_TAC]);;

let INV_INVOLUTION_CONJ_TRACE_DET = prove
 (`!(G:C group) (a:R ring) (r:C->R^2^2) c d f j i.
        group_homomorphism(G,general_linear_group a) r /\
        c IN group_carrier G /\ d IN group_carrier G /\
        f IN group_carrier G /\ group_mul G c c = group_id G /\
        ring_matrix_trace a (r c) = ring_0 a /\
        ring_matrix_det a (r c) = ring_neg a (ring_1 a) /\
        r c = r (group_conjugation G d (group_pow G f j)) /\
        r (group_pow G c i) = r (group_conjugation G d f)
        ==> ring_matrix_trace a (r f) = ring_0 a /\
            ring_matrix_det a (r f) = ring_neg a (ring_1 a)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "hom cG dG fG cc tr det agj agi" THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (r:C->R^2^2) x IN group_carrier(general_linear_group a)`
  (LABEL_TAC "car") THENL
   [UNDISCH_TAC
     `group_homomorphism(G,general_linear_group a) (r:C->R^2^2)` THEN
    REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> (r:C->R^2^2)(group_conjugation G x y) =
              group_conjugation (general_linear_group a) (r x) (r y)`
  (LABEL_TAC "conj") THENL
   [REWRITE_TAC[group_conjugation] THEN REPEAT STRIP_TAC THEN
    USE_THEN "hom" (fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                   MATCH_MP GROUP_HOMOMORPHISM_INV th; GROUP_MUL; GROUP_INV]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `(r:C->R^2^2) d`; `(r:C->R^2^2) f`]
    INV_GL_CONJUGATION_TRACE_DET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
  USE_THEN "conj" (fun th ->
    REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `(d:C) IN group_carrier G`)
            (ASSUME `(f:C) IN group_carrier G`)))]) THEN
  MP_TAC(ISPECL [`G:C group`; `c:C`; `i:num`] INV_GROUP_POW_INVOLUTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (fun th ->
    REMOVE_THEN "agi" (MP_TAC o REWRITE_RULE[th]))) THEN
  DISCH_THEN(fun th -> LABEL_TAC "agi" th THEN SUBST1_TAC(SYM th)) THENL
   [CONJ_TAC THENL [USE_THEN "tr" ACCEPT_TAC; USE_THEN "det" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:C->R^2^2) (group_id G) = ring_matrix_1 a`
  (LABEL_TAC "rid") THENL
   [USE_THEN "hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:C->R^2^2) f = group_id(general_linear_group a)`
  (LABEL_TAC "rf") THENL
   [MP_TAC(ISPECL [`general_linear_group(a:R ring):(R^2^2)group`;
                   `(r:C->R^2^2) d`; `(r:C->R^2^2) f`]
      GROUP_CONJUGATION_EQ_ID) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "conj" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `(d:C) IN group_carrier G`)
            (ASSUME `(f:C) IN group_carrier G`)))]) THEN
    REMOVE_THEN "agi" (SUBST1_TAC o SYM) THEN
    USE_THEN "rid" SUBST1_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  USE_THEN "rid" SUBST1_TAC THEN MATCH_MP_TAC INV_MAT2_ID_INVOLUTION THEN
  USE_THEN "det" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(r:C->R^2^2) c = ring_matrix_1 a` SUBST1_TAC THENL
   [ALL_TAC; REWRITE_TAC[RING_MATRIX_DET_1]] THEN
  REMOVE_THEN "agj" SUBST1_TAC THEN
  SUBGOAL_THEN `group_pow G (f:C) j IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  USE_THEN "conj" (fun th -> REWRITE_TAC[MATCH_MP th
    (CONJ (ASSUME `(d:C) IN group_carrier G`)
          (ASSUME `group_pow G (f:C) j IN group_carrier G`))]) THEN
  USE_THEN "hom" (fun th -> REWRITE_TAC[MATCH_MP
    (MATCH_MP GROUP_HOMOMORPHISM_POW th)
    (ASSUME `(f:C) IN group_carrier G`)]) THEN
  USE_THEN "rf" SUBST1_TAC THEN REWRITE_TAC[GROUP_POW_ID] THEN
  MP_TAC(ISPECL [`general_linear_group(a:R ring):(R^2^2)group`;
                 `(r:C->R^2^2) d`;
                 `group_id(general_linear_group(a:R ring)):R^2^2`]
    GROUP_CONJUGATION_EQ_ID) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN USE_THEN "car" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GENERAL_LINEAR_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Trace 0 and det -1 in Z/p as divisibilities.                              *)
(* ------------------------------------------------------------------------- *)

let INV_INT_MOD_TRACE_DET = prove
 (`!p q (t:int).
        t rem &p = ring_0(integer_mod_ring p) /\
        &q rem &p = ring_neg (integer_mod_ring p) (ring_1(integer_mod_ring p))
        ==> (&p:int) divides t /\ (&p:int) divides &q + &1`,
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_REM_EQ_0; INT_REM_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&1:int`; `&1:int`; `&p:int`] INT_CONG_LREM) THEN
  REWRITE_TAC[INT_CONG_REFL] THEN
  UNDISCH_TAC `(&q == --(&1 rem &p)) (mod &p)` THEN
  SPEC_TAC(`&1 rem &p:int`,`u:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* A good prime q outside S with p | a_q and p | q + 1, under H3.            *)
(* ------------------------------------------------------------------------- *)

let EC_EXISTS_PRIME_TRACE_DVD_ADD_ONE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p S.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\ prime p /\ FINITE S
        ==> ?q. prime q /\ ~(q IN S) /\
                ~((&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
                (&p:int) divides
                  ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                           A4 rem &q,A6 rem &q) /\
                (&p:int) divides &q + &1`,
  REPEAT GEN_TAC THEN INTRO_TAC "kc kz gal fd disc pp fin" THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  (* A complex conjugation c and a basis (P,Q) of E[p] *)
  MP_TAC(ISPEC `k:A ring` QBAR_COMPLEX_CONJUGATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NORMAL_IMP_ALGEBRAIC_EXTENSION THEN
    MATCH_MP_TAC GALOIS_IMP_NORMAL_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `emb:A->complex`
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[RING_OF_INT; GXA_EC_DISC_INT; DIVIDES_ZERO] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`P:(A#A)option`; `Q:(A#A)option`] THEN
  DISCH_TAC THEN
  (* rho(c) has trace 0 and det -1; rho is at finite level *)
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`; `c:A->A`]
   EC_GALOIS_REP_INVOLUTION_TRACE)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_FINITE_LEVEL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker")))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I) /\
        (!x. x IN e ==> g x = x)
        ==> ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) p (P,Q) g =
            group_id(general_linear_group(integer_mod_ring p))`
  (LABEL_TAC "kere") THENL
   [X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN USE_THEN "ker" MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    REMOVE_THEN "ker" (K ALL_TAC)] THEN
  (* Frobenius density: f at a good q outside S and p, and the cases *)
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `c:A->A`;
     `S UNION {q | q = p \/
                   (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)}`]
    FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; CPF_FINITE_BAD]; ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `d:A->A` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) q
                      (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated k {},k) (I:A->A)`;
    `integer_mod_ring p`;
    `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                    ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                   p (P,Q)`;
    `c:A->A`; `d:A->A`; `f:A->A`; `j:num`; `i:num`]
   INV_INVOLUTION_CONJ_TRACE_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
      `general_linear_group(integer_mod_ring p):(int^2^2)group`;
      `ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                     p (P,Q)`;
      `e:A->bool`] GALOIS_REP_FIXED_SET_AGREE) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "trf") (LABEL_TAC "detf"))] THEN
  (* rho(f) has trace a_q and det q mod p *)
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    EC_GALOIS_REP_FROBENIUS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC)] THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[ec_trace] THEN
  ASM_SIMP_TAC[CARD_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN
  MATCH_MP_TAC INV_INT_MOD_TRACE_DET THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Odd irreducible 2-dimensional representations are absolutely              *)
(* irreducible; not all a_l = 2 mod p at l = 1 mod pN under                  *)
(* Frobenius density.                                                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A 2x2 matrix [p q; s t] over a field with p + t = 0 and determinant -1    *)
(* has a nonzero fixed vector, and outside characteristic 2 its fixed        *)
(* vectors form a line.                                                      *)
(* ------------------------------------------------------------------------- *)

let FRD_EIGEN_EXISTS = prove
 (`!f p q s t:A.
        field f /\ ~(ring_char f divides 2) /\
        p IN ring_carrier f /\ q IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ring_add f p t = ring_0 f /\
        ring_sub f (ring_mul f p t) (ring_mul f q s) = ring_neg f (ring_1 f)
        ==> ?x y. x IN ring_carrier f /\ y IN ring_carrier f /\
                  ~(x = ring_0 f /\ y = ring_0 f) /\
                  ring_add f (ring_mul f p x) (ring_mul f q y) = x /\
                  ring_add f (ring_mul f s x) (ring_mul f t y) = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `q:A = ring_0 f /\ p = ring_1 f` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    MAP_EVERY EXISTS_TAC [`ring_of_num f 2:A`; `s:A`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
    CONJ_TAC THEN RING_TAC;
    MAP_EVERY EXISTS_TAC [`q:A`; `ring_sub f (ring_1 f) p:A`] THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN RING_TAC]);;

let FRD_EIGEN_LINE = prove
 (`!f p q s t x y x' y':A.
        field f /\ ~(ring_char f divides 2) /\
        p IN ring_carrier f /\ q IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        x' IN ring_carrier f /\ y' IN ring_carrier f /\
        ring_add f p t = ring_0 f /\
        ~(x = ring_0 f /\ y = ring_0 f) /\
        ring_add f (ring_mul f p x) (ring_mul f q y) = x /\
        ring_add f (ring_mul f s x) (ring_mul f t y) = y /\
        ring_add f (ring_mul f p x') (ring_mul f q y') = x' /\
        ring_add f (ring_mul f s x') (ring_mul f t y') = y'
        ==> ?c. c IN ring_carrier f /\
                x' = ring_mul f c x /\ y' = ring_mul f c y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul f (ring_of_num f 2)
     (ring_sub f (ring_mul f x y') (ring_mul f y x')):A = ring_0 f`
  MP_TAC THENL [RING_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM; RING_SUB; RING_MUL;
               RING_OF_NUM_EQ_0; RING_SUB_EQ_0] THEN
  DISCH_TAC THEN ASM_CASES_TAC `x:A = ring_0 f` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `~(y:A = ring_0 f)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x':A = ring_0 f` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`f:A ring`; `y:A`; `x':A`] FIELD_MUL_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `ring_mul f (ring_0 f) y':A = ring_mul f y x'` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul f y' (ring_inv f y):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_RZERO] THEN
    MP_TAC(ISPECL [`f:A ring`; `y:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv f y IN ring_carrier f:A->bool` MP_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv f y:A`,`w:A`) THEN GEN_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN RING_TAC;
    EXISTS_TAC `ring_mul f x' (ring_inv f x):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`f:A ring`; `x:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv f x IN ring_carrier f:A->bool` MP_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    UNDISCH_TAC `ring_mul f x y':A = ring_mul f y x'` THEN
    SPEC_TAC(`ring_inv f x:A`,`w:A`) THEN GEN_TAC THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
    REPEAT DISCH_TAC THEN CONJ_TAC THEN RING_TAC]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism of an irreducible G-module with an eigenvector is the     *)
(* scalar (the second half of the Library's SCHUR_LEMMA_ALGEBRAICALLY_       *)
(* CLOSED, with the eigenvector given).                                      *)
(* ------------------------------------------------------------------------- *)

let FRD_SCHUR_EIGENVECTOR = prove
 (`!k G (M:B group#(A->B->B)) (act:K->B->B) h c v.
        irreducible_group_module k G M act /\
        group_module_homomorphism k G (M,M) (act,act) h /\
        c IN ring_carrier k /\ v IN group_carrier(FST M) /\
        ~(v = group_id(FST M)) /\ h v = SND M c v
        ==> !x. x IN group_carrier(FST M) ==> h x = SND M c x`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `G:K group`; `W:B group`; `e:A->B->B`; `act:K->B->B`;
    `h:B->B`; `c:A`; `v:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[irreducible_group_module; FST] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "irreducible_group_module")) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND] o
    MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[group_module_homomorphism; FST] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "group_module_homomorphism")) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE] o
    check (fun th -> concl th =
      `module_homomorphism k ((W,e),(W,e:A->B->B)) (h:B->B)`)) THEN
  ABBREV_TAC
   `f = \x:B. group_mul W ((h:B->B) x) ((e:A->B->B) (ring_neg k c) x)` THEN
  SUBGOAL_THEN
   `group_module_homomorphism (k:A ring) (G:K group) ((W,e:A->B->B),(W,e))
                              (act:K->B->B,act) (f:B->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    REWRITE_TAC[group_module_homomorphism; FST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; RING_NEG; ETA_AX];
      ASM_SIMP_TAC[RING_NEG] THEN REPEAT STRIP_TAC THEN
      MODULE_ASM_SIMP_TAC[RING_NEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `(W:B group,e:A->B->B)`;
                 `(W:B group,e:A->B->B)`; `act:K->B->B`; `act:K->B->B`;
                 `f:B->B`] SCHUR_LEMMA) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
      can (find_term ((=) `f:B->B`)) (concl th) && is_forall(concl th))) THEN
    EXPAND_TAC "f" THEN ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`W:B group`; `(h:B->B) x`;
                   `group_inv W ((e:A->B->B) c x)`] GROUP_RINV_UNIQUE) THEN
    ASM_SIMP_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
    MESON_TAC[];
    UNDISCH_TAC
     `module_isomorphism (k:A ring) ((W,e:A->B->B),(W,e)) (f:B->B)` THEN
    REWRITE_TAC[module_isomorphism; GSYM GROUP_MONOMORPHISM_EPIMORPHISM;
                group_monomorphism] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:B`; `group_id W:B`] o
      CONJUNCT2 o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    EXPAND_TAC "f" THEN ASM_REWRITE_TAC[] THEN
    MODULE_ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_ID; RING_NEG;
                        GROUP_INV_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The free module of rank 2 over any ring, by coordinates.                  *)
(* ------------------------------------------------------------------------- *)

let FRD_FREE2_COMPONENTS = prove
 (`!(a:A ring) v.
        v IN group_carrier(FST(free_module a {i | i < 2}))
        ==> v 0 IN ring_carrier a /\ v 1 IN ring_carrier a`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let FRD_FREE2_VECTOR = prove
 (`!(a:A ring) x y.
        x IN ring_carrier a /\ y IN ring_carrier a
        ==> RESTRICTION {i | i < 2} (\i. if i = 0 then x else y) IN
              group_carrier(FST(free_module a {i | i < 2})) /\
            RESTRICTION {i | i < 2} (\i. if i = 0 then x else y) 0 = x /\
            RESTRICTION {i | i < 2} (\i. if i = 0 then x else y) 1 = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH];
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH]]);;

let FRD_FREE2_OPS = prove
 (`!(a:A ring) c v.
        c IN ring_carrier a /\
        v IN group_carrier(FST(free_module a {i | i < 2}))
        ==> SND(free_module a {i | i < 2}) c v IN
              group_carrier(FST(free_module a {i | i < 2})) /\
            SND(free_module a {i | i < 2}) c v 0 = ring_mul a c (v 0) /\
            SND(free_module a {i | i < 2}) c v 1 = ring_mul a c (v 1) /\
            group_id(FST(free_module a {i | i < 2})) 0 = ring_0 a /\
            group_id(FST(free_module a {i | i < 2})) 1 = ring_0 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `FST(free_module (a:A ring) {i:num | i < 2})`;
                   `SND(free_module (a:A ring) {i:num | i < 2})`]
      MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH];
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH];
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH];
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH]]);;

let FRD_MATRIX_ACTION_2 = prove
 (`!(a:A ring) (r:K->A^2^2) g v.
        ring_matrix a (r g) /\
        v IN group_carrier(FST(free_module a {i | i < 2}))
        ==> matrix_action a r g v 0 =
            ring_add a (ring_mul a ((r g)$1$1) (v 0))
                       (ring_mul a ((r g)$1$2) (v 1)) /\
            matrix_action a r g v 1 =
            ring_add a (ring_mul a ((r g)$2$1) (v 0))
                       (ring_mul a ((r g)$2$2) (v 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FRD_FREE2_COMPONENTS) THEN
  SIMP_TAC[MATRIX_ACTION_COMPONENT; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_1_2 o lhand o snd) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Outside characteristic 2, an irreducible 2-dimensional representation    *)
(* over a field with an element of trace 0 and determinant -1 is absolutely  *)
(* irreducible: an intertwiner commutes with that element, so it maps its    *)
(* fixed line to itself, and the eigenvalue there is the scalar.             *)
(* ------------------------------------------------------------------------- *)

let FRD_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(a:A ring) (G:K group) (r:K->A^2^2) c.
        field a /\ ~(ring_char a = 2) /\
        group_homomorphism (G,general_linear_group a) r /\
        irreducible_group_module a G (free_module a {i | i < dimindex(:2)})
          (matrix_action a r) /\
        c IN group_carrier G /\
        ring_matrix_trace a (r c) = ring_0 a /\
        ring_matrix_det a (r c) = ring_neg a (ring_1 a)
        ==> absolutely_irreducible_group_module a G
              (free_module a {i | i < dimindex(:2)}) (matrix_action a r)`,
  REWRITE_TAC[DIMINDEX_2; FIELD_CHAR_NOT2] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `G:K group`;
                 `FST(free_module (a:A ring) {i:num | i < 2})`;
                 `SND(free_module (a:A ring) {i:num | i < 2})`;
                 `matrix_action (a:A ring) (r:K->A^2^2)`]
    ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `h:(num->A)->num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:K->A^2^2) c)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(CONJ (MATCH_MP TRA_RING_MATRIX_TRACE_2 th)
                (MATCH_MP TRA_RING_MATRIX_DET_2 th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] o
    check (fun th -> concl th = `ring_matrix a ((r:K->A^2^2) c)`)) THEN
  MP_TAC(ISPECL [`a:A ring`; `((r:K->A^2^2) c)$1$1`; `((r:K->A^2^2) c)$1$2`;
                 `((r:K->A^2^2) c)$2$1`; `((r:K->A^2^2) c)$2$2`]
    FRD_EIGEN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`a:A ring`; `x:A`; `y:A`] FRD_FREE2_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u = RESTRICTION {i | i < 2} (\i. if i = 0 then x else (y:A))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g w. g IN group_carrier G /\
          w IN group_carrier(FST(free_module (a:A ring) {i | i < 2}))
          ==> matrix_action a (r:K->A^2^2) g w IN
              group_carrier(FST(free_module a {i | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [irreducible_group_module]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      MATCH_MP GROUP_MODULE_ACTION) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:(num->A)->num->A) u IN
    group_carrier(FST(free_module (a:A ring) {i | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `matrix_action a (r:K->A^2^2) c u = u` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `matrix_action a (r:K->A^2^2) c u`;
                   `u:num->A`] FREE_MODULE_2_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`a:A ring`; `r:K->A^2^2`; `c:K`; `u:num->A`]
      FRD_MATRIX_ACTION_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `matrix_action a (r:K->A^2^2) c (h u) = (h:(num->A)->num->A) u`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(h:(num->A)->num->A) (matrix_action a (r:K->A^2^2) c u)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `(h:(num->A)->num->A) u`]
    FRD_FREE2_COMPONENTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `r:K->A^2^2`; `c:K`;
                 `(h:(num->A)->num->A) u`] FRD_MATRIX_ACTION_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN (ASSUME_TAC o SYM)) THEN
  MP_TAC(ISPECL [`a:A ring`; `((r:K->A^2^2) c)$1$1`; `((r:K->A^2^2) c)$1$2`;
                 `((r:K->A^2^2) c)$2$1`; `((r:K->A^2^2) c)$2$2`;
                 `x:A`; `y:A`; `(h:(num->A)->num->A) u 0`;
                 `(h:(num->A)->num->A) u 1`] FRD_EIGEN_LINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`a:A ring`; `d:A`; `u:num->A`] FRD_FREE2_OPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = group_id(FST(free_module (a:A ring) {i | i < 2})))`
  ASSUME_TAC THENL
   [DISCH_THEN(fun th ->
      MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:(num->A)->num->A) u = SND(free_module (a:A ring) {i | i < 2}) d u`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `(h:(num->A)->num->A) u`;
                   `SND(free_module (a:A ring) {i | i < 2}) d u`]
      FREE_MODULE_2_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `d:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`a:A ring`; `G:K group`; `free_module (a:A ring) {i:num | i < 2}`;
    `matrix_action (a:A ring) (r:K->A^2^2)`; `h:(num->A)->num->A`; `d:A`;
    `u:num->A`] FRD_SCHUR_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[]);;

let FRD_GALOIS_REP_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (l:B ring) h (a:R ring) (r:(B->B)->R^2^2) c.
        field a /\ ~(ring_char a = 2) /\
        group_homomorphism (galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_irreducible (k,l) h a r /\
        c IN group_carrier(galois_group(k,l) h) /\
        ring_matrix_trace a (r c) = ring_0 a /\
        ring_matrix_det a (r c) = ring_neg a (ring_1 a)
        ==> galois_rep_absolutely_irreducible (k,l) h a r`,
  REWRITE_TAC[galois_rep_irreducible; galois_rep_absolutely_irreducible] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FRD_ABSOLUTELY_IRREDUCIBLE THEN
  EXISTS_TAC `c:B->B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of a homomorphism into an abelian group contains the           *)
(* commutators, in the form of the unipotent Frobenius theorem.              *)
(* ------------------------------------------------------------------------- *)

let FRD_COMMUTATOR_KERNEL = prove
 (`!(G:A group) (U:B group) f x y.
        group_homomorphism(G,U) f /\ abelian_group U /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G x y) (group_inv G (group_mul G y x)) IN
            group_kernel(G,U) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GROUP_MUL; GROUP_INV;
    MATCH_MP GROUP_HOMOMORPHISM_MUL th;
    MATCH_MP GROUP_HOMOMORPHISM_INV th]) THEN
  SUBGOAL_THEN `(f:A->B) x IN group_carrier U /\ f y IN group_carrier U`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_mul U ((f:A->B) y) (f x) = group_mul U (f x) (f y)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* With Frobenius density as a hypothesis. If a_l = 2 mod p at all good      *)
(* l = 1 mod pN outside S0, the Frobenius elements fixing a primitive pN-th  *)
(* root of unity have trace 2 and determinant 1, so rho_{E,p} is not         *)
(* absolutely irreducible (GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_         *)
(* UNIPOTENT_FROBENIUS); but it is irreducible and complex conjugation has   *)
(* trace 0 and determinant -1, so it is absolutely irreducible.             *)
(* ------------------------------------------------------------------------- *)

let EC_NOT_FORALL_TRACE_TWO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p N S0.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_galois_irreducible (subfield_generated k {},k) I
         (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
          ring_of_int k A4,ring_of_int k A6) p /\
        ~(N = 0) /\ FINITE S0
        ==> ~(!l. prime l /\ ~(l IN S0) /\ (l == 1) (mod (p * N)) /\
                  ~((&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6))
                  ==> (ec_trace(integer_mod_ring l,A1 rem &l,A2 rem &l,
                                A3 rem &l,A4 rem &l,A6 rem &l) == &2)
                      (mod &p))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "kc kz gal fd pp p2 disc irr nz fin" THEN
  DISCH_THEN(LABEL_TAC "tr") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`] GRC_CURVE_L) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `p:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  ABBREV_TAC
   `rho = ec_galois_rep (k:A ring,ring_of_int k A1,ring_of_int k A2,
                         ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                        p (P,Q)` THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_FINITE_LEVEL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_IRREDUCIBLE_REP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Complex conjugation, and absolute irreducibility *)
  SUBGOAL_THEN
   `algebraic_extension(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_IMP_ALGEBRAIC_EXTENSION THEN
    MATCH_MP_TAC GALOIS_IMP_NORMAL_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` QBAR_COMPLEX_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A`
    (X_CHOOSE_THEN `ce:A->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(REWRITE_RULE[I_THM] (ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `ring_of_int k A1:A`; `ring_of_int k A2:A`; `ring_of_int k A3:A`;
    `ring_of_int k A4:A`; `ring_of_int k A6:A`; `p:num`;
    `P:(A#A)option`; `Q:(A#A)option`; `c:A->A`]
   EC_GALOIS_REP_INVOLUTION_TRACE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `rho:(A->A)->int^2^2`; `c:A->A`]
   FRD_GALOIS_REP_ABSOLUTELY_IRREDUCIBLE) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR] THEN
  DISCH_TAC THEN
  (* A primitive pN-th root of unity and the cyclotomic character *)
  MP_TAC(ISPECL [`k:A ring`; `(p:num) * N`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `(p:num) * N`; `z:A`] CYCLOTOMIC_CHARACTER_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; MULT_EQ_0] THEN DISCH_TAC THEN
  ABBREV_TAC
   `H = group_kernel
         (galois_group(subfield_generated k {},k) I,
          unit_group(integer_mod_ring ((p:num) * N)))
         (cyclotomic_character (k:A ring) ((p:num) * N))` THEN
  ABBREV_TAC
   `S = (S0:num->bool) UNION {l | l divides (p:num) * N} UNION
        {l | l = p \/
             (&l:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)}` THEN
  SUBGOAL_THEN
   `H normal_subgroup_of galois_group(subfield_generated (k:A ring) {},k) I`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC NORMAL_SUBGROUP_GROUP_KERNEL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated (k:A ring) {},k) I) /\
        (!x. x IN {z} ==> g x = x)
        ==> g IN H`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN
    MP_TAC(ISPECL [`k:A ring`; `(p:num) * N`; `z:A`]
      CYCLOTOMIC_CHARACTER_KERNEL_Q) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED; IN_SING;
                 NOT_IN_EMPTY] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier
                (galois_group(subfield_generated (k:A ring) {},k) I) /\
          y IN group_carrier
                (galois_group(subfield_generated k {},k) I)
          ==> group_mul (galois_group(subfield_generated k {},k) I)
               (group_mul (galois_group(subfield_generated k {},k) I)
                 x y)
               (group_inv (galois_group(subfield_generated k {},k) I)
                 (group_mul
                   (galois_group(subfield_generated k {},k) I)
                   y x)) IN H`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FRD_COMMUTATOR_KERNEL THEN
    ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FINITE_UNION] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_DIVISORS THEN ASM_REWRITE_TAC[MULT_EQ_0];
      MATCH_MP_TAC CPF_FINITE_BAD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Frobenius elements in H have trace 2 and determinant 1 *)
  SUBGOAL_THEN
   `!q v m f.
        prime q /\ ~(q IN (S:num->bool)) /\
        valuation_lies_over (k:A ring) (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f /\
        f IN (H:(A->A)->bool)
        ==> ring_matrix_trace (integer_mod_ring p)
             ((rho:(A->A)->int^2^2) f) =
            ring_add (integer_mod_ring p) (ring_1 (integer_mod_ring p))
                     (ring_1 (integer_mod_ring p)) /\
            ring_matrix_det (integer_mod_ring p) (rho f) =
            ring_1 (integer_mod_ring p)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    EXPAND_TAC "S" THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM; group_kernel;
                CONJUNCT1(CONJUNCT2 UNIT_GROUP)] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(q divides p)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
      VALUATION_LIES_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "frob")) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`;
                   `(p:num) * N`; `z:A`; `f:A->A`]
      QBAR_CYCLOTOMIC_FROBENIUS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REMOVE_THEN "frob" MATCH_MP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_RING_OF_INTEGERS) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[INT_REM_EQ; GSYM num_congruent] THEN
    ONCE_REWRITE_TAC[CONG_SYM] THEN DISCH_TAC THEN
    REMOVE_THEN "tr" (MP_TAC o SPEC `q:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `q:num`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`; `v:A->bool`; `m:A->bool`; `f:A->A`]
      EC_GALOIS_REP_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN
    REWRITE_TAC[INT_REM_EQ; GSYM num_congruent] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(ec_trace(integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                  A4 rem &q,A6 rem &q) == &2) (mod &p)` THEN
      ASM_SIMP_TAC[ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN
      CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
      EXISTS_TAC `(p:num) * N` THEN
      ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring p`; `rho:(A->A)->int^2^2`;
    `H:(A->A)->bool`; `{z:A}`; `S:num->bool`]
   GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_SING; SING_SUBSET;
                    EMPTY_SUBSET];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tame eigenvector at a supersingular prime.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* TCH part 1: algebra. A left eigenvector (a,b) for l and a second one      *)
(* (c,d) for u, independent, make the rotation (b,-a) a right eigenvector    *)
(* for u (the trace is l + u); in characteristic p the Frobenius image of a  *)
(* left eigenvector for l over the prime field is one for l^p.               *)
(* ------------------------------------------------------------------------- *)

let TCH_MAT2_EIGEN = prove
 (`!(f:A ring) a b c d m11 m12 m21 m22 l u.
        field f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ d IN ring_carrier f /\
        m11 IN ring_carrier f /\ m12 IN ring_carrier f /\
        m21 IN ring_carrier f /\ m22 IN ring_carrier f /\
        l IN ring_carrier f /\ u IN ring_carrier f /\
        ring_add f (ring_mul f a m11) (ring_mul f b m21) = ring_mul f l a /\
        ring_add f (ring_mul f a m12) (ring_mul f b m22) = ring_mul f l b /\
        ring_add f (ring_mul f c m11) (ring_mul f d m21) = ring_mul f u c /\
        ring_add f (ring_mul f c m12) (ring_mul f d m22) = ring_mul f u d /\
        ~(ring_sub f (ring_mul f a d) (ring_mul f b c) = ring_0 f)
        ==> ring_add f (ring_mul f m11 b) (ring_mul f m12 (ring_neg f a)) =
            ring_mul f u b /\
            ring_add f (ring_mul f m21 b) (ring_mul f m22 (ring_neg f a)) =
            ring_mul f u (ring_neg f a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_add f m11 m22 = ring_add f l u:A` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`f:A ring`; `ring_sub f (ring_mul f a d) (ring_mul f b c):A`]
     INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_ADD; RING_SUB; RING_MUL] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC;
    CONJ_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    RING_TAC]);;

let TCH_FROB_EIGEN = prove
 (`!(f:A ring) p a b l n11 n12 n21 n22.
        field f /\ ring_char f = p /\ prime p /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ l IN ring_carrier f /\
        ring_add f (ring_mul f a (ring_of_num f n11))
                   (ring_mul f b (ring_of_num f n21)) = ring_mul f l a /\
        ring_add f (ring_mul f a (ring_of_num f n12))
                   (ring_mul f b (ring_of_num f n22)) = ring_mul f l b /\
        ~(ring_sub f (ring_mul f a (ring_pow f b p))
                     (ring_mul f b (ring_pow f a p)) = ring_0 f)
        ==> ring_add f (ring_mul f (ring_of_num f n11) b)
                       (ring_mul f (ring_of_num f n12) (ring_neg f a)) =
            ring_mul f (ring_pow f l p) b /\
            ring_add f (ring_mul f (ring_of_num f n21) b)
                       (ring_mul f (ring_of_num f n22) (ring_neg f a)) =
            ring_mul f (ring_pow f l p) (ring_neg f a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `ring_char (f:A ring) = p`)) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ring_endomorphism] o
    MATCH_MP RING_ENDOMORPHISM_FROBENIUS) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th)) THEN
    ASSUME_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th))) THEN
  MATCH_MP_TAC TCH_MAT2_EIGEN THEN
  MAP_EVERY EXISTS_TAC
   [`ring_pow f a (ring_char f):A`; `ring_pow f b (ring_char f):A`;
    `l:A`] THEN
  ASM_SIMP_TAC[RING_POW; RING_OF_NUM] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `\x:A. ring_pow f x (ring_char f)` o
      check (fun th -> rand(concl th) = `ring_mul f l a:A`));
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\x:A. ring_pow f x (ring_char f)` o
      check (fun th -> rand(concl th) = `ring_mul f l b:A`))] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_MUL; RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Additive maps from a subgroup s of a group into a ring.                   *)
(* ------------------------------------------------------------------------- *)

let TCH_LIN_ID = prove
 (`!(G:A group) (r:B ring) s ll.
        s subgroup_of G /\
        (!R. R IN s ==> ll R IN ring_carrier r) /\
        (!R S. R IN s /\ S IN s
               ==> ll(group_mul G R S) = ring_add r (ll R) (ll S))
        ==> ll(group_id G) = ring_0 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_id G:A`; `group_id G:A`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `group_mul G (group_id G) (group_id G) = group_id G:A`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_LID THEN REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[RING_ADD_EQ_LEFT]);;

let TCH_LIN_POW = prove
 (`!(G:A group) (r:B ring) s ll P.
        s subgroup_of G /\ P IN s /\
        (!R. R IN s ==> ll R IN ring_carrier r) /\
        (!R S. R IN s /\ S IN s
               ==> ll(group_mul G R S) = ring_add r (ll R) (ll S))
        ==> !n. ll(group_pow G P n) = ring_mul r (ll P) (ring_of_num r n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ll:A->B) P IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[group_pow; ring_of_num] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN MATCH_MP_TAC TCH_LIN_ID THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[group_pow; ring_of_num; IN_SUBGROUP_POW] THEN
    UNDISCH_TAC `(ll:A->B) P IN ring_carrier r` THEN
    SPEC_TAC(`(ll:A->B) P`,`x:B`) THEN REPEAT STRIP_TAC THEN
    ZCC_PURE_RING_TAC]);;

let TCH_LIN_COMB = prove
 (`!(G:A group) (r:B ring) s ll P Q.
        s subgroup_of G /\ P IN s /\ Q IN s /\
        (!R. R IN s ==> ll R IN ring_carrier r) /\
        (!R S. R IN s /\ S IN s
               ==> ll(group_mul G R S) = ring_add r (ll R) (ll S))
        ==> !i j. ll(group_mul G (group_pow G P i) (group_pow G Q j)) =
                  ring_add r (ring_mul r (ll P) (ring_of_num r i))
                             (ring_mul r (ll Q) (ring_of_num r j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `r:B ring`; `s:A->bool`; `ll:A->B`; `P:A`]
    TCH_LIN_POW) THEN
  MP_TAC(ISPECL [`G:A group`; `r:B ring`; `s:A->bool`; `ll:A->B`; `Q:A`]
    TCH_LIN_POW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[IN_SUBGROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* Independence: ll(P) <> 0, and ll(Q) / ll(P) is not fixed by Frobenius     *)
(* (else it is some c < p and P^c Q^(p-1) = 1).                              *)
(* ------------------------------------------------------------------------- *)

let TCH_FROB_FIXED_NUM = prove
 (`!(r:B ring) x.
        field r /\ prime(ring_char r) /\ x IN ring_carrier r /\
        ring_pow r x (ring_char r) = x
        ==> ?c. c < ring_char r /\ x = ring_of_num r c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:B ring` FROBENIUS_FIXED) THEN
  MP_TAC(ISPEC `r:B ring` PRIME_SUBRING_FINITE) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_IMP_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MESON_TAC[]);;

let TCH_RATIO_IDENTITY = prove
 (`!(r:B ring) a b ia aa bb iaa.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ia IN ring_carrier r /\ aa IN ring_carrier r /\
        bb IN ring_carrier r /\ iaa IN ring_carrier r /\
        ring_mul r a ia = ring_1 r /\ ring_mul r aa iaa = ring_1 r /\
        ring_sub r (ring_mul r a bb) (ring_mul r b aa) = ring_0 r
        ==> ring_mul r bb iaa = ring_mul r b ia`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let TCH_FROB_RATIO = prove
 (`!(r:B ring) a b n.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(a = ring_0 r) /\
        ring_sub r (ring_mul r a (ring_pow r b n))
                   (ring_mul r b (ring_pow r a n)) = ring_0 r
        ==> ring_pow r (ring_mul r b (ring_inv r a)) n =
            ring_mul r b (ring_inv r a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv r a IN ring_carrier r /\
                ring_mul r a (ring_inv r a) = ring_1 r:B`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r a n) (ring_pow r (ring_inv r a) n) = ring_1 r:B`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN MATCH_MP_TAC TCH_RATIO_IDENTITY THEN
  MAP_EVERY EXISTS_TAC [`a:B`; `ring_pow r a n:B`] THEN
  ASM_SIMP_TAC[RING_POW]);;

let TCH_COMB_ZERO = prove
 (`!(r:B ring) a b ia e.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ia IN ring_carrier r /\ e IN ring_carrier r /\
        ring_mul r a ia = ring_1 r /\ ring_add r e (ring_1 r) = ring_0 r
        ==> ring_add r (ring_mul r a (ring_mul r b ia)) (ring_mul r b e) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let TCH_DELTA = prove
 (`!(G:A group) (r:B ring) s ll P Q p.
        field r /\ ring_char r = p /\ prime p /\
        s subgroup_of G /\ P IN s /\ Q IN s /\
        (!R. R IN s ==> ll R IN ring_carrier r) /\
        (!R. R IN s /\ ll R = ring_0 r ==> R = group_id G) /\
        (!R S. R IN s /\ S IN s
               ==> ll(group_mul G R S) = ring_add r (ll R) (ll S)) /\
        (!i j i' j'. i < p /\ j < p /\ i' < p /\ j' < p /\
                     group_mul G (group_pow G P i) (group_pow G Q j) =
                     group_mul G (group_pow G P i') (group_pow G Q j')
                     ==> i = i' /\ j = j')
        ==> ~(ll P = ring_0 r) /\
            ~(ring_sub r (ring_mul r (ll P) (ring_pow r (ll Q) p))
                         (ring_mul r (ll Q) (ring_pow r (ll P) p)) =
              ring_0 r)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zero")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inj")))))))))) THEN
  SUBGOAL_THEN
   `2 <= (p:num) /\ 0 < (p:num) /\ 1 < (p:num) /\ (p:num) - 1 < p /\
    ~((p:num) - 1 = 0) /\ (p:num) - 1 + 1 = p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(P = group_id G:A) /\
    !c. c < p
        ==> ~(group_mul G (group_pow G P c) (group_pow G Q (p - 1)) =
              group_id G:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN
      REMOVE_THEN "inj" (MP_TAC o SPECL [`1:num`; `0:num`; `0:num`; `0:num`])
      THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[GROUP_POW_ID]; REWRITE_TAC[ARITH_EQ]];
      X_GEN_TAC `c:num` THEN DISCH_TAC THEN DISCH_TAC THEN
      REMOVE_THEN "inj"
       (MP_TAC o SPECL [`c:num`; `(p:num) - 1`; `0:num`; `0:num`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[group_pow] THEN SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
        ASM_REWRITE_TAC[]]];
    REMOVE_THEN "inj" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!R. R IN s /\ ~(R = group_id G) ==> ~((ll:A->B) R = ring_0 r)`
  (LABEL_TAC "nz") THENL
   [REMOVE_THEN "zero" MP_TAC THEN MESON_TAC[];
    REMOVE_THEN "zero" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`G:A group`; `r:B ring`; `s:A->bool`; `ll:A->B`;
                 `P:A`; `Q:A`] TCH_LIN_COMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comb") THEN
  SUBGOAL_THEN `~((ll:A->B) P = ring_0 r)` ASSUME_TAC THENL
   [USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(ll:A->B) P IN ring_carrier r /\ (ll:A->B) Q IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = (ll:A->B) P` THEN ABBREV_TAC `b = (ll:A->B) Q` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `a:B`; `b:B`; `p:num`] TCH_FROB_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `ring_mul r b (ring_inv r a):B`]
    TCH_FROB_FIXED_NUM) THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  USE_THEN "nz" (MP_TAC o SPEC
   `group_mul G (group_pow G P c) (group_pow G Q (p - 1)):A`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_POW]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
  REMOVE_THEN "comb" (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    lhs(concl th) = `ring_mul r b (ring_inv r a):B`)) THEN
  MATCH_MP_TAC TCH_COMB_ZERO THEN
  ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
  ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL]);;

(* ------------------------------------------------------------------------- *)
(* TCH part 2: valuations. z IN m for z^(p^2 - 1) = p, and at a good         *)
(* supersingular p the element t / z, t = x / y, is a unit of v at every     *)
(* nonzero (x,y) IN E[p]: x^((p^2-1)/2) p and y^2 / x^3 are units            *)
(* (EC_SUPERSINGULAR_TORSION_VALUATION), and (t / z)^(p^2 - 1) times their   *)
(* product (a unit) is 1.                                                    *)
(* ------------------------------------------------------------------------- *)

let TCH_VAL_POW_IN = prove
 (`!(k:A ring) v m x n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k /\ ~(n = 0) /\ ring_pow k x n IN v
        ==> x IN v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `x:A`] MRA_VAL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_1 k = ring_mul k (ring_pow k x n) (ring_pow k (ring_inv k x) n):A`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
    ASM_SIMP_TAC[]]);;

let TCH_UNIT_FROM_POW = prove
 (`!(k:A ring) v m w u n.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        w IN ring_carrier k /\ ~(n = 0) /\ u IN v /\ ~(u IN m) /\
        ring_mul k (ring_pow k w n) u = ring_1 k
        ==> w IN v /\ ~(w IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `u:A`]
    ZCC_VAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NDL_VAL_POW_UNIT THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_pow k w n = ring_inv k u:A` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
    ASM_SIMP_TAC[RING_POW];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(ring_1 k IN (m:A->bool))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_1 k = ring_mul k (ring_inv k u) u:A` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_LINV THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let TCH_TS_ID0 = prove
 (`!f x y z:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\
        ~(x = ring_0 f) /\ ~(y = ring_0 f) /\ ~(z = ring_0 f)
        ==> ring_mul f
             (ring_mul f (ring_pow f (ring_div f (ring_div f x y) z) 2) x)
             (ring_mul f (ring_div f (ring_pow f y 2) (ring_pow f x 3))
                         (ring_pow f z 2)) =
            ring_1 f`,
  FIELD_TAC);;

let TCH_TS_POW = prove
 (`!(f:A ring) x z w u c N.
        x IN ring_carrier f /\ z IN ring_carrier f /\
        w IN ring_carrier f /\ u IN ring_carrier f /\
        ring_mul f (ring_mul f (ring_pow f w 2) x)
                   (ring_mul f u (ring_pow f z 2)) = ring_1 f /\
        ring_pow f z (2 * N) = c
        ==> ring_mul f (ring_pow f w (2 * N))
             (ring_mul f (ring_mul f (ring_pow f x N) c) (ring_pow f u N)) =
            ring_1 f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier f` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\q:A. ring_pow f q N` o
    check (fun th -> rand(concl th) = `ring_1 f:A`)) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_POW; RING_POW_ONE; RING_POW_POW; RING_MUL;
               RING_POW] THEN
  SUBGOAL_THEN
   `ring_pow f w (2 * N) IN ring_carrier f /\
    ring_pow f x N IN ring_carrier f /\
    ring_pow f u N IN ring_carrier (f:A ring)`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow f w (2 * N):A`,`a:A`) THEN
  SPEC_TAC(`ring_pow f x N:A`,`b:A`) THEN
  SPEC_TAC(`ring_pow f u N:A`,`d:A`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let TCH_SETUP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m z.
        algebraically_closed_field k /\ ring_char k = 0 /\ prime p /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP 2 - 1) = ring_of_num k p
        ==> field k /\ valuation_subring k v /\
            maximal_ideal (subring_generated k v) m /\
            (!n. ring_of_int k n IN m <=> &p divides n) /\
            ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            ring_of_int k A1 IN v /\ ring_of_int k A2 IN v /\
            ring_of_int k A3 IN v /\ ring_of_int k A4 IN v /\
            ring_of_int k A6 IN v /\
            ring_of_int k A1 IN ring_carrier k /\
            ring_of_int k A2 IN ring_carrier k /\
            ring_of_int k A3 IN ring_carrier k /\
            ring_of_int k A4 IN ring_carrier k /\
            ring_of_int k A6 IN ring_carrier k /\
            ~(ec_disc(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) = ring_0 k) /\
            z IN m /\ ~(z = ring_0 k) /\
            field(quotient_ring (subring_generated k v) m) /\
            ring_char(quotient_ring (subring_generated k v) m) = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
  SUBGOAL_THEN `~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0)` ASSUME_TAC
  THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&p:int) divides &0)` THEN REWRITE_TAC[INT_DIVIDES_0];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[GXA_EC_DISC_INT] THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (subring_generated (k:A ring) v) m) = p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~(p EXP 2 - 1 = 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`2:num`; `p:num`; `2:num`; `p:num`] LE_MULT2) THEN
    ASM_REWRITE_TAC[EXP_2] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k p IN (m:A->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    REWRITE_TAC[INT_DIVIDES_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k (ring_0 k) (p EXP 2 - 1) = ring_of_num k p:A` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    DISCH_TAC] THEN
  MATCH_MP_TAC MRA_VAL_POW_M THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->bool`; `p EXP 2 - 1`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TCH_VAL_POW_IN THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A->bool`; `p EXP 2 - 1`] THEN
  ASM_SIMP_TAC[]);;

let TCH_TORS_UNIT = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m z x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP 2 - 1) = ring_of_num k p /\
        SOME(x,y) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                              ring_of_int k A3,ring_of_int k A4,
                              ring_of_int k A6) p
        ==> x IN ring_carrier k /\ y IN ring_carrier k /\
            ~(x = ring_0 k) /\ ~(y = ring_0 k) /\ ~(x IN v) /\
            ring_div k (ring_div k x y) z IN v /\
            ~(ring_div k (ring_div k x y) z IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`]
    TCH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `x:A`; `y:A`]
    EC_SUPERSINGULAR_TORSION_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `SOME(x:A,y:A) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM; ec_curve];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `p EXP 2 - 1 = 2 * ((p EXP 2 - 1) DIV 2) /\
    ~((p EXP 2 - 1) DIV 2 = 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ODD p /\ 2 <= p` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_ODD; PRIME_GE_2]; ALL_TAC] THEN
    SUBGOAL_THEN `2 EXP 2 <= p EXP 2` MP_TAC THENL
     [ASM_REWRITE_TAC[EXP_MONO_LE]; ALL_TAC] THEN
    CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN DISCH_TAC THEN
    SUBGOAL_THEN `EVEN(p EXP 2 - 1)` MP_TAC THENL
     [REWRITE_TAC[EVEN_SUB; GSYM NOT_ODD; ODD_EXP] THEN
      ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    REWRITE_TAC[EVEN_EXISTS] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
    ASM_SIMP_TAC[DIV_MULT; ARITH_EQ] THEN
    UNDISCH_TAC `4 <= p EXP 2` THEN UNDISCH_TAC `p EXP 2 - 1 = 2 * j` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `N = (p EXP 2 - 1) DIV 2` THEN
  UNDISCH_TAC `ring_pow k z (p EXP 2 - 1) = ring_of_num k p:A` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_mul k (ring_pow k x N) (ring_of_num k p):A`] SSH_VUNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
    `ring_div k (ring_pow k y 2) (ring_pow k x 3):A`] SSH_VUNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 k) /\ ~(y:A = ring_0 k)` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC
       `~(ring_mul k (ring_pow k x N) (ring_of_num k p) = ring_0 (k:A ring))`;
      UNDISCH_TAC
       `~(ring_div k (ring_pow k y 2) (ring_pow k x 3) = ring_0 (k:A ring))`]
    THEN ASM_SIMP_TAC[RING_POW_ZERO; RING_MUL_LZERO; RING_OF_NUM; ring_div;
                      RING_INV; RING_POW; ARITH_EQ];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_of_num k p IN (m:A->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    REWRITE_TAC[INT_DIVIDES_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_mul k (ring_pow k x N) (ring_of_num k p) IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (ring_pow k x N) (ring_of_num k p))
               (ring_pow k (ring_div k (ring_pow k y 2) (ring_pow k x 3)) N)
    IN (v:A->bool) /\
    ~(ring_mul k (ring_mul k (ring_pow k x N) (ring_of_num k p))
                 (ring_pow k (ring_div k (ring_pow k y 2) (ring_pow k x 3))
                             N) IN (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
      `ring_mul k (ring_mul k (ring_pow k x N) (ring_of_num k p))
                  (ring_pow k (ring_div k (ring_pow k y 2) (ring_pow k x 3))
                              N):A`] SSH_VUNIT) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
      `ring_mul k (ring_pow k x N) (ring_of_num k p):A`;
      `ring_pow k (ring_div k (ring_pow k y 2) (ring_pow k x 3)) N:A`]
      RING_UNIT_MUL) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
      `ring_div k (ring_pow k y 2) (ring_pow k x 3):A`; `N:num`]
      RING_UNIT_POW) THEN
    ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k (ring_div k (ring_div k x y) z) (2 * N))
     (ring_mul k (ring_mul k (ring_pow k x N) (ring_of_num k p))
       (ring_pow k (ring_div k (ring_pow k y 2) (ring_pow k x 3)) N)) =
    ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TCH_TS_POW THEN EXISTS_TAC `z:A` THEN
    ASM_SIMP_TAC[RING_DIV; RING_POW] THEN
    MATCH_MP_TAC TCH_TS_ID0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TCH_UNIT_FROM_POW THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`;
    `ring_mul k (ring_mul k (ring_pow k x N) (ring_of_num k p))
                (ring_pow k (ring_div k (ring_pow k y 2) (ring_pow k x 3))
                            N):A`;
    `2 * N`] THEN
  ASM_SIMP_TAC[RING_DIV; MULT_EQ_0; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* TCH part 3: with W(R) = t(R) / z, W(R1 + R2) == W(R1) + W(R2) (mod m) on  *)
(* E[p] (EC_VALUATION_FORMAL_ADD at c = z; W(-R) == -W(R) by TVR_NEG), and   *)
(* for g in inertia the residue of g(t) / z is tame_character z g times that *)
(* of t / z (QBAR_INERTIA_GROUP_TAME_UNIT: g(z) = a z, a a unit of v).       *)
(* ------------------------------------------------------------------------- *)

let TCH_DIV_ID1 = prove
 (`!f t1 t2 t3 z:A.
        field f /\ t1 IN ring_carrier f /\ t2 IN ring_carrier f /\
        t3 IN ring_carrier f /\ z IN ring_carrier f /\ ~(z = ring_0 f)
        ==> ring_sub f (ring_div f t3 z)
             (ring_add f (ring_div f t1 z) (ring_div f t2 z)) =
            ring_mul f z
             (ring_div f (ring_sub f t3 (ring_add f t1 t2)) (ring_pow f z 2))`,
  FIELD_TAC);;

let TCH_DIV_ID2 = prove
 (`!f t1 t2 z:A.
        field f /\ t1 IN ring_carrier f /\ t2 IN ring_carrier f /\
        z IN ring_carrier f /\ ~(t1 = ring_0 f) /\ ~(z = ring_0 f)
        ==> ring_add f (ring_div f t1 z) (ring_div f t2 z) =
            ring_mul f
             (ring_mul f (ring_div f (ring_add f t2 t1) (ring_pow f t1 2))
                         (ring_pow f (ring_div f t1 z) 2))
             z`,
  FIELD_TAC);;

let TCH_DIV_ID3 = prove
 (`!f a z w:A.
        field f /\ a IN ring_carrier f /\ z IN ring_carrier f /\
        w IN ring_carrier f /\ ~(z = ring_0 f)
        ==> ring_div f (ring_mul f (ring_mul f a z) w) z = ring_mul f a w`,
  FIELD_TAC);;

let TCH_ADD_NONE_RES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m z x1 y1 x2 y2.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP 2 - 1) = ring_of_num k p /\
        SOME(x1,y1) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p /\
        SOME(x2,y2) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p /\
        ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1)) (SOME(x2,y2)) = NONE
        ==> ring_add k (ring_div k (ring_div k x1 y1) z)
                       (ring_div k (ring_div k x2 y2) z) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`]
    TCH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`;
                 `x1:A`; `y1:A`] TCH_TORS_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`;
                 `x2:A`; `y2:A`] TCH_TORS_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6)
           (SOME(x1:A,y1)) (SOME(x2,y2)) = NONE` THEN
  REWRITE_TAC[EC_ADD_EQ_NONE] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `x1:A = x2`)) THEN
  SUBGOAL_THEN
   `y2 = ring_neg k (ring_add k y1 (ring_add k (ring_mul k (ring_of_int k A1)
                                                         x1)
                                           (ring_of_int k A3))):A`
  SUBST_ALL_TAC THENL
   [UNDISCH_TAC
     `ring_add k y1 (ring_add k y2 (ring_add k (ring_mul k (ring_of_int k A1)
                                                         x1)
                                             (ring_of_int k A3))) =
      ring_0 (k:A ring)` THEN
    MAP_EVERY UNDISCH_TAC
     [`(y1:A) IN ring_carrier k`; `(y2:A) IN ring_carrier k`;
      `(x1:A) IN ring_carrier k`; `ring_of_int k A1 IN ring_carrier k:A->bool`;
      `ring_of_int k A3 IN ring_carrier k:A->bool`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x1:A`; `y1:A`] TVR_NEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `SOME(x1:A,y1) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_div k x1 y1:A`;
                 `ring_div k x1
                   (ring_neg k (ring_add k y1
                     (ring_add k (ring_mul k (ring_of_int k A1) x1)
                                 (ring_of_int k A3)))):A`;
                 `z:A`] TCH_DIV_ID2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0] THEN
    REWRITE_TAC[ring_div] THEN ASM_SIMP_TAC[RING_MUL; RING_INV; RING_NEG;
      RING_ADD; RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let TCH_ADD_SOME_RES = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m z x1 y1 x2 y2 x3 y3.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP 2 - 1) = ring_of_num k p /\
        SOME(x1,y1) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p /\
        SOME(x2,y2) IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                ring_of_int k A3,ring_of_int k A4,
                                ring_of_int k A6) p /\
        ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)
               (SOME(x1,y1)) (SOME(x2,y2)) = SOME(x3,y3)
        ==> ring_sub k (ring_div k (ring_div k x3 y3) z)
             (ring_add k (ring_div k (ring_div k x1 y1) z)
                         (ring_div k (ring_div k x2 y2) z)) IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`]
    TCH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`;
                 `x1:A`; `y1:A`] TCH_TORS_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`;
                 `x2:A`; `y2:A`] TCH_TORS_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`;
                 `z:A`] EC_VALUATION_FORMAL_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`SOME(x1:A,y1) IN
       ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p`;
      `SOME(x2:A,y2) IN
       ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p`] THEN
    SIMP_TAC[ec_tors; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x4:A` (X_CHOOSE_THEN `y4:A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `x3:A = x4`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `y3:A = y4`)) THEN
  SUBGOAL_THEN `(x3:A) IN ring_carrier k /\ (y3:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `SOME(x1:A,y1:A)`;
                   `SOME(x2:A,y2:A)`] EC_TORSION_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`SOME(x1:A,y1) IN
         ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p`;
        `SOME(x2:A,y2) IN
         ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p`] THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM];
      ASM_REWRITE_TAC[ec_curve] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_div k x1 y1:A`; `ring_div k x2 y2:A`;
                 `ring_div k x3 y3:A`; `z:A`] TCH_DIV_ID1) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

let TCH_GAL_RES = prove
 (`!(k:A ring) v m g z t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                (subring_generated k v) m) /\
        z IN ring_carrier k /\ ~(z = ring_0 k) /\
        t IN ring_carrier k /\ ring_div k t z IN v
        ==> ring_div k (g t) z IN v /\
            ring_coset (subring_generated k v) m (ring_div k (g t) z) =
            ring_mul (quotient_ring (subring_generated k v) m)
              (tame_character (k,v,m) z g)
              (ring_coset (subring_generated k v) m (ring_div k t z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] MRA_VAL_RULES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inert")) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `algebraic_extension(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    QBAR_INERTIA_GROUP_TAME_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:A` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `a:A`] SSH_VUNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ring_div k t z IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k ((g:A->A) t) z = ring_mul k a (g (ring_div k t z))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `t:A`; `z:A`] FIELD_DIV_LMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
      [SYM th]) THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_DIV]) o
      check (fun th -> concl th = `ring_homomorphism(k,k) (g:A->A)`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `(g:A->A) z`)) THEN
    MATCH_MP_TAC TCH_DIV_ID3 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `a:A`;
                 `(g:A->A) (ring_div k t z)`] QUOTIENT_RING_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`(g:A->A) (ring_div k t z)`; `ring_div k t z:A`]
    o last o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "inert" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* TCH part 4: the residue map L(R) = residue of t(R) / z on E[p], with      *)
(* L(O) = 0: it lands in the residue field, vanishes only at O, is additive  *)
(* and turns g in inertia into multiplication by tame_character z g.         *)
(* ------------------------------------------------------------------------- *)

let TCH_TAME_CARRIER = prove
 (`!(k:A ring) v m z g.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> tame_character (k,v,m) z g IN
            ring_carrier(quotient_ring (subring_generated k v) m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tame_character] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ASM_SIMP_TAC[]);;

let TCH_LMAP = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p v m z.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP 2 - 1) = ring_of_num k p
        ==> ?ll. (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) p
                      ==> ll R IN
                          ring_carrier
                           (quotient_ring (subring_generated k v) m)) /\
                 (!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                    ring_of_int k A3,ring_of_int k A4,
                                    ring_of_int k A6) p /\
                      ll R = ring_0 (quotient_ring (subring_generated k v) m)
                      ==> R = NONE) /\
                 (!R S. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) p /\
                        S IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) p
                        ==> ll(group_mul
                                (ec_group(k,ring_of_int k A1,ring_of_int k A2,
                                          ring_of_int k A3,ring_of_int k A4,
                                          ring_of_int k A6)) R S) =
                            ring_add (quotient_ring (subring_generated k v) m)
                              (ll R) (ll S)) /\
                 (!g R. g IN group_carrier
                              (inertia_group
                                (subfield_generated k {},k) I
                                (subring_generated k v) m) /\
                        R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                                      ring_of_int k A3,ring_of_int k A4,
                                      ring_of_int k A6) p
                        ==> ll(ec_map g R) =
                            ring_mul (quotient_ring (subring_generated k v) m)
                              (tame_character (k,v,m) z g) (ll R))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`]
    TCH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_VAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`] ZCC_RES_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rcar")
   (CONJUNCTS_THEN2 (LABEL_TAC "rzero") (LABEL_TAC "req")))))) THEN
  MP_TAC(BETA_RULE(ISPECL [`ring_0 k:A`; `\q:A#A. ring_div k (FST q) (SND q)`]
    option_RECURSION)) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `tf:(A#A)option->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_div k (ring_0 k) z = ring_0 (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p
        ==> ring_div k ((tf:(A#A)option->A) R) z IN v /\
            (~(R = NONE) ==> ~(ring_div k (tf R) z IN m))`
  (LABEL_TAC "wv") THENL
   [REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM] THEN
    ASM_SIMP_TAC[option_DISTINCT; IN_SUBRING_0] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`;
                   `x:A`; `y:A`] TCH_TORS_UNIT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m
      (ring_div k ((tf:(A#A)option->A) NONE) z) =
    ring_0 (quotient_ring (subring_generated k v) m)`
  (LABEL_TAC "lnone") THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o check (fun th ->
      can (term_match [] `ring_homomorphism(r,r') (f:A->A->bool)`)
          (concl th))) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p
        ==> ring_coset (subring_generated k v) m
              (ring_div k ((tf:(A#A)option->A) R) z) IN
            ring_carrier (quotient_ring (subring_generated k v) m)`
  (LABEL_TAC "lcar") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "rcar" MATCH_MP_TAC THEN
    USE_THEN "wv" (MP_TAC o SPEC `R:(A#A)option`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\R. ring_coset (subring_generated k v) m
         (ring_div k ((tf:(A#A)option->A) R) z)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "lcar" MATCH_ACCEPT_TAC;
    X_GEN_TAC `R:(A#A)option` THEN STRIP_TAC THEN
    USE_THEN "wv" (MP_TAC o SPEC `R:(A#A)option`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ring_coset (subring_generated k v) m
        (ring_div k ((tf:(A#A)option->A) R) z) =
      ring_0 (quotient_ring (subring_generated k v) m)` THEN
    USE_THEN "rzero" (fun th -> ASM_SIMP_TAC[th]);
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; FORALL_AND_THM] THEN
    REPEAT CONJ_TAC THENL
     [STRIP_TAC THEN
      REWRITE_TAC[CONJUNCT1 ec_add] THEN USE_THEN "lnone" SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_LZERO THEN
      REWRITE_TAC[RING_0];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      REWRITE_TAC[CONJUNCT1 ec_add] THEN USE_THEN "lnone" SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_LZERO THEN
      USE_THEN "lcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 ec_add)] THEN
      USE_THEN "lnone" SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_RZERO THEN
      USE_THEN "lcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x1:A`; `y1:A`; `x2:A`; `y2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_div k ((tf:(A#A)option->A) (SOME(x1,y1))) z IN v /\
      ring_div k ((tf:(A#A)option->A) (SOME(x2,y2))) z IN v`
    MP_TAC THENL
     [CONJ_TAC THEN USE_THEN "wv" (MP_TAC o SPEC `SOME(x1:A,y1:A)`) THEN
      USE_THEN "wv" (MP_TAC o SPEC `SOME(x2:A,y2:A)`) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ring_div k (ring_div k x1 y1) z:A`;
                   `ring_div k (ring_div k x2 y2) z:A`] QUOTIENT_RING_ADD) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `SOME(x1:A,y1:A)`;
                   `SOME(x2:A,y2:A)`] EC_TORSION_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`SOME(x1:A,y1) IN
         ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p`;
        `SOME(x2:A,y2) IN
         ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p`] THEN
      SIMP_TAC[ec_tors; IN_ELIM_THM];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
             (SOME(x1:A,y1)) (SOME(x2,y2)) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p`
    ASSUME_TAC THENL
     [REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISJ_CASES_TAC(ISPEC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
             (SOME(x1:A,y1)) (SOME(x2,y2))` (cases "option"))
    THENL
     [FIRST_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `NONE:(A#A)option`)) THEN
      USE_THEN "lnone" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "rzero"
       (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o snd)) THEN
      ANTS_TAC THENL [MRA_MEM_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC TCH_ADD_NONE_RES THEN
      MAP_EVERY EXISTS_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`;
                            `A6:int`; `p:num`; `v:A->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `q:A#A` MP_TAC o
      check (is_exists o concl)) THEN
    SPEC_TAC(`q:A#A`,`q:A#A`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x3:A`; `y3:A`] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `ec_add (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)
             (SOME(x1:A,y1)) (SOME(x2,y2)) IN
      ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "wv" (MP_TAC o SPEC `SOME(x3:A,y3:A)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    USE_THEN "req"
     (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o snd)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MRA_MEM_TAC;
                    DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC TCH_ADD_SOME_RES THEN
    MAP_EVERY EXISTS_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`;
                          `A6:int`; `p:num`; `v:A->bool`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `g:A->A` THEN
    REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
    CONJ_TAC THENL
     [STRIP_TAC THEN USE_THEN "lnone" SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RZERO THEN
      MATCH_MP_TAC TCH_TAME_CARRIER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`;
                   `x:A`; `y:A`] TCH_TORS_UNIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      ZCA_INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
      ZCA_DECOMPOSITION_V) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_div k ((g:A->A) x) (g y) = g(ring_div k x y)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `g:A->A`]
        FIELD_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`; `z:A`;
                   `ring_div k x y:A`] TCH_GAL_RES) THEN
    ASM_SIMP_TAC[RING_DIV]]);;

(* ------------------------------------------------------------------------- *)
(* TCH part 5: the eigenvector. With a = L(P), b = L(Q) and M = rho(g),      *)
(* (a,b) M = chi(g) (a,b) and, by Frobenius, (a^p,b^p) M = chi(g)^p          *)
(* (a^p,b^p); a b^p - b a^p <> 0 (TCH_DELTA), so trace M = chi + chi^p and   *)
(* w = (b,-a) satisfies M w = chi(g)^p w.                                    *)
(* ------------------------------------------------------------------------- *)

let TCH_MATVEC_2 = prove
 (`!(r:B ring) (mm:B^2^2) (w:B^2).
        ring_matrix r mm /\ ring_vector r w
        ==> ring_matrix_vector_mul r mm w =
            lambda i. if i = 1
                      then ring_add r (ring_mul r (mm$1$1) (w$1))
                                      (ring_mul r (mm$1$2) (w$2))
                      else ring_add r (ring_mul r (mm$2$1) (w$1))
                                      (ring_mul r (mm$2$2) (w$2))`,
  REWRITE_TAC[ring_matrix; ring_vector; DIMINDEX_2; FORALL_1_2_2;
              FORALL_1_2] THEN
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MATRIX_VECTOR_MUL_COMPONENT;
           LAMBDA_BETA; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL]);;

let EC_SUPERSINGULAR_TAME_EIGENVECTOR = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p P Q v m z.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        ~((&p:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        (&p:int) divides
          ec_trace(integer_mod_ring p,A1 rem &p,A2 rem &p,A3 rem &p,
                   A4 rem &p,A6 rem &p) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) p /\
        z IN ring_carrier k /\
        ring_pow k z (p EXP 2 - 1) = ring_of_num k p
        ==> ?w:(A->bool)^2.
              ring_vector (quotient_ring (subring_generated k v) m) w /\
              ~(w = lambda i.
                      ring_0(quotient_ring (subring_generated k v) m)) /\
              ((!g. g IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m)
                    ==> ring_matrix_vector_mul
                         (quotient_ring (subring_generated k v) m)
                         (ring_matrix_map
                           (ring_of_int
                             (quotient_ring (subring_generated k v) m))
                           (ec_galois_rep (k,ring_of_int k A1,
                              ring_of_int k A2,ring_of_int k A3,
                              ring_of_int k A4,ring_of_int k A6) p (P,Q) g))
                         w =
                        (lambda i. ring_mul
                                    (quotient_ring (subring_generated k v) m)
                                    (tame_character (k,v,m) z g) (w$i))) \/
               (!g. g IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m)
                    ==> ring_matrix_vector_mul
                         (quotient_ring (subring_generated k v) m)
                         (ring_matrix_map
                           (ring_of_int
                             (quotient_ring (subring_generated k v) m))
                           (ec_galois_rep (k,ring_of_int k A1,
                              ring_of_int k A2,ring_of_int k A3,
                              ring_of_int k A4,ring_of_int k A6) p (P,Q) g))
                         w =
                        (lambda i. ring_mul
                                    (quotient_ring (subring_generated k v) m)
                                    (ring_pow
                                      (quotient_ring (subring_generated k v)
                                        m)
                                      (tame_character (k,v,m) z g) p)
                                    (w$i))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`]
    TCH_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `p:num`; `v:A->bool`; `m:A->bool`; `z:A`]
    TCH_LMAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ll:(A#A)option->A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "lcar") (CONJUNCTS_THEN2 (LABEL_TAC "lzero")
    (CONJUNCTS_THEN2 (LABEL_TAC "ladd") (LABEL_TAC "lgal"))))) THEN
  SUBGOAL_THEN
   `P IN ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p /\
    Q IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                  ring_of_int k A4,ring_of_int k A6) p`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_torsion_basis (k:A ring,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) p (P,Q)` THEN
    SIMP_TAC[ec_torsion_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6) p subgroup_of
    ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
             ring_of_int k A4,ring_of_int k A6)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6)`;
    `quotient_ring (subring_generated k v) (m:A->bool)`;
    `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) p`;
    `ll:(A#A)option->A->bool`; `P:(A#A)option`; `Q:(A#A)option`]
   TCH_LIN_COMB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comb") THEN
  SUBGOAL_THEN
   `~((ll:(A#A)option->A->bool) P =
      ring_0 (quotient_ring (subring_generated k v) m)) /\
    ~(ring_sub (quotient_ring (subring_generated k v) m)
       (ring_mul (quotient_ring (subring_generated k v) m) (ll P)
         (ring_pow (quotient_ring (subring_generated k v) m) (ll Q) p))
       (ring_mul (quotient_ring (subring_generated k v) m) (ll Q)
         (ring_pow (quotient_ring (subring_generated k v) m) (ll P) p)) =
      ring_0 (quotient_ring (subring_generated k v) m))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC TCH_DELTA THEN
    MAP_EVERY EXISTS_TAC
     [`ec_group(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6)`;
      `ec_tors (k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`] EC_GROUP_CURVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th);
                                     CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
    CONJ_TAC THENL [USE_THEN "lzero" MATCH_ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`] GRB_TORSION_BASIS_INJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o last o CONJUNCTS);
    REMOVE_THEN "lzero" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `(ll:(A#A)option->A->bool) P IN
    ring_carrier(quotient_ring (subring_generated k v) m) /\
    (ll:(A#A)option->A->bool) Q IN
    ring_carrier(quotient_ring (subring_generated k v) m)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN USE_THEN "lcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_vector (quotient_ring (subring_generated k v) m)
     ((lambda i. if i = 1 then (ll:(A#A)option->A->bool) Q
                 else ring_neg (quotient_ring (subring_generated k v) m)
                       (ll P)):(A->bool)^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  EXISTS_TAC
   `(lambda i. if i = 1 then (ll:(A#A)option->A->bool) Q
               else ring_neg (quotient_ring (subring_generated k v) m)
                     (ll P)):(A->bool)^2` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0];
    DISJ2_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `g:A->A`]
    ZCA_DECOMPOSITION_V) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p
        ==> ec_map (g:A->A) R IN
            ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                     ring_of_int k A4,ring_of_int k A6) p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `g:A->A`] EC_GALOIS_GROUP_EC_MAP) THEN
    MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`] GXB_QBAR_CURVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[I_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tame_character (k:A ring,v,m) z (g:A->A) IN
    ring_carrier(quotient_ring (subring_generated k v) m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TCH_TAME_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p
        ==> ring_add (quotient_ring (subring_generated k v) m)
             (ring_mul (quotient_ring (subring_generated k v) m)
               ((ll:(A#A)option->A->bool) P)
               (ring_of_num (quotient_ring (subring_generated k v) m)
                 (FST(ec_torsion_coords
                       (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                       p (P,Q) (ec_map (g:A->A) R)))))
             (ring_mul (quotient_ring (subring_generated k v) m) (ll Q)
               (ring_of_num (quotient_ring (subring_generated k v) m)
                 (SND(ec_torsion_coords
                       (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
                       p (P,Q) (ec_map g R))))) =
            ring_mul (quotient_ring (subring_generated k v) m)
              (tame_character (k,v,m) z g) (ll R)`
  (LABEL_TAC "eig") THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`; `ec_map (g:A->A) R`]
      EC_TORSION_COORDS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `ll:(A#A)option->A->bool` o
      CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "comb" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "lgal" (MP_TAC o SPECL [`g:A->A`; `R:(A#A)option`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  USE_THEN "eig" (MP_TAC o SPEC `P:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "eig" (MP_TAC o SPEC `Q:(A#A)option`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`quotient_ring (subring_generated k v) (m:A->bool)`; rand(rator(lhand w));
    `(lambda i. if i = 1 then (ll:(A#A)option->A->bool) Q
                else ring_neg (quotient_ring (subring_generated k v) m)
                      (ll P)):(A->bool)^2`] TCH_MATVEC_2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[ring_matrix; RING_MATRIX_MAP_COMPONENT; RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MATRIX_MAP_COMPONENT] THEN
  REWRITE_TAC[ec_galois_rep; RING_MAT2_COMPONENT; RING_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC TCH_FROB_EIGEN THEN ASM_REWRITE_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecoddtame_iface;;
type_invention_error := ellport_ecoddtame_tie;;
