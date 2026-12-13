(* ========================================================================= *)
(* Modularity lifting at p: THE SPLIT AT p. Statements on a prime p that     *)
(* divides the level of a newform exactly once, resp. at which an elliptic   *)
(* curve has multiplicative reduction.                                       *)
(*                                                                           *)
(*   ML_NEWFORM_MULT_LINE            p exactly divides the level M: every    *)
(*      rho over O with the traces of f, residually absolutely irreducible,  *)
(*      has at the place (v,m) a line stable under the decomposition group,  *)
(*      with inertia trivial on the quotient and every Frobenius element     *)
(*      acting on the quotient by ep = a_p(f) = 1 or -1 (p odd).             *)
(*   ML_NEWFORM_MULT_LINE_RESIDUAL   the same for every residual             *)
(*      representation over the residue field of O (p odd).                  *)
(*   ML_NEWFORM_STRICT_ORDINARY_AT   such a rho with cyclotomic determinant  *)
(*      is strictly ordinary at p (p odd).                                   *)
(*   ML_ATP_SPLIT_STRICT   (the strict branch over a Hecke ring) Tr a local  *)
(*      ring whose maximal ideal mT contains exactly the integers divisible  *)
(*      by the odd prime p, rT an adic representation over Tr with           *)
(*      cyclotomic determinant, and finitely many jointly injective points   *)
(*      chi i : Tr -> R i into complete discrete valuation rings of          *)
(*      characteristic 0 with finite residue fields, each chi i o rT         *)
(*      residually absolutely irreducible and carrying the Frobenius traces  *)
(*      and determinants of a normalized newform of weight 2 whose level is  *)
(*      divisible by p exactly once ("every point is new at p"). Then rT is  *)
(*      strictly ordinary at p (galois_rep_strict_ordinary_at). Nothing is   *)
(*      asked of the residual representation at p.                           *)
(*   ML_ATP_END_MULT       (the level of the form found) E an integral       *)
(*      Weierstrass model with multiplicative reduction at the odd prime p,  *)
(*      rho the base change of the Tate module T_p(E) along a homomorphism   *)
(*      Z_p -> O into a complete discrete valuation ring, residually         *)
(*      absolutely irreducible. Then no normalized newform f of a level      *)
(*      prime to p has a_q(f) = a_q(E) at the primes q outside a finite set  *)
(*      Sp (which contains p, the primes of the level and the bad primes of  *)
(*      E): the statement ends in F. ML_ATP_END_MULT_DIVIDES is the same     *)
(*      statement with the conclusion "p divides the level".                 *)
(*                                                                           *)
(* The first four rest on the theorem on the ordinary line of a newform at   *)
(* an odd prime that divides the level once, MG_G3_ODD_SELF of               *)
(* FLT/mg_ip_g3line.ml (a representation over a finite extension of O,       *)
(* on the type of O, with the Frobenius traces of the newform and the        *)
(* line). ML_NEWFORM_MULT_LINE and                                           *)
(* ML_NEWFORM_MULT_LINE_RESIDUAL read its text; the other two follow from    *)
(* the first.                                                                *)
(* ML_ATP_END_MULT, ML_ATP_END_MULT_DIVIDES and the lemma                    *)
(* MLSP_NEWFORM_GOOD_SCALAR_SQ_NE_1 use the theorem MG_PA_G4 of              *)
(* FLT/mg_pa_g4.ml (the Frobenius scalar al of an unramified                 *)
(* quotient at a prime p not dividing the level is a root of                 *)
(* X^2 - a_p X + p).                                                         *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(*  (1) ML_ATP_SPLIT_STRICT. At each point the base change chi i o rT is     *)
(*      adic with cyclotomic determinant (the base change theorems of        *)
(*      FLT/galrep.ml), so it is strictly ordinary at p by                   *)
(*      ML_NEWFORM_STRICT_ORDINARY_AT. The gluing                            *)
(*      GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC (FLT/                *)
(*      strictpoints.ml) then gives the statement over Tr; its side          *)
(*      conditions hold for an algebraic closure k of Q                      *)
(*      (MLSP_STRICT_ORDINARY_AT_POINTS): k has roots of unity of every      *)
(*      order p^e, and at every place over p some inertia element raises     *)
(*      the p-th roots of unity to a power a with a <> 1 modulo p            *)
(*      (MLSP_INERTIA_CYCLOTOMIC_EXPONENT, p odd).                           *)
(*  (2) ML_ATP_END_MULT. At a place (v,m) over p the Tate module has a line  *)
(*      stable under the decomposition group on whose quotient that group    *)
(*      acts by a character psi with values 1, -1 that is trivial on         *)
(*      inertia (EC_TATE_REP_LINE_MULTIPLICATIVE of FLT/                     *)
(*      ml_p_ectate.ml). So inertia acts trivially on the quotient and       *)
(*      every Frobenius element acts on it by one sign e                     *)
(*      (MLSP_TATE_LINE_MULTIPLICATIVE); the line and the sign pass to O     *)
(*      (MLSP_TATE_LINE_MULTIPLICATIVE_BASE_CHANGE). The base change is      *)
(*      adic, and a Frobenius element at a good prime q <> p has trace       *)
(*      a_q(E) and determinant q (MLSP_TATE_REP_FROBENIUS_BASE_CHANGE). The  *)
(*      form side is MLSP_NEWFORM_GOOD_SCALAR_SQ_NE_1 (with MG_PA_G4):       *)
(*      for EVERY representation with the traces of a newform f of a level   *)
(*      prime to p, the scalar al by which the Frobenius elements act on     *)
(*      the unramified quotient of a line at p has al^2 <> 1, since MG_PA_G4 *)
(*      gives al^2 - a_p(f) al + p = 0 and al^2 = 1 would give               *)
(*      a_p(f)^2 = (p + 1)^2, against MLPT_NEWFORM_AP_SQ of                  *)
(*      FLT/ml_p_points.ml (the bound |a_p(f)| < p + 1). The sign e          *)
(*      has e^2 = 1.                                                         *)
(*  (3) ML_NEWFORM_MULT_LINE: the representation over b that the theorem on  *)
(*      the ordinary line gives and the base change of rho are conjugate     *)
(*      over b (equal characteristic polynomials at the Frobenius elements,  *)
(*      absolute irreducibility); the line is transported and descends to O  *)
(*      (MLPT_LINE_CONJUGATE, MLPT_LINE_VALUATION_DESCENT of FLT/            *)
(*      ml_p_points.ml), an inertia element with rho(s) <> 1 coming from the *)
(*      cyclotomic determinant (GALOIS_REP_DET_CYCLOTOMIC_INERTIA_NE_1,      *)
(*      every prime p; p is odd because the theorem on the ordinary line is  *)
(*      for odd primes only). RESIDUAL: the same over the residue fields,    *)
(*      kf inside b / jb. STRICT_ORDINARY_AT: every element of the           *)
(*      decomposition group acts on the quotient by a scalar z with z^2 = 1  *)
(*      (MLPT_QUOTIENT_SCALAR_SQUARE of FLT/ml_p_points.ml), and             *)
(*      det = (line scalar) (quotient scalar).                               *)
(*                                                                           *)
(* Needs lines, with the reason for each. The first line brings every file   *)
(* but the last line's; the numeral priorities in front of the last line are *)
(* those under which its file is read.                                       *)
(*   FLT/mg_ip_g3line.ml: MG_G3_ODD_SELF (the first line: its files are      *)
(*      read as in a fresh load of it);                                      *)
(*   FLT/ml_inputs.ml: nothing (it stands for the order in                   *)
(*      which the files are read);                                           *)
(*   FLT/ml_p_points.ml: MLPT_LINE_CONJUGATE,                                *)
(*      MLPT_LINE_VALUATION_DESCENT, MLPT_QUOTIENT_SCALAR_SQUARE,            *)
(*      MLPT_LINE_MAP, MLPT_FROBENIUS_SCALAR_ALL, MLPT_NEWFORM_AP_SQ,        *)
(*      MLPT_UNIT_ROOT_SQ                                                    *)
(*      (its closure has FLT/strictpoints.ml, FLT/galrep.ml,                 *)
(*      FLT/mf_newforms.ml, FLT/qbarclosure.ml);                             *)
(*   FLT/ml_p_ectate.ml: EC_TATE_REP_LINE_MULTIPLICATIVE (its closure        *)
(*      has Elliptic/ecgalcond.ml: the Tate module, its Frobenius traces).   *)
(*                                                                           *)
(* The first section holds the general lemmas. No new constant. The file     *)
(* pins the numeral priorities after its needs lines and restores the        *)
(* interface at its end.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 14 theorems of this file are kept.   *)

let ml_p_split_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_g3line.ml";;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
type_invention_error := false;;
needs "FLT/ml_p_points.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/ml_p_ectate.ml";;

type_invention_error := true;;
let ml_p_split_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Inertia at an odd prime moves the p-th roots of unity: at every place of  *)
(* an algebraic closure k of Q over an odd prime p some element of the       *)
(* inertia group raises the p-th roots of unity to a power a with            *)
(* a <> 1 modulo p. (QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT of FLT/          *)
(* galrep.ml with the cyclotomic character of k as the exponent function.)   *)
(* ------------------------------------------------------------------------- *)

let MLSP_INERTIA_CYCLOTOMIC_EXPONENT = prove
 (`!(k:A ring) p v m.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        valuation_lies_over k (v,m) p
        ==> ?s a. s IN group_carrier
                        (inertia_group(subfield_generated k {},k) I
                           (subring_generated k v) m) /\
                  (!x. x IN ring_carrier k /\ ring_pow k x p = ring_1 k
                       ==> s x = ring_pow k x a) /\
                  ~((a == 1) (mod p))`,
  REWRITE_TAC[qbar_setting] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`]
    ALGEBRAIC_CLOSURE_CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `\f:A->A. num_of_int(cyclotomic_character k p f)`]
    QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:A->A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`g0:A->A`; `num_of_int(cyclotomic_character (k:A ring) p g0)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(g0:A->A) IN group_carrier
      (inertia_group (subfield_generated k {},k) I
         (subring_generated k v) m)` THEN
  REWRITE_TAC[inertia_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The gluing of strict ordinarity over an algebraic closure k of Q: a       *)
(* representation over a local ring Tr with cyclotomic determinant whose     *)
(* points into local noetherian rings are jointly injective and strictly     *)
(* ordinary at the odd prime p is strictly ordinary at p. This is            *)
(* GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC of FLT/                   *)
(* strictpoints.ml with its two side conditions discharged for such a k:     *)
(* roots of unity of every order p^e, and the inertia element above.         *)
(* ------------------------------------------------------------------------- *)

let MLSP_STRICT_ORDINARY_AT_POINTS = prove
 (`!(k:A ring) (Tr:E ring) mT (R:num->X ring) (J:num->X->bool)
    (chi:num->E->X) n (rT:(A->A)->E^2^2) p.
        qbar_setting k /\ prime p /\ ~(p = 2) /\
        local_ring Tr /\ maximal_ideal Tr mT /\
        (!d. ring_of_num Tr d IN mT <=> p divides d) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group Tr) rT /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I Tr mT rT p /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        (!i. i < n
             ==> ring_homomorphism(Tr,R i) (chi i) /\
                 local_ring (R i) /\ noetherian_ring (R i) /\
                 proper_ideal (R i) (J i) /\
                 galois_rep_strict_ordinary_at (subfield_generated k {},k) I
                   (R i) (J i) (\sg. ring_matrix_map (chi i) (rT sg)) p)
        ==> galois_rep_strict_ordinary_at (subfield_generated k {},k) I
              Tr mT rT p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC THEN
  MAP_EVERY EXISTS_TAC
   [`R:num->X ring`; `J:num->X->bool`; `chi:num->E->X`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `e:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `p EXP e`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
    MATCH_MP_TAC MLSP_INERTIA_CYCLOTOMIC_EXPONENT THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE LINE AT A PRIME THAT DIVIDES THE LEVEL EXACTLY ONCE, FOR EVERY        *)
(* REPRESENTATION OF THE NEWFORM.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ML_NEWFORM_MULT_LINE: p divides the level M exactly once. MG_G3_ODD_SELF  *)
(* gives a DVR b over O (hh : O -> b injective, unit reflecting) and rb over *)
(* b with the traces of f and a line at (v,m) on whose quotient the          *)
(* Frobenius elements act by eb = 1 or -1 = a_p(f). The base change of rho   *)
(* to b is residually absolutely irreducible and has the characteristic      *)
(* polynomials of rb at the Frobenius elements outside Sp and M, so it is    *)
(* conjugate to rb; the line is transported (MLPT_LINE_CONJUGATE) and        *)
(* descends to O (MLPT_LINE_VALUATION_DESCENT), an inertia element with      *)
(* rho(s) <> 1 coming from the cyclotomic determinant. The prime p is odd:   *)
(* the theorem is for odd primes only (it is the one step that uses it).     *)
(* ------------------------------------------------------------------------- *)

let ML_NEWFORM_MULT_LINE = prove
 (
`!(k:A ring) M (f:complex->complex) p Sp (O:B ring) j (iota:complex->B) v m
    (rho:(A->A)->B^2^2).
   qbar_setting k /\ ~(M = 0) /\ newform M 2 f /\ qcoefficient (&1) f 1 =
     Cx(&1) /\ prime p /\ FINITE Sp /\ p IN Sp /\ (!q. prime q /\ q
     divides M ==> q IN Sp) /\ DVR O /\ maximal_ideal O j /\
     adically_complete O j /\ FINITE(ring_carrier(quotient_ring O j)) /\
     ring_char O = 0 /\ ring_of_num O p IN j /\ ring_homomorphism
     (subring_generated complex_ring {qcoefficient (&1) f q | prime q /\ ~(q
     divides M) /\ ~(q IN Sp DIFF {p})},O) iota /\ ~(p = 2) /\ p divides
     M /\ ~(p EXP 2 divides M) /\ valuation_lies_over k (v,m) p /\
     galois_rep_adic (subfield_generated k {},k) I O j rho /\
     galois_rep_absolutely_irreducible (subfield_generated k {},k) I
     (quotient_ring O j) (\sg. ring_matrix_map (ring_coset O j) (rho
     sg)) /\ (!q v' m' sg. prime q /\ ~(q divides M) /\ ~(q IN Sp) /\
     valuation_lies_over k (v',m') q /\ is_frobenius_at
     (subfield_generated k {},k) I (v',m') q sg ==> ring_matrix_trace O
     (rho sg) = iota(qcoefficient (&1) f q) /\ ring_matrix_det O (rho sg) =
     ring_of_num O q)
   ==> ?(P:B^2^2) ep.
         ((qcoefficient (&1) f p = Cx(&1) /\ ep = ring_1 O) \/
          (qcoefficient (&1) f p = --Cx(&1) /\ ep = ring_neg O (ring_1 O))) /\
         ring_matrix O P /\ ring_unit O (ring_matrix_det O P) /\
         (!sg. sg IN
           group_carrier(decomposition_group(subfield_generated k
           {},k) I (m INTER ring_carrier(ring_of_integers k))) ==>
           ring_matrix_vector_mul O (rho sg) (lambda i. P$i$1) IN
           ring_vector_line O (lambda i. P$i$1)) /\
         (!sg x. sg IN
           group_carrier(inertia_group(subfield_generated k {},k)
           I (subring_generated k v) m) /\ ring_vector O x ==>
           ((lambda i. ring_sub O (ring_matrix_vector_mul O (rho
           sg) x$i) (x$i)):B^2) IN ring_vector_line O (lambda i.
           P$i$1)) /\
         (!sg x. is_frobenius_at (subfield_generated k {},k) I
           (v,m) p sg /\ ring_vector O x ==> ((lambda i. ring_sub
           O (ring_matrix_vector_mul O (rho sg) x$i) (ring_mul O
           (ep) (x$i))):B^2) IN ring_vector_line O (lambda i.
           P$i$1))`
 ,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "trO" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  (* 1 the representation rb over b with its line (MG_G3_ODD_SELF) *)
  MP_TAC(ISPECL [`k:A ring`; `O:B ring`] MG_G3_ODD_SELF) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`M:num`; `f:complex->complex`; `p:num`; `Sp:num->bool`;
    `j:B->bool`; `iota:complex->B`; `v:A->bool`; `m:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B ring` (X_CHOOSE_THEN `hh:B->B`
   (X_CHOOSE_THEN `jb:B->bool` (X_CHOOSE_THEN `rb:(A->A)->B^2^2`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "trb" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `rb:(A->A)->B^2^2`)) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Pb:B^2^2` (X_CHOOSE_THEN `eb:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "sign") STRIP_ASSUME_TAC)) o
   check (is_exists o concl)) THEN
  (* 2 the sign e0 over O with hh e0 = eb *)
  SUBGOAL_THEN
   `?e0. e0 IN ring_carrier O /\ (hh:B->B) e0 = eb /\
         ((qcoefficient (&1) f p = Cx(&1) /\ e0 = ring_1 O) \/
          (qcoefficient (&1) f p = --Cx(&1) /\ e0 = ring_neg O (ring_1 O)))`
  (X_CHOOSE_THEN `e0:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "signO")))) THENL
   [USE_THEN "sign" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_1 O:B` THEN
      ASM_REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
        `ring_homomorphism(O,b) (hh:B->B)`)];
      EXISTS_TAC `ring_neg O (ring_1 O):B` THEN
      ASM_SIMP_TAC[RING_NEG; RING_1;
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(O,b) (hh:B->B)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(O,b) (hh:B->B)`)]];
    ALL_TAC] THEN
  (* 3 ring facts *)
  SUBGOAL_THEN
   `PID (O:B ring) /\ local_ring O /\ PID (b:B ring) /\ local_ring b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN MP_TAC(ASSUME `DVR (b:B ring)`) THEN
    REWRITE_TAC[DVR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `noetherian_ring (O:B ring) /\ integral_domain O /\ valuation_ring O /\
    noetherian_ring (b:B ring) /\ integral_domain b /\
    ring_ideal O j /\ proper_ideal O j /\ ring_ideal b jb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRAL_DOMAIN;
                 DVR_IMP_VALUATION_RING; MAXIMAL_IMP_RING_IDEAL;
                 MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(hh:B->B) e0 IN ring_carrier b` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 4 the homomorphisms *)
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (O:B ring)) (rho:(A->A)->B^2^2) /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (b:B ring)) (rb:(A->A)->B^2^2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `galois_rep_adic (subfield_generated k {},k) (I:A->A) (O:B ring) j
          (rho:(A->A)->B^2^2)`;
      UNDISCH_TAC
       `galois_rep_adic (subfield_generated k {},k) (I:A->A) (b:B ring) jb
          (rb:(A->A)->B^2^2)`] THEN
    SIMP_TAC[galois_rep_adic];
    ALL_TAC] THEN
  (* 5 hh maps j into jb; the base change of rho to b is adic *)
  SUBGOAL_THEN `IMAGE (hh:B->B) j SUBSET jb` ASSUME_TAC THENL
   [MATCH_MP_TAC MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL THEN
    MAP_EVERY EXISTS_TAC [`O:B ring`; `b:B ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_adic (subfield_generated k {},k) (I:A->A) (b:B ring) jb
      (\s. ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`O:B ring`; `j:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [galois_rep_adic])
  THEN
  (* 6 the residual representation of the base change is absolutely
       irreducible: it is the base change along O/j -> b/jb *)
  MP_TAC(ISPECL [`O:B ring`; `b:B ring`; `hh:B->B`; `j:B->bool`;
                 `jb:B->bool`] QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `qm:(B->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (quotient_ring (O:B ring) j) /\ field (quotient_ring (b:B ring) jb)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (quotient_ring (O:B ring) j))
     (\s. ring_matrix_map (ring_coset O j) ((rho:(A->A)->B^2^2) s)) /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) (I:A->A),
      general_linear_group (quotient_ring (b:B ring) jb))
     (\s. ring_matrix_map (ring_coset b jb)
            (ring_matrix_map (hh:B->B) (rho s)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`;
        `O:B ring`; `j:B->bool`; `rho:(A->A)->B^2^2`]
       GALOIS_REP_ADIC_RESIDUAL));
      MP_TAC(BETA_RULE(ISPECL
       [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`;
        `b:B ring`; `jb:B->bool`;
        `\s:A->A. ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s)`]
       GALOIS_REP_ADIC_RESIDUAL))] THEN
    ASM_SIMP_TAC[residual_galois_rep];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated k {},k) (I:A->A)
      (quotient_ring (b:B ring) jb)
      (\s. ring_matrix_map (ring_coset b jb)
             (ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_EQUIV THEN
    EXISTS_TAC
     `\s:A->A. ring_matrix_map (qm:(B->bool)->(B->bool))
            (ring_matrix_map (ring_coset (O:B ring) j)
              ((rho:(A->A)->B^2^2) s))` THEN
    SUBGOAL_THEN
     `group_homomorphism
       (galois_group(subfield_generated k {},k) (I:A->A),
        general_linear_group (quotient_ring (b:B ring) jb))
       (\s. ring_matrix_map (qm:(B->bool)->(B->bool))
              (ring_matrix_map (ring_coset (O:B ring) j)
                ((rho:(A->A)->B^2^2) s)))`
    ASSUME_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`galois_group(subfield_generated k {},k) (I:A->A)`;
        `quotient_ring (O:B ring) j`; `quotient_ring (b:B ring) jb`;
        `qm:(B->bool)->(B->bool)`;
        `\s:A->A. ring_matrix_map (ring_coset (O:B ring) j)
               ((rho:(A->A)->B^2^2) s)`]
       GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GALOIS_REP_EQUIV_OF_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `ring_matrix (O:B ring) ((rho:(A->A)->B^2^2) s)`
      MP_TAC THENL
       [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
        EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
      REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i1:num` THEN STRIP_TAC THEN
      REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i2:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; o_THM];
      MP_TAC(BETA_RULE(ISPECL
       [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`;
        `quotient_ring (O:B ring) j`; `quotient_ring (b:B ring) jb`;
        `qm:(B->bool)->(B->bool)`;
        `\s:A->A. ring_matrix_map (ring_coset (O:B ring) j)
               ((rho:(A->A)->B^2^2) s)`]
       GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE)) THEN
      ASM_SIMP_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  (* 7 rb and the base change of rho are conjugate over b *)
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated k {},k) (I:A->A) (b:B ring)
      (rb:(A->A)->B^2^2)
      (\s. ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s))`
  MP_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_SYM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND THEN
    MAP_EVERY EXISTS_TAC
     [`jb:B->bool`; `(Sp:num->bool) UNION {q | q divides M}`] THEN
    BETA_TAC THEN ASM_REWRITE_TAC[FINITE_UNION] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`]
        MLPT_GALOIS_SUBSETS) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (O:B ring) ((rho:(A->A)->B^2^2) t) /\
      ring_matrix (b:B ring) ((rb:(A->A)->B^2^2) t)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_CHARPOLY_EQ_2 o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `O:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`O:B ring`; `b:B ring`; `hh:B->B`;
                   `(rho:(A->A)->B^2^2) t`] RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`O:B ring`; `b:B ring`; `hh:B->B`;
                   `(rho:(A->A)->B^2^2) t`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    USE_THEN "trO" (MP_TAC o SPECL
     [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
      `ring_homomorphism(O,b) (hh:B->B)`)];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_equiv] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cj"))) THEN
  (* 8 the line of rb transported to the base change of rho *)
  MP_TAC(BETA_RULE(ISPECL
   [`b:B ring`; `c:B^2^2`; `rb:(A->A)->B^2^2`;
    `\s:A->A. ring_matrix_map (hh:B->B) ((rho:(A->A)->B^2^2) s)`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) p s}`;
    `(hh:B->B) e0`; `Pb:B^2^2`] MLPT_LINE_CONJUGATE)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `rb:(A->A)->B^2^2`;
                   `v:A->bool`; `m:A->bool`; `p:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "cj" (MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "cj" (K ALL_TAC) THEN STRIP_TAC] THEN
  (* 9 an inertia element s0 with rho(s0) <> 1 *)
  MP_TAC(ISPECL [`k:A ring`; `O:B ring`; `j:B->bool`; `rho:(A->A)->B^2^2`;
                 `p:num`; `Sp:num->bool`; `M:num`] MLPT_DET_CYCLOTOMIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN
    USE_THEN "trO" (MP_TAC o SPECL
     [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `O:B ring`; `j:B->bool`; `rho:(A->A)->B^2^2`;
                 `p:num`; `v:A->bool`; `m:A->bool`]
    GALOIS_REP_DET_CYCLOTOMIC_INERTIA_NE_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; RING_OF_NUM_EQ_0;
                 DIVIDES_ZERO; PRIME_IMP_NZ];
    DISCH_THEN(X_CHOOSE_THEN `s0:A->A` STRIP_ASSUME_TAC)] THEN
  (* 10 the descent to O *)
  MP_TAC(BETA_RULE(ISPECL
   [`O:B ring`; `b:B ring`; `hh:B->B`; `rho:(A->A)->B^2^2`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) p s}`;
    `s0:A->A`; `e0:B`; `ring_matrix_mul (b:B ring) (c:B^2^2) (Pb:B^2^2)`]
   MLPT_LINE_VALUATION_DESCENT)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `O:B ring`; `rho:(A->A)->B^2^2`;
                   `v:A->bool`; `m:A->bool`; `p:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:B^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P0:B^2^2`; `e0:B`] THEN
  USE_THEN "signO" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ML_NEWFORM_STRICT_ORDINARY_AT (r1's G3S). At each place over p the line   *)
(* of ML_NEWFORM_MULT_LINE; for s in the decomposition group the quotient    *)
(* scalar z has z^2 = 1 (MLPT_QUOTIENT_SCALAR_SQUARE: a Frobenius element    *)
(* acts by ep = 1 or -1), the line scalar x has x z = det rho(s), and the    *)
(* determinant is cyclotomic: x - c z = z (x z - c) lies in (p^n).           *)
(* ------------------------------------------------------------------------- *)

let MLPT_RING_NEG1_SQ = RING_RULE
 `!r:A ring.
      ring_mul r (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)) = ring_1 r`;;

let MLPT_RING_STRICT_ID = RING_RULE
 `!r x z c:A.
      x IN ring_carrier r /\ z IN ring_carrier r /\ c IN ring_carrier r /\
      ring_mul r z z = ring_1 r
      ==> ring_sub r x (ring_mul r c z) =
          ring_mul r z (ring_sub r (ring_mul r x z) c)`;;

let ML_NEWFORM_STRICT_ORDINARY_AT = prove
 (
`!(k:A ring) M (f:complex->complex) p Sp (O:B ring) j (iota:complex->B)
    (rho:(A->A)->B^2^2).
   qbar_setting k /\ ~(M = 0) /\ newform M 2 f /\ qcoefficient (&1) f 1 =
     Cx(&1) /\ prime p /\ FINITE Sp /\ p IN Sp /\ (!q. prime q /\ q
     divides M ==> q IN Sp) /\ DVR O /\ maximal_ideal O j /\
     adically_complete O j /\ FINITE(ring_carrier(quotient_ring O j)) /\
     ring_char O = 0 /\ ring_of_num O p IN j /\ ring_homomorphism
     (subring_generated complex_ring {qcoefficient (&1) f q | prime q /\ ~(q
     divides M) /\ ~(q IN Sp DIFF {p})},O) iota /\ ~(p = 2) /\ p divides
     M /\ ~(p EXP 2 divides M) /\ galois_rep_adic (subfield_generated k
     {},k) I O j rho /\ galois_rep_absolutely_irreducible
     (subfield_generated k {},k) I (quotient_ring O j) (\sg.
     ring_matrix_map (ring_coset O j) (rho sg)) /\ (!q v' m' sg. prime q
     /\ ~(q divides M) /\ ~(q IN Sp) /\ valuation_lies_over k (v',m') q
     /\ is_frobenius_at (subfield_generated k {},k) I (v',m') q sg ==>
     ring_matrix_trace O (rho sg) = iota(qcoefficient (&1) f q) /\
     ring_matrix_det O (rho sg) = ring_of_num O q) /\
   galois_rep_det_cyclotomic (subfield_generated k {},k) I O j rho p
   ==> galois_rep_strict_ordinary_at (subfield_generated k {},k) I O j rho p`
 ,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  SUBGOAL_THEN
   `local_ring (O:B ring) /\ noetherian_ring O /\ proper_ideal O j`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN REWRITE_TAC[DVR] THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_strict_ordinary_at] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`] THEN DISCH_TAC THEN
  (* the line at (v,m) and a Frobenius element *)
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `f:complex->complex`; `p:num`; `Sp:num->bool`;
    `O:B ring`; `j:B->bool`; `iota:complex->B`; `v:A->bool`; `m:A->bool`;
    `rho:(A->A)->B^2^2`] ML_NEWFORM_MULT_LINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B^2^2` (X_CHOOSE_THEN `ep:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dh")
       (CONJUNCTS_THEN2 (LABEL_TAC "ih") (LABEL_TAC "fh")))))))) THEN
  SUBGOAL_THEN `ep IN ring_carrier O /\ ring_mul O ep ep = ring_1 O:B`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2) o
      check (is_disj o concl)) THEN
    SIMP_TAC[RING_1; RING_NEG; RING_MUL_LID; MLPT_RING_NEG1_SQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `f0:A->A`)] THEN
  EXISTS_TAC `P:B^2^2` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(s:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      MLPT_GALOIS_SUBSETS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix O ((rho:(A->A)->B^2^2) s) /\
    ring_unit O (ring_matrix_det O (rho s))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(rho:(A->A)->B^2^2) s IN group_carrier(general_linear_group O)`
    MP_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism
         (galois_group(subfield_generated k {},k) (I:A->A),
          general_linear_group (O:B ring)) (rho:(A->A)->B^2^2)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  (* the quotient scalar z0 of s, and z0^2 = 1 *)
  MP_TAC(ISPECL [`O:B ring`; `P:B^2^2`; `(rho:(A->A)->B^2^2) s`]
    RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "dh" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `O:B ring`; `j:B->bool`; `rho:(A->A)->B^2^2`; `p:num`;
    `v:A->bool`; `m:A->bool`; `P:B^2^2`; `f0:A->A`; `ep:B`]
   MLPT_QUOTIENT_SCALAR_SQUARE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B^2` THEN DISCH_TAC THEN
    USE_THEN "fh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:A->A`; `z0:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the line scalar x0 of s, and det rho(s) = x0 z0 *)
  SUBGOAL_THEN
   `?x0. x0 IN ring_carrier O /\
         ring_matrix_vector_mul O ((rho:(A->A)->B^2^2) s)
           (lambda i. (P:B^2^2)$i$1) =
         (lambda i. ring_mul O x0 (P$i$1))`
  (X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THENL
   [USE_THEN "dh" (MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ring_vector_line; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det O ((rho:(A->A)->B^2^2) s) = ring_mul O x0 z0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_DET_2_EIGEN_QUOTIENT THEN
    EXISTS_TAC `P:B^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x0:B`; `z0:B`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `c:num`] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `galois_rep_det_cyclotomic (subfield_generated k {},k) (I:A->A)
      (O:B ring) j (rho:(A->A)->B^2^2) p` THEN
  REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `s:A->A`; `c:num`] o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub O x0 (ring_mul O (ring_of_num O c) z0):B =
    ring_mul O z0 (ring_sub O (ring_mul O x0 z0) (ring_of_num O c))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MLPT_RING_STRICT_ID THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* ML_NEWFORM_MULT_LINE_RESIDUAL: the residual form of ML_NEWFORM_MULT_LINE. *)
(* MG_G3_ODD_SELF gives rb over a DVR b over O with its                      *)
(* line; modulo the maximal ideal jb of b this is a line for rb mod jb       *)
(* (MLPT_LINE_MAP). The residue field kf of O embeds into b/jb by em         *)
(* (MLPT_RESIDUE_MAP_EMBEDDING), and em o rbar is conjugate to rb mod jb:    *)
(* both are residual representations with the same characteristic            *)
(* polynomials at the Frobenius elements, the first absolutely irreducible.  *)
(* The line goes over to em o rbar (MLPT_LINE_CONJUGATE) and descends to     *)
(* kf (MLPT_LINE_VALUATION_DESCENT; a field is a valuation ring), because    *)
(* some inertia element acts nontrivially: the determinant of rb is the      *)
(* cyclotomic character and p is odd.                                        *)
(* ------------------------------------------------------------------------- *)

let ML_NEWFORM_MULT_LINE_RESIDUAL = prove
 (
`!(k:A ring) M (f:complex->complex) p Sp (O:B ring) j (iota:complex->B)
    (kf:K ring) pl v m (rbar:(A->A)->K^2^2).
   qbar_setting k /\ ~(M = 0) /\ newform M 2 f /\ qcoefficient (&1) f 1 =
     Cx(&1) /\ prime p /\ FINITE Sp /\ p IN Sp /\ (!q. prime q /\ q
     divides M ==> q IN Sp) /\ DVR O /\ maximal_ideal O j /\
     adically_complete O j /\ FINITE(ring_carrier(quotient_ring O j)) /\
     ring_char O = 0 /\ ring_of_num O p IN j /\ ring_homomorphism
     (subring_generated complex_ring {qcoefficient (&1) f q | prime q /\ ~(q
     divides M) /\ ~(q IN Sp DIFF {p})},O) iota /\ ~(p = 2) /\ p divides
     M /\ ~(p EXP 2 divides M) /\ valuation_lies_over k (v,m) p /\
   residue_map (O,kf) pl /\ residual_galois_rep (subfield_generated k
     {},k) I kf rbar /\
   galois_rep_absolutely_irreducible (subfield_generated k {},k) I kf rbar /\
   (!q v' m' sg. prime q /\ ~(q divides M) /\ ~(q IN Sp) /\
                 valuation_lies_over k (v',m') q /\
                 is_frobenius_at (subfield_generated k {},k) I (v',m') q sg
                 ==> ring_matrix_trace kf (rbar sg) =
                   pl(iota(qcoefficient (&1) f q)) /\
                     ring_matrix_det kf (rbar sg) = ring_of_num kf q)
   ==> ?(P:K^2^2) ep.
         ((qcoefficient (&1) f p = Cx(&1) /\ ep = ring_1 kf) \/
          (qcoefficient (&1) f p = --Cx(&1) /\ ep = ring_neg kf (ring_1 kf)))
              /\
         ring_matrix kf P /\ ring_unit kf (ring_matrix_det kf P) /\
         (!sg. sg IN
           group_carrier(decomposition_group(subfield_generated k
           {},k) I (m INTER ring_carrier(ring_of_integers k))) ==>
           ring_matrix_vector_mul kf (rbar sg) (lambda i. P$i$1)
           IN ring_vector_line kf (lambda i. P$i$1)) /\
         (!sg x. sg IN
           group_carrier(inertia_group(subfield_generated k {},k)
           I (subring_generated k v) m) /\ ring_vector kf x ==>
           ((lambda i. ring_sub kf (ring_matrix_vector_mul kf
           (rbar sg) x$i) (x$i)):K^2) IN ring_vector_line kf
           (lambda i. P$i$1)) /\
         (!sg x. is_frobenius_at (subfield_generated k {},k) I
           (v,m) p sg /\ ring_vector kf x ==> ((lambda i. ring_sub
           kf (ring_matrix_vector_mul kf (rbar sg) x$i) (ring_mul
           kf (ep) (x$i))):K^2) IN ring_vector_line kf (lambda i.
           P$i$1))`
 ,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "trk" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  (* 1 the representation rb over b with its line (MG_G3_ODD_SELF) *)
  MP_TAC(ISPECL [`k:A ring`; `O:B ring`] MG_G3_ODD_SELF) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`M:num`; `f:complex->complex`; `p:num`; `Sp:num->bool`;
    `j:B->bool`; `iota:complex->B`; `v:A->bool`; `m:A->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B ring` (X_CHOOSE_THEN `hh:B->B`
   (X_CHOOSE_THEN `jb:B->bool` (X_CHOOSE_THEN `rb:(A->A)->B^2^2`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "trb" o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `rb:(A->A)->B^2^2`)) (concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_matrix_trace")) (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `Pb:B^2^2` (X_CHOOSE_THEN `eb:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "sign") STRIP_ASSUME_TAC)) o
   check (is_exists o concl)) THEN
  (* 2 ring facts; the quotient map of b; eb lies in b *)
  SUBGOAL_THEN
   `local_ring (O:B ring) /\ PID (b:B ring) /\ local_ring b`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR (O:B ring)`) THEN MP_TAC(ASSUME `DVR (b:B ring)`) THEN
    REWRITE_TAC[DVR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `noetherian_ring (b:B ring) /\ ring_ideal b jb /\ proper_ideal b jb`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; MAXIMAL_IMP_RING_IDEAL;
                 MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [galois_rep_adic])
  THEN
  SUBGOAL_THEN
   `ring_homomorphism (b:B ring,quotient_ring b jb) (ring_coset b jb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(eb:B) IN ring_carrier b` ASSUME_TAC THENL
   [USE_THEN "sign" (DISJ_CASES_THEN (SUBST1_TAC o CONJUNCT2)) THEN
    SIMP_TAC[RING_1; RING_NEG];
    ALL_TAC] THEN
  (* 3 rb modulo jb is a residual representation over the field b/jb *)
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`; `b:B ring`;
    `jb:B->bool`; `rb:(A->A)->B^2^2`] GALOIS_REP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[residual_galois_rep] THEN STRIP_TAC THEN
  (* 4 the embedding em of kf into b/jb, and em o rbar *)
  MP_TAC(ISPECL
   [`O:B ring`; `kf:K ring`; `pl:B->K`; `b:B ring`; `jb:B->bool`; `hh:B->B`]
   MLPT_RESIDUE_MAP_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `em:K->B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "emh") (LABEL_TAC "emi")))) THEN
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`; `kf:K ring`;
    `quotient_ring (b:B ring) jb`; `em:K->B->bool`; `rbar:(A->A)->K^2^2`]
   RESIDUAL_GALOIS_REP_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[residual_galois_rep] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`; `kf:K ring`;
    `quotient_ring (b:B ring) jb`; `em:K->B->bool`; `rbar:(A->A)->K^2^2`]
   GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; DISCH_TAC] THEN
  (* 5 em o rbar and rb mod jb are conjugate over b/jb *)
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated k {},k) (I:A->A)
      (quotient_ring (b:B ring) jb)
      (\s. ring_matrix_map (em:K->B->bool) ((rbar:(A->A)->K^2^2) s))
      (\s. ring_matrix_map (ring_coset b jb) ((rb:(A->A)->B^2^2) s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND THEN
    EXISTS_TAC `(Sp:num->bool) UNION {q | q divides M}` THEN
    BETA_TAC THEN ASM_REWRITE_TAC[FINITE_UNION] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`]
        MLPT_GALOIS_SUBSETS) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (kf:K ring) ((rbar:(A->A)->K^2^2) t) /\
      ring_matrix (b:B ring) ((rb:(A->A)->B^2^2) t)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_CHARPOLY_EQ_2 o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THENL
       [EXISTS_TAC `kf:K ring`; EXISTS_TAC `b:B ring`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (b:B ring) jb`;
                   `em:K->B->bool`; `(rbar:(A->A)->K^2^2) t`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`kf:K ring`; `quotient_ring (b:B ring) jb`;
                   `em:K->B->bool`; `(rbar:(A->A)->K^2^2) t`]
      RING_MATRIX_DET_MAP) THEN
    MP_TAC(ISPECL [`b:B ring`; `quotient_ring (b:B ring) jb`;
                   `ring_coset (b:B ring) jb`; `(rb:(A->A)->B^2^2) t`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`b:B ring`; `quotient_ring (b:B ring) jb`;
                   `ring_coset (b:B ring) jb`; `(rb:(A->A)->B^2^2) t`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    USE_THEN "trk" (MP_TAC o SPECL
     [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
    REWRITE_TAC[
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
       `ring_homomorphism(b:B ring,quotient_ring b jb) (ring_coset b jb)`)]
    THEN USE_THEN "emh" MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `subring_generated complex_ring
        {qcoefficient (&1) (f:complex->complex) q' | q' |
         prime q' /\ ~(q' divides M) /\ ~(q' IN Sp DIFF {p})}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[IN_DIFF];
    ALL_TAC] THEN
  (* 6 the conjugating matrices: c1 from em o rbar to rb mod jb, c2 back *)
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [galois_rep_equiv]) THEN
  BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:(B->bool)^2^2` (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM])
   (LABEL_TAC "cj1"))) THEN
  MP_TAC(ISPECL
   [`subfield_generated k {}:A ring`; `k:A ring`; `I:A->A`;
    `quotient_ring (b:B ring) jb`;
    `\s:A->A. ring_matrix_map (em:K->B->bool) ((rbar:(A->A)->K^2^2) s)`;
    `\s:A->A. ring_matrix_map (ring_coset (b:B ring) jb)
               ((rb:(A->A)->B^2^2) s)`]
   GALOIS_REP_EQUIV_SYM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_equiv] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:(B->bool)^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "cj2"))) THEN
  (* 7 an inertia element s0 with rbar(s0) <> 1 *)
  SUBGOAL_THEN `ring_of_num b p IN (jb:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`O:B ring`; `b:B ring`; `hh:B->B`; `j:B->bool`;
                   `jb:B->bool`] MLPT_LOCAL_HOMOMORPHISM_IMAGE_MAXIMAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num O p:B`) THEN
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
      `ring_homomorphism(O,b) (hh:B->B)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `jb:B->bool`; `rb:(A->A)->B^2^2`;
                 `p:num`; `Sp:num->bool`; `M:num`] MLPT_DET_CYCLOTOMIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN
    USE_THEN "trb" (MP_TAC o SPECL
     [`q:num`; `v':A->bool`; `m':A->bool`; `t:A->A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `jb:B->bool`; `rb:(A->A)->B^2^2`;
                 `p:num`; `v:A->bool`; `m:A->bool`]
    GALOIS_REP_DET_CYCLOTOMIC_RESIDUAL_INERTIA_NE_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION];
    DISCH_THEN(X_CHOOSE_THEN `s0:A->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(s0:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      MLPT_GALOIS_SUBSETS) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((rbar:(A->A)->K^2^2) s0 = ring_matrix_1 kf)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_matrix_map (ring_coset b jb) ((rb:(A->A)->B^2^2) s0) =
        ring_matrix_1 (quotient_ring b jb))` THEN
    REWRITE_TAC[] THEN
    USE_THEN "cj1" (MP_TAC o SPEC `s0:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_THEN `(rbar:(A->A)->K^2^2) s0 = ring_matrix_1 kf` SUBST1_TAC THEN
    REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1 (ASSUME
      `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`)] THEN
    SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_INV] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_RINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "cj1" (K ALL_TAC) THEN
  (* 8 the line of rb modulo jb *)
  MP_TAC(ISPECL
   [`b:B ring`; `quotient_ring (b:B ring) jb`; `ring_coset (b:B ring) jb`;
    `rb:(A->A)->B^2^2`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) p s}`;
    `eb:B`; `Pb:B^2^2`] MLPT_LINE_MAP) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `rb:(A->A)->B^2^2`;
                   `v:A->bool`; `m:A->bool`; `p:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  (* 9 the sign ep over kf, with em ep = eb mod jb *)
  SUBGOAL_THEN
   `?ep. ep IN ring_carrier kf /\
         (em:K->B->bool) ep = ring_coset b jb (eb:B) /\
         ((qcoefficient (&1) f p = Cx(&1) /\ ep = ring_1 kf) \/
          (qcoefficient (&1) f p = --Cx(&1) /\ ep = ring_neg kf (ring_1 kf)))`
  (X_CHOOSE_THEN `ep:K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) (LABEL_TAC "signk")))) THENL
   [USE_THEN "sign" (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_1 kf:K` THEN
      ASM_REWRITE_TAC[RING_1;
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(b:B ring,quotient_ring b jb)
            (ring_coset b jb)`)];
      EXISTS_TAC `ring_neg kf (ring_1 kf):K` THEN
      ASM_SIMP_TAC[RING_NEG; RING_1;
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(kf,quotient_ring b jb) (em:K->B->bool)`);
        MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
         `ring_homomorphism(b:B ring,quotient_ring b jb)
            (ring_coset b jb)`);
        MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
         `ring_homomorphism(b:B ring,quotient_ring b jb)
            (ring_coset b jb)`)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(em:K->B->bool) ep IN ring_carrier (quotient_ring b jb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 10 the line of em o rbar over b/jb *)
  MP_TAC(BETA_RULE(ISPECL
   [`quotient_ring (b:B ring) jb`; `c2:(B->bool)^2^2`;
    `\s:A->A. ring_matrix_map (ring_coset (b:B ring) jb)
               ((rb:(A->A)->B^2^2) s)`;
    `\s:A->A. ring_matrix_map (em:K->B->bool) ((rbar:(A->A)->K^2^2) s)`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) p s}`;
    `(em:K->B->bool) ep`;
    `ring_matrix_map (ring_coset (b:B ring) jb) (Pb:B^2^2)`]
   MLPT_LINE_CONJUGATE)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `b:B ring`; `rb:(A->A)->B^2^2`;
                   `v:A->bool`; `m:A->bool`; `p:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `b:B ring` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "cj2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REMOVE_THEN "cj2" (K ALL_TAC) THEN STRIP_TAC] THEN
  (* 11 the descent to kf *)
  SUBGOAL_THEN
   `valuation_ring (kf:K ring) /\
    integral_domain (quotient_ring (b:B ring) jb)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MLPT_FIELD_IMP_VALUATION_RING;
      MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`kf:K ring`; `quotient_ring (b:B ring) jb`; `em:K->B->bool`;
    `rbar:(A->A)->K^2^2`;
    `group_carrier
      (decomposition_group(subfield_generated k {},k) (I:A->A)
         (m INTER ring_carrier(ring_of_integers k)))`;
    `group_carrier
      (inertia_group(subfield_generated k {},k) (I:A->A)
         (subring_generated k v) m)`;
    `{s:A->A | is_frobenius_at (subfield_generated k {},k) I (v,m) p s}`;
    `s0:A->A`; `ep:K`;
    `ring_matrix_mul (quotient_ring (b:B ring) jb) (c2:(B->bool)^2^2)
       (ring_matrix_map (ring_coset b jb) (Pb:B^2^2))`]
   MLPT_LINE_VALUATION_DESCENT)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `kf:K ring`; `rbar:(A->A)->K^2^2`;
                   `v:A->bool`; `m:A->bool`; `p:num`]
      MLPT_GALOIS_UNION_MATRIX) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s:A->A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:K^2^2` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`P0:K^2^2`; `ep:K`] THEN
  USE_THEN "signk" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE STRICT BRANCH OVER THE HECKE RING.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* ML_ATP_SPLIT_STRICT. Every point chi i of Tr carries a newform whose      *)
(* level is divisible by p exactly once; the base change chi i o rT is adic  *)
(* over R i (the image of mT lies in J i) with cyclotomic determinant        *)
(* (GALOIS_REP_ADIC_BASE_CHANGE, GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE of    *)
(* FLT/galrep.ml), hence strictly ordinary at p by                           *)
(* ML_NEWFORM_STRICT_ORDINARY_AT; a discrete valuation ring                  *)
(* is local and noetherian, its maximal ideal proper; the gluing             *)
(* MLSP_STRICT_ORDINARY_AT_POINTS gives the statement over Tr.               *)
(* ------------------------------------------------------------------------- *)

let ML_ATP_SPLIT_STRICT = prove
 (`!(k:A ring) (Tr:E ring) mT (R:num->X ring) (J:num->X->bool)
    (chi:num->E->X) n (rT:(A->A)->E^2^2) p Sp.
   qbar_setting k /\ prime p /\ ~(p = 2) /\ FINITE Sp /\ p IN Sp /\
   local_ring Tr /\ maximal_ideal Tr mT /\
   (!d. ring_of_num Tr d IN mT <=> p divides d) /\
   galois_rep_adic (subfield_generated k {},k) I Tr mT rT /\
   galois_rep_det_cyclotomic (subfield_generated k {},k) I Tr mT rT p /\
   (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
        ==> x = ring_0 Tr) /\
   (!i. i < n
        ==> ring_homomorphism(Tr,R i) (chi i) /\ IMAGE (chi i) mT SUBSET J i /\
            DVR (R i) /\ maximal_ideal (R i) (J i) /\
            adically_complete (R i) (J i) /\
            FINITE(ring_carrier(quotient_ring (R i) (J i))) /\
            ring_char (R i) = 0 /\
            galois_rep_absolutely_irreducible (subfield_generated k {},k) I
              (quotient_ring (R i) (J i))
              (\sg. ring_matrix_map (ring_coset (R i) (J i))
                (ring_matrix_map (chi i) (rT sg))) /\
            ?M (f:complex->complex) iota.
               ~(M = 0) /\ newform M 2 f /\ qcoefficient (&1) f 1 = Cx(&1) /\
               p divides M /\ ~(p EXP 2 divides M) /\
               (!q. prime q /\ q divides M ==> q IN Sp) /\
               ring_homomorphism
                (subring_generated complex_ring
                   {qcoefficient (&1) f q | prime q /\ ~(q divides M) /\
                                      ~(q IN Sp DIFF {p})},R i) iota /\
               (!q v m sg.
                   prime q /\ ~(q divides M) /\ ~(q IN Sp) /\
                   valuation_lies_over k (v,m) q /\
                   is_frobenius_at (subfield_generated k {},k) I (v,m) q sg
                   ==> ring_matrix_trace (R i)
                     (ring_matrix_map (chi i) (rT sg)) =
                       iota(qcoefficient (&1) f q) /\
                       ring_matrix_det (R i)
                         (ring_matrix_map (chi i)
                         (rT sg)) =
                       ring_of_num (R i) q))
   ==> galois_rep_strict_ordinary_at (subfield_generated k {},k) I Tr mT rT p`,
  LABEL_TAC "nf" (INST_TYPE [`:X`,`:B`] ML_NEWFORM_STRICT_ORDINARY_AT) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MATCH_MP_TAC MLSP_STRICT_ORDINARY_AT_POINTS THEN
  MAP_EVERY EXISTS_TAC
   [`R:num->X ring`; `J:num->X->bool`; `chi:num->E->X`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "DVR")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `local_ring ((R:num->X ring) i) /\ noetherian_ring (R i) /\
    proper_ideal (R i) (J i)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `DVR ((R:num->X ring) i)`) THEN REWRITE_TAC[DVR] THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; MAXIMAL_IMP_PROPER_IDEAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* p lies in the maximal ideal of the point *)
  SUBGOAL_THEN `ring_of_num ((R:num->X ring) i) p IN (J i:X->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num ((R:num->X ring) i) p:X =
      chi i (ring_of_num (Tr:E ring) p)`
    SUBST1_TAC THENL
     [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
        `ring_homomorphism(Tr,R i) ((chi:num->E->X) i)`)];
      UNDISCH_TAC `IMAGE ((chi:num->E->X) i) mT SUBSET J i` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  (* the point is adic with cyclotomic determinant *)
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `Tr:E ring`; `mT:E->bool`; `(R:num->X ring) i`;
    `(J:num->X->bool) i`; `(chi:num->E->X) i`; `rT:(A->A)->E^2^2`]
   GALOIS_REP_ADIC_BASE_CHANGE) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `Tr:E ring`; `mT:E->bool`; `(R:num->X ring) i`;
    `(J:num->X->bool) i`; `(chi:num->E->X) i`; `rT:(A->A)->E^2^2`;
    `p:num`] GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the newform of the point: strictly ordinary at p *)
  REMOVE_THEN "nf" (MP_TAC o ISPECL
   [`k:A ring`; `M:num`; `f:complex->complex`; `p:num`;
    `Sp:num->bool`; `(R:num->X ring) i`; `(J:num->X->bool) i`;
    `iota:complex->X`;
    `\sg:A->A. ring_matrix_map ((chi:num->E->X) i)
                 ((rT:(A->A)->E^2^2) sg)`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same statement with the conclusion "p divides the level": a newform   *)
(* with the Frobenius traces of a curve with multiplicative reduction at p   *)
(* has p in its level.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The caller's interface and type_invention_error again.                    *)
the_interface := ml_p_split_saved_interface;;
type_invention_error := ml_p_split_saved_tie;;
