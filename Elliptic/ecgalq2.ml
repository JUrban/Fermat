(* ========================================================================= *)
(* More facts about elliptic curves over Q and their Galois representations. *)
(*                                                                           *)
(*   EC_TORSION_INTEGRAL_COPRIME: torsion of order prime to q is integral    *)
(*   at every valuation over q, bad q included                               *)
(*   det at every Frobenius: EC_GALOIS_REP_DET_FROBENIUS_RATIONAL,           *)
(*   EC_TATE_REP_DET_FROBENIUS_RATIONAL (any reduction type)                 *)
(*   EC_POINT_GALOIS_FIXED: points fixed by the Galois group are rational    *)
(*   EC_DISC_INTEGER_NOT_UNIT (Delta <> +-1 over Z, by Tate's theorem);      *)
(*   EC_SEMISTABLE_C4_C6_NZ                                                  *)
(*   nonsingular point counts (the a_q at bad primes):                       *)
(*   EC_POINTS_CARD_BOUNDS, EC_POINTS_TRACE_ABS_LE                           *)
(*   EC_TORSION_REDUCTION_DIVIDES_COPRIME: prime-to-q torsion subgroups      *)
(*   divide #E~(F_q) at good q, q = 2 included                               *)
(*   Galois-equivariant isomorphisms of E[n]: EC_TORS_ISO_GALOIS_REP,        *)
(*   EC_GALOIS_IRREDUCIBLE_ISO                                               *)
(*   Q has no unramified extension: EC_GALOIS_FIXED_OF_UNRAMIFIED,           *)
(*   EC_GALOIS_QUOTIENT_FIXED_OF_UNRAMIFIED                                  *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgalq.ml";;
needs "Elliptic/tategood.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecgalq2_iface = !the_interface;;
let ellport_ecgalq2_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Torsion integral at every prime, determinants at Frobenius, and           *)
(* Galois-fixed points.                                                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Torsion of order prime to q is integral at every valuation over q, with   *)
(* no good-reduction hypothesis: the integrality half of GXA_CORE            *)
(* (ecgalfrob.ml) needs only a nonzero discriminant.                         *)
(* ------------------------------------------------------------------------- *)

let GPA_CORE = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q n v m e P (i:(A->bool)->(A->bool)).
        field k /\ ring_char k = 0 /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ ~(q divides n) /\
        valuation_lies_over k (v,m) q /\
        e subfield_of k /\ ring_carrier(subfield_generated k e) = e /\
        (!x y. SOME(x,y) IN
               ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                        ring_of_int k A4,ring_of_int k A6) n
               ==> x IN e /\ y IN e) /\
        number_field(subfield_generated k e) /\
        m INTER ring_carrier(ring_of_integers(subfield_generated k e)) = P /\
        prime_ideal (ring_of_integers(subfield_generated k e)) P /\
        ~(P = {ring_0 k}) /\
        (!x. x IN e ==> (x IN v <=> nf_pint (subfield_generated k e) P x)) /\
        ring_monomorphism
          (nf_residue_field (subfield_generated k e) P,
           quotient_ring (subring_generated k v) m) i
        ==> !x y. SOME(x,y) IN
                  ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                           ring_of_int k A3,ring_of_int k A4,
                           ring_of_int k A6) n
                  ==> x IN v /\ y IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `e:A->bool`] GXA_SUBFIELD_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_char(quotient_ring (subring_generated k v) (m:A->bool)) = q`
  ASSUME_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
  SUBGOAL_THEN `!z. ring_of_int k z IN (v:A->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
     (SUBST1_TAC o SYM)
    THENL
     [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_SMT_TAC[valuation_subring];
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `z:int`]
        RING_OF_INT) THEN
      REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. ring_of_int k z IN (e:A->bool)` ASSUME_TAC THENL
   [GEN_TAC THEN
    UNDISCH_TAC `ring_carrier(subfield_generated k e) = (e:A->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_INT_IN_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. nf_pint (subfield_generated k e) P (ring_of_int k z:A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_disc(subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
            ring_of_int k A3,ring_of_int k A4,ring_of_int k A6) =
    ring_of_int (k:A ring) (ec_disc(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ec_disc(k:A ring,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
              ring_of_int k A4,ring_of_int k A6) =
      ring_of_int k (ec_disc(integer_ring,A1,A2,A3,A4,A6))` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8;
                CONJUNCT2 SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
                RING_SUB_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ec_tors; IN_ELIM_THM] th)) THEN
  SUBGOAL_THEN `(x:A) IN e /\ (y:A) IN e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_curve(subfield_generated k e,ring_of_int k A1,ring_of_int k A2,
             ring_of_int k A3,ring_of_int k A4,ring_of_int k A6)
            (SOME(x:A,y))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nf_pint (subfield_generated k e) P (x:A) /\
    nf_pint (subfield_generated k e) P (y:A)`
   (fun th -> ASM_SMT_TAC[th]) THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `x:A`; `y:A`]
    NF_EC_FILT_POINT_GENERAL) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `P:A->bool`;
                 `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                 `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                 `ring_of_int k A6:A`; `SOME(x:A,y:A)`; `n:num`]
    NF_EC_FILT_COPRIME_MULT_GENERAL) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
  ASM_SIMP_TAC[RING_OF_INT_EQ_0; INT_DIVIDES_ZERO; option_DISTINCT] THEN
  ASM_MESON_TAC[]);;

let EC_TORSION_INTEGRAL_COPRIME = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 q n v m x y.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime q /\ ~(q divides n) /\ valuation_lies_over k (v,m) q /\
        SOME(x,y) IN
        ec_tors (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) n
        ==> x IN v /\ y IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `n:num`; `v:A->bool`; `m:A->bool`]
    EC_VREDUCE_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `q:num`; `n:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`;
    `m INTER ring_carrier(ring_of_integers(subfield_generated k e)):A->bool`;
    `i:(A->bool)->(A->bool)`] GPA_CORE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The determinant at a Frobenius element at every prime l not dividing n    *)
(* (resp. l <> p): det is the cyclotomic character, which takes the value l  *)
(* there; no good-reduction hypothesis.                                      *)
(* ------------------------------------------------------------------------- *)

(* The facts about a Frobenius element at l that the cyclotomic lemmas use.  *)

let GPA_FROBENIUS_FACTS = prove
 (`!(k:A ring) h l v m f.
        algebraically_closed_field k /\
        ring_monomorphism(rational_field,k) h /\
        prime l /\ valuation_lies_over k (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l f
        ==> field k /\ ring_char k = 0 /\
            valuation_subring k v /\
            maximal_ideal (subring_generated k v) m /\
            (!a. ring_of_int k a IN m <=> &l divides a) /\
            f IN group_carrier
                  (galois_group(subfield_generated k {},k) I) /\
            (!x. x IN ring_carrier(ring_of_integers k)
                 ==> ring_sub k (f x) (ring_pow k x l) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
      RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_frobenius_at]) THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))
    (LABEL_TAC "frob")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REMOVE_THEN "frob" MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP VALUATION_SUBRING_RING_OF_INTEGERS) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let EC_GALOIS_REP_DET_FROBENIUS_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 l n P Q v m f.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime l /\ ~(n = 0) /\ ~(l divides n) /\
        ec_torsion_basis (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l f
        ==> ring_matrix_det (integer_mod_ring n)
              (ec_galois_rep (k,h a1,h a2,h a3,h a4,h a6) n (P,Q) f) =
            &l rem &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `l:num`; `v:A->bool`;
                 `m:A->bool`; `f:A->A`] GPA_FROBENIUS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `n:num`; `P:(A#A)option`;
                 `Q:(A#A)option`; `f:A->A`] EC_GALOIS_REP_DET_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `l:num`; `n:num`;
                 `z:A`; `f:A->A`] QBAR_CYCLOTOMIC_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let EC_TATE_REP_DET_FROBENIUS_RATIONAL = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 p l P Q v m f.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        prime p /\ prime l /\ ~(l = p) /\
        ec_tate_bases (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) l f
        ==> ring_matrix_det (padic_integer_ring p)
              (ec_tate_rep (k,h a1,h a2,h a3,h a4,h a6) p (P,Q) f) =
            padic_integer_map p (&l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `l:num`; `v:A->bool`;
                 `m:A->bool`; `f:A->A`] GPA_FROBENIUS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`; `p:num`; `P:num->(A#A)option`;
                 `Q:num->(A#A)option`; `f:A->A`] EC_TATE_REP_DET_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LADIC_CYCLOTOMIC_CHARACTER_FROBENIUS THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `p EXP j`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* A point of E(l) fixed by Gal(l/k) comes from E(k): its coordinates lie in *)
(* the fixed field, the image of k (FIXED_FIELD_GALOIS_GROUP).               *)
(* ------------------------------------------------------------------------- *)

let EC_POINT_GALOIS_FIXED = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 R.
        field k /\ field l /\ galois_extension(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ec_curve (l,h a1,h a2,h a3,h a4,h a6) R /\
        (!g. g IN group_carrier(galois_group(k,l) h) ==> ec_map g R = R)
        ==> ?R'. ec_curve (k,a1,a2,a3,a4,a6) R' /\ ec_map h R' = R`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 8 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIXED_FIELD_GALOIS_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
    MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SPEC_TAC(`R:(B#B)option`,`R:(B#B)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `NONE:(A#A)option` THEN
    REWRITE_TAC[ec_curve; ec_map];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")) THEN
  SUBGOAL_THEN
   `(x:B) IN IMAGE (h:A->B) (ring_carrier k) /\
    (y:B) IN IMAGE (h:A->B) (ring_carrier k)`
  MP_TAC THENL
   [UNDISCH_TAC `fixed_field l (group_carrier (galois_group (k,l) h)) =
                  IMAGE (h:A->B) (ring_carrier k)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_FIXED_FIELD] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_curve]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x':A` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `y':A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `SOME(x':A,y':A)` THEN ASM_REWRITE_TAC[ec_map] THEN
  MATCH_MP_TAC DLE_CURVE_MONO THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Discriminants, semistable models, nonsingular point counts, and           *)
(* torsion at good primes.                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* No integral Weierstrass equation has discriminant +-1.                    *)
(* ------------------------------------------------------------------------- *)

let EC_DISC_INTEGER_NOT_UNIT = prove
 (`!A1 A2 A3 A4 A6.
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &1) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = -- &1)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`real_of_int A1`; `real_of_int A2`; `real_of_int A3`;
                `real_of_int A4`; `real_of_int A6`] TATE_DISC_NOT_UNIT) THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT; QGF_DISC_INT] THEN
  REWRITE_TAC[int_eq; int_of_num_th; int_neg_th]);;

(* ------------------------------------------------------------------------- *)
(* A semistable integral model has c4 <> 0 and c6 <> 0: otherwise every      *)
(* prime factor of Delta divides c4 (as 1728 Delta = c4^3 - c6^2), so no     *)
(* prime divides Delta and Delta = +-1.                                      *)
(* ------------------------------------------------------------------------- *)

let GPB_INT_PRIME_FREE = prove
 (`!x:int. (!p. prime p ==> ~(&p divides x)) ==> x = &1 \/ x = -- &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `num_of_int(abs x) = 1` MP_TAC THENL
   [MATCH_MP_TAC(MESON[PRIME_FACTOR]
     `!n. (!p. prime p ==> ~(p divides n)) ==> n = 1`) THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
    ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    SIMP_TAC[num_divides; INT_OF_NUM_OF_INT; INT_ABS_POS; INT_DIVIDES_RABS];
    DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC]);;

let GPB_SEMISTABLE_CORE = prove
 (`!D c4 c6:int.
        &1728 * D = c4 pow 3 - c6 pow 2 /\
        (!q. prime q /\ &q divides D ==> ~(&q divides c4)) /\
        (c4 = &0 \/ c6 = &0)
        ==> D = &1 \/ D = -- &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (DISJ_CASES_THEN SUBST_ALL_TAC))) THEN
  MATCH_MP_TAC GPB_INT_PRIME_FREE THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_0] THEN
  MP_TAC(SPECL [`q:num`; `c4:int`; `3`] PRIME_INT_DIVIDES_POW_EQ) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(c4:int) pow 3 = &1728 * D` SUBST1_TAC THENL
   [UNDISCH_TAC `&1728 * D = (c4:int) pow 3 - &0 pow 2` THEN INT_ARITH_TAC;
    ASM_SIMP_TAC[INT_DIVIDES_LMUL]]);;

let EC_SEMISTABLE_C4_C6_NZ = prove
 (`!A1 A2 A3 A4 A6.
        (!q. prime q /\
             (&q:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
             ==> ~((&q:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6)))
        ==> ~(ec_c4(integer_ring,A1,A2,A3,A4,A6) = &0) /\
            ~(ec_c6(integer_ring,A1,A2,A3,A4,A6) = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM DE_MORGAN_THM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ec_disc(integer_ring,A1,A2,A3,A4,A6)`;
                `ec_c4(integer_ring,A1,A2,A3,A4,A6)`;
                `ec_c6(integer_ring,A1,A2,A3,A4,A6)`] GPB_SEMISTABLE_CORE) THEN
  ASM_REWRITE_TAC[EC_DISC_INTEGER_NOT_UNIT] THEN
  REWRITE_TAC[ec_disc; ec_c4; ec_c6; ec_b2; ec_b4; ec_b6; ec_b8; ring_sub;
              INTEGER_RING; INTEGER_RING_OF_NUM; INTEGER_RING_POW] THEN
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Nonsingular point counts (the a_q at bad primes): the trivial bounds 1    *)
(* <= #E_ns(F) <= 2#F + 1, so |q + 1 - #E_ns(F_q)| <= q.                     *)
(* ------------------------------------------------------------------------- *)

let EC_POINTS_CARD_BOUNDS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> FINITE(ec_points(f,a1,a2,a3,a4,a6)) /\
            1 <= CARD(ec_points(f,a1,a2,a3,a4,a6)) /\
            CARD(ec_points(f,a1,a2,a3,a4,a6)) <=
            2 * CARD(ring_carrier f) + 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EC_CURVE_CARD_BOUNDS) THEN
  SUBGOAL_THEN
   `ec_points(f,a1,a2,a3,a4,a6) SUBSET ec_curve(f,a1,a2,a3,a4,a6:A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN; EC_POINTS_IMP_CURVE]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(ec_points(f,a1,a2,a3,a4,a6:A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `NONE:(A#A)option` THEN REWRITE_TAC[IN; ec_points];
    TRANS_TAC LE_TRANS `CARD(ec_curve(f,a1,a2,a3,a4,a6:A))` THEN
    ASM_SIMP_TAC[CARD_SUBSET]]);;

let EC_POINTS_TRACE_ABS_LE = prove
 (`!A1 A2 A3 A4 A6 q.
        prime q
        ==> abs(&q + &1 -
                &(CARD(ec_points(integer_mod_ring q,A1 rem &q,A2 rem &q,
                                 A3 rem &q,A4 rem &q,A6 rem &q))):int) <=
            &q /\
            ~(&q + &1 -
              &(CARD(ec_points(integer_mod_ring q,A1 rem &q,A2 rem &q,
                               A3 rem &q,A4 rem &q,A6 rem &q))) =
              &q + &1:int) /\
            ~(&q + &1 -
              &(CARD(ec_points(integer_mod_ring q,A1 rem &q,A2 rem &q,
                               A3 rem &q,A4 rem &q,A6 rem &q))) =
              --(&q + &1):int)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(&q:int = &0) /\ &0:int < &q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_mod_ring q`; `A1 rem &q`; `A2 rem &q`;
                 `A3 rem &q`; `A4 rem &q`; `A6 rem &q`]
    EC_POINTS_CARD_BOUNDS) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
               CARD_INTEGER_MOD_RING; IN_INTEGER_MOD_RING_CARRIER;
               INT_REM_POS; INT_LT_REM] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Torsion prime to q injects into E~(F_q) at a good prime q, q = 2          *)
(* included: the general-model reduction of nfredgen.ml at Q and rat_prime   *)
(* q, then the residue field Z/q (RAT_REDUCE_NF) for the point count.        *)
(* ------------------------------------------------------------------------- *)

(* A ring isomorphism carries the curve onto the curve of the images.        *)

let GPB_EC_CURVE_ISO_IMAGE = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        ring_isomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> ec_curve(k',h a1,h a2,h a3,h a4,h a6) =
            IMAGE (ec_map h) (ec_curve(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISM]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
  REWRITE_TAC[ISPEC `ec_curve(k:A ring,a1,a2,a3,a4,a6)` IN;
              ISPEC `ec_curve(k':B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`
                IN] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; EXISTS_OPTION_THM;
              EXISTS_PAIR_THM; ec_map; option_DISTINCT; option_INJ;
              PAIR_EQ] THEN
  CONJ_TAC THENL [REWRITE_TAC[ec_curve]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier k' /\ (y:B) IN ring_carrier k'`
    MP_TAC THENL
     [UNDISCH_TAC
       `ec_curve(k',(h:A->B) a1,h a2,h a3,h a4,h a6) (SOME(x,y))` THEN
      SIMP_TAC[ec_curve];
      ALL_TAC] THEN
    UNDISCH_THEN `IMAGE (h:A->B) (ring_carrier k) = ring_carrier k'`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `v:A`] THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `u:A`; `v:A`] TME_CURVE_MAP_EQ) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN SUBST1_TAC) ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `a1:A`; `a2:A`;
                   `a3:A`; `a4:A`; `a6:A`; `SOME(u:A,v:A)`] EC_CURVE_MAP) THEN
    ASM_REWRITE_TAC[ec_map]]);;

let GPB_EC_CURVE_ISO_CARD = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        field k /\ FINITE(ring_carrier k) /\ ring_isomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k
        ==> FINITE(ec_curve(k',h a1,h a2,h a3,h a4,h a6)) /\
            CARD(ec_curve(k',h a1,h a2,h a3,h a4,h a6)) =
            CARD(ec_curve(k,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`] GPB_EC_CURVE_ISO_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_CURVE_CARD_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  REWRITE_TAC[ISPEC `ec_curve(k:A ring,a1,a2,a3,a4,a6)` IN] THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_DISTINCT;
              option_INJ; PAIR_EQ; ec_curve] THEN
  MESON_TAC[]);;

(* A subgroup on which a homomorphism into a finite group is injective has   *)
(* order dividing the order of that group.                                   *)

let GPB_HOM_INJ_CARD_DIVIDES = prove
 (`!G G' (f:A->B) H.
        group_homomorphism(G,G') f /\ H subgroup_of G /\
        FINITE(group_carrier G') /\ FINITE H /\
        (!x y. x IN H /\ y IN H /\ f x = f y ==> x = y)
        ==> CARD H divides CARD(group_carrier G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `H:A->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC LAGRANGE_THEOREM THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `G:A group` THEN ASM_REWRITE_TAC[]);;

(* The curve over the residue field of Q at q has the point count of the     *)
(* curve over Z/q with the reduced coefficients.                             *)

let GPB_RAT_RESIDUE_CURVE_CARD = prove
 (`!q a1 a2 a3 a4 a6.
        prime q /\
        rat_pint q a1 /\ rat_pint q a2 /\ rat_pint q a3 /\
        rat_pint q a4 /\ rat_pint q a6
        ==> FINITE(ec_curve(nf_residue_field rational_field (rat_prime q),
                            nf_residue rational_field (rat_prime q) a1,
                            nf_residue rational_field (rat_prime q) a2,
                            nf_residue rational_field (rat_prime q) a3,
                            nf_residue rational_field (rat_prime q) a4,
                            nf_residue rational_field (rat_prime q) a6)) /\
            CARD(ec_curve(nf_residue_field rational_field (rat_prime q),
                          nf_residue rational_field (rat_prime q) a1,
                          nf_residue rational_field (rat_prime q) a2,
                          nf_residue rational_field (rat_prime q) a3,
                          nf_residue rational_field (rat_prime q) a4,
                          nf_residue rational_field (rat_prime q) a6)) =
            CARD(ec_curve(integer_mod_ring q,rat_reduce q a1,rat_reduce q a2,
                          rat_reduce q a3,rat_reduce q a4,rat_reduce q a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RAT_REDUCE_NF) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (fun th -> ASM_SIMP_TAC[th]) (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring q`; `nf_residue_field rational_field (rat_prime q)`;
    `\k. ring_coset (ring_of_integers rational_field) (rat_prime q)
           (real_of_int k)`;
    `rat_reduce q a1`; `rat_reduce q a2`; `rat_reduce q a3`;
    `rat_reduce q a4`; `rat_reduce q a6`] GPB_EC_CURVE_ISO_CARD) THEN
  ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ;
               RAT_REDUCE_IN_CARRIER]);;

let EC_TORSION_REDUCTION_DIVIDES_COPRIME = prove
 (`!q a1 a2 a3 a4 a6 n H.
        prime q /\
        rat_pint q a1 /\ rat_pint q a2 /\ rat_pint q a3 /\
        rat_pint q a4 /\ rat_pint q a6 /\
        ~rat_pmult q 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        ~(q divides n) /\
        H subgroup_of ec_group(rational_field,a1,a2,a3,a4,a6) /\
        (!P. P IN H
             ==> group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                 NONE)
        ==> FINITE H /\
            CARD H divides
            CARD(ec_curve(integer_mod_ring q,rat_reduce q a1,rat_reduce q a2,
                          rat_reduce q a3,rat_reduce q a4,rat_reduce q a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(q divides 0)` THEN REWRITE_TAC[DIVIDES_0];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RAT_PRIME_FACTS) THEN
  SUBGOAL_THEN
   `nf_pint rational_field (rat_prime q) a1 /\
    nf_pint rational_field (rat_prime q) a2 /\
    nf_pint rational_field (rat_prime q) a3 /\
    nf_pint rational_field (rat_prime q) a4 /\
    nf_pint rational_field (rat_prime q) a6 /\
    ~nf_pmult rational_field (rat_prime q) 1
       (ec_disc(rational_field,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RAT_PINT_NF; GSYM RAT_PMULT_NF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `rat_prime q`; `a1:real`; `a2:real`;
                 `a3:real`; `a4:real`; `a6:real`] GWC_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `a1:real`; `a2:real`; `a3:real`; `a4:real`;
                 `a6:real`] GPB_RAT_RESIDUE_CURVE_CARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `!P. P IN H ==> ec_curve(rational_field,a1,a2,a3,a4,a6) P`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of] o
      check (fun th -> can (term_match [] `(H:(real#real)option->bool)
        subgroup_of G`) (concl th))) THEN
    ASM_REWRITE_TAC[SUBSET] THEN REWRITE_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(H:(real#real)option->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
           group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
           NONE}` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                     `a4:real`; `a6:real`; `n:num`] EC_TORSION_CARD_LE) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (term_match [] `group_carrier(ec_group
      (nf_residue_field rational_field (rat_prime q),b1,b2,b3,b4,b6)) =
      ec_curve(nf_residue_field rational_field (rat_prime q),
               b1,b2,b3,b4,b6)`) (concl th))) THEN
  MATCH_MP_TAC GPB_HOM_INJ_CARD_DIVIDES THEN
  MAP_EVERY EXISTS_TAC [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                        `nf_ec_reduce rational_field (rat_prime q)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `rat_prime q`; `a1:real`; `a2:real`;
                   `a3:real`; `a4:real`; `a6:real`]
      NF_EC_REDUCE_GROUP_HOMOMORPHISM_GENERAL) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    MAP_EVERY X_GEN_TAC [`P1:(real#real)option`; `P2:(real#real)option`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `rat_prime q`; `a1:real`; `a2:real`;
                   `a3:real`; `a4:real`; `a6:real`; `n:num`;
                   `P1:(real#real)option`; `P2:(real#real)option`]
      NF_EC_REDUCE_TORSION_INJECTIVE_GENERAL) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT]]);;

(* ------------------------------------------------------------------------- *)
(* Galois-equivariant isomorphisms of E[n].                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Part 1. Torsion under group isomorphisms, and an isomorphism given on *)
(* E[n] only as an isomorphism of the subgroups E[n]. *)
(* ------------------------------------------------------------------------- *)

let EC_GROUP_ISOMORPHISM_TORS = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 iso n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        b1 IN ring_carrier f /\ b2 IN ring_carrier f /\ b3 IN ring_carrier f /\
        b4 IN ring_carrier f /\ b6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_disc(f,b1,b2,b3,b4,b6) = ring_0 f) /\
        group_isomorphism (ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,b1,b2,b3,b4,b6)) iso
        ==> IMAGE iso (ec_tors (f,a1,a2,a3,a4,a6) n) =
            ec_tors (f,b1,b2,b3,b4,b6) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORS_GROUP_POW) THEN
  MP_TAC(ISPECL [`f:A ring`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`; `n:num`]
    EC_TORS_GROUP_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:(A#A)option` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:(A#A)option` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_group(f:A ring,b1,b2,b3,b4,b6)`;
                   `iso:(A#A)option->(A#A)option`; `x:(A#A)option`;
                   `n:num`] QGB_GROUP_ISO_TORSION) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(A#A)option` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:(A#A)option` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_group(f:A ring,b1,b2,b3,b4,b6)`;
                   `iso:(A#A)option->(A#A)option`; `x:(A#A)option`;
                   `n:num`] QGB_GROUP_ISO_TORSION) THEN
    ASM_SMT_TAC[]]);;

let GPC_TORS_ISO = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (f':B ring) b1 b2 b3 b4 b6 m n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        field f' /\
        b1 IN ring_carrier f' /\ b2 IN ring_carrier f' /\
        b3 IN ring_carrier f' /\ b4 IN ring_carrier f' /\
        b6 IN ring_carrier f' /\
        ~(ec_disc(f',b1,b2,b3,b4,b6) = ring_0 f') /\
        IMAGE m (ec_tors (f,a1,a2,a3,a4,a6) n) =
        ec_tors (f',b1,b2,b3,b4,b6) n /\
        (!R1 R2. R1 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 R2 IN ec_tors (f,a1,a2,a3,a4,a6) n
                 ==> m(ec_add (f,a1,a2,a3,a4,a6) R1 R2) =
                     ec_add (f',b1,b2,b3,b4,b6) (m R1) (m R2)) /\
        (!R1 R2. R1 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 R2 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 m R1 = m R2
                 ==> R1 = R2)
        ==> group_isomorphism
             (subgroup_generated (ec_group(f,a1,a2,a3,a4,a6))
                (ec_tors (f,a1,a2,a3,a4,a6) n),
              subgroup_generated (ec_group(f',b1,b2,b3,b4,b6))
                (ec_tors (f',b1,b2,b3,b4,b6) n)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM;
              CONJUNCT2 SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORS_SUBGROUP) THEN
  MP_TAC(ISPECL [`f':B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  MP_TAC(ISPECL [`f':B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 th))]) THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. Bases and coordinates under an isomorphism given on E[n] only     *)
(* (QGB_EC_BASIS_ISO for whole groups), and the Galois representation.       *)
(* ------------------------------------------------------------------------- *)

let GPC_EC_BASIS_TORS_ISO = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (f':B ring) b1 b2 b3 b4 b6 m n P Q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        field f' /\
        b1 IN ring_carrier f' /\ b2 IN ring_carrier f' /\
        b3 IN ring_carrier f' /\ b4 IN ring_carrier f' /\
        b6 IN ring_carrier f' /\
        ~(ec_disc(f',b1,b2,b3,b4,b6) = ring_0 f') /\
        IMAGE m (ec_tors (f,a1,a2,a3,a4,a6) n) =
        ec_tors (f',b1,b2,b3,b4,b6) n /\
        (!R1 R2. R1 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 R2 IN ec_tors (f,a1,a2,a3,a4,a6) n
                 ==> m(ec_add (f,a1,a2,a3,a4,a6) R1 R2) =
                     ec_add (f',b1,b2,b3,b4,b6) (m R1) (m R2)) /\
        (!R1 R2. R1 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 R2 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 m R1 = m R2
                 ==> R1 = R2) /\
        ec_torsion_basis (f,a1,a2,a3,a4,a6) n (P,Q)
        ==> ec_torsion_basis (f',b1,b2,b3,b4,b6) n (m P,m Q) /\
            !R. R IN ec_tors (f,a1,a2,a3,a4,a6) n
                ==> ec_torsion_coords (f',b1,b2,b3,b4,b6) n (m P,m Q) (m R) =
                    ec_torsion_coords (f,a1,a2,a3,a4,a6) n (P,Q) R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `f':B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `m:(A#A)option->(B#B)option`; `n:num`] GPC_TORS_ISO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
                   (ec_tors (f,a1,a2,a3,a4,a6) n)) =
    ec_tors (f,a1,a2,a3,a4,a6) n /\
    group_carrier(subgroup_generated (ec_group(f':B ring,b1,b2,b3,b4,b6))
                   (ec_tors (f',b1,b2,b3,b4,b6) n)) =
    ec_tors (f',b1,b2,b3,b4,b6) n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis] o check (fun th ->
    concl th = `ec_torsion_basis (f,a1,a2,a3,a4,a6) n
                                 (P:(A#A)option,Q)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "span"))) THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors (f,a1,a2,a3,a4,a6) n
        ==> !i j. (m:(A#A)option->(B#B)option) R =
                  group_mul (ec_group(f',b1,b2,b3,b4,b6))
                   (group_pow (ec_group(f',b1,b2,b3,b4,b6)) (m P) i)
                   (group_pow (ec_group(f',b1,b2,b3,b4,b6)) (m Q) j) <=>
                  R = group_mul (ec_group(f,a1,a2,a3,a4,a6))
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) P i)
                       (group_pow (ec_group(f,a1,a2,a3,a4,a6)) Q j)`
  (LABEL_TAC "iff") THENL
   [X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
                          (ec_tors (f,a1,a2,a3,a4,a6) n)`;
      `subgroup_generated (ec_group(f':B ring,b1,b2,b3,b4,b6))
                          (ec_tors (f',b1,b2,b3,b4,b6) n)`;
      `m:(A#A)option->(B#B)option`; `P:(A#A)option`; `Q:(A#A)option`;
      `R:(A#A)option`] QGB_GROUP_ISO_COMB) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                    GROUP_POW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ec_torsion_basis] THEN
    UNDISCH_TAC
     `IMAGE (m:(A#A)option->(B#B)option) (ec_tors (f,a1,a2,a3,a4,a6) n) =
      ec_tors (f',b1,b2,b3,b4,b6) n` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    REMOVE_THEN "iff" (MP_TAC o SPEC `R:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "span" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
    REWRITE_TAC[ec_torsion_coords] THEN AP_TERM_TAC THEN ABS_TAC THEN
    REMOVE_THEN "iff" (MP_TAC o SPEC `R:(A#A)option`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let EC_TORS_ISO_GALOIS_REP = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 n iso P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\ ~(n = 0) /\
        IMAGE iso (ec_tors (l,h a1,h a2,h a3,h a4,h a6) n) =
        ec_tors (l,h b1,h b2,h b3,h b4,h b6) n /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                 ==> iso(ec_add (l,h a1,h a2,h a3,h a4,h a6) R1 R2) =
                     ec_add (l,h b1,h b2,h b3,h b4,h b6) (iso R1) (iso R2)) /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 iso R1 = iso R2
                 ==> R1 = R2) /\
        (!g R. g IN group_carrier(galois_group(k,l) h) /\
               R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
               ==> iso(ec_map g R) = ec_map g (iso R)) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
        ==> ec_torsion_basis (l,h b1,h b2,h b3,h b4,h b6) n (iso P,iso Q) /\
            !g. g IN group_carrier(galois_group(k,l) h)
                ==> ec_galois_rep (l,h b1,h b2,h b3,h b4,h b6) n
                     (iso P,iso Q) g =
                    ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `l:B ring`; `(h:A->B) b1`;
                 `(h:A->B) b2`; `(h:A->B) b3`; `(h:A->B) b4`; `(h:A->B) b6`;
                 `iso:(B#B)option->(B#B)option`; `n:num`;
                 `P:(B#B)option`; `Q:(B#B)option`] GPC_EC_BASIS_TORS_ISO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "crd")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "gal") THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_torsion_basis] o check (fun th ->
    concl th = `ec_torsion_basis (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                                 (P,Q)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  REWRITE_TAC[ec_galois_rep] THEN
  SUBGOAL_THEN
   `ec_map (g:B->B) (iso(P:(B#B)option)) = iso(ec_map g P) /\
    ec_map (g:B->B) (iso(Q:(B#B)option)) = iso(ec_map g Q)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN CONV_TAC SYM_CONV THEN
    FIND_ASSUM MATCH_MP_TAC
     `!g R. g IN group_carrier(galois_group(k,l) h) /\
            R IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
            ==> iso(ec_map g R) = ec_map (g:B->B) (iso R)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "crd" (MP_TAC o SPEC `ec_map (g:B->B) P`) THEN
  ANTS_TAC THENL
   [USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "crd" (MP_TAC o SPEC `ec_map (g:B->B) Q`) THEN
  ANTS_TAC THENL
   [USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Part 3. Subgroups of E[n] and pointwise-fixed sets under an               *)
(* isomorphism given on E[n] only.                                           *)
(* ------------------------------------------------------------------------- *)

let GPC_TORS_ISO_SUBGROUP = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 (f':B ring) b1 b2 b3 b4 b6 m n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        field f' /\
        b1 IN ring_carrier f' /\ b2 IN ring_carrier f' /\
        b3 IN ring_carrier f' /\ b4 IN ring_carrier f' /\
        b6 IN ring_carrier f' /\
        ~(ec_disc(f',b1,b2,b3,b4,b6) = ring_0 f') /\
        IMAGE m (ec_tors (f,a1,a2,a3,a4,a6) n) =
        ec_tors (f',b1,b2,b3,b4,b6) n /\
        (!R1 R2. R1 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 R2 IN ec_tors (f,a1,a2,a3,a4,a6) n
                 ==> m(ec_add (f,a1,a2,a3,a4,a6) R1 R2) =
                     ec_add (f',b1,b2,b3,b4,b6) (m R1) (m R2)) /\
        (!R1 R2. R1 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 R2 IN ec_tors (f,a1,a2,a3,a4,a6) n /\
                 m R1 = m R2
                 ==> R1 = R2)
        ==> NONE IN ec_tors (f,a1,a2,a3,a4,a6) n /\ m NONE = NONE /\
            !s. s SUBSET ec_tors (f,a1,a2,a3,a4,a6) n
                ==> (IMAGE m s subgroup_of ec_group(f',b1,b2,b3,b4,b6) <=>
                     s subgroup_of ec_group(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `f':B ring`; `b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`;
                 `m:(A#A)option->(B#B)option`; `n:num`] GPC_TORS_ISO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))) THEN
  SUBGOAL_THEN
   `ec_tors (f:A ring,a1,a2,a3,a4,a6) n subgroup_of
    ec_group(f,a1,a2,a3,a4,a6) /\
    ec_tors (f':B ring,b1,b2,b3,b4,b6) n subgroup_of
    ec_group(f',b1,b2,b3,b4,b6)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC EC_TORS_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id(ec_group(f:A ring,a1,a2,a3,a4,a6)) = NONE /\
    group_id(ec_group(f':B ring,b1,b2,b3,b4,b6)) = NONE`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP_CURVE]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBGROUP_ID]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o
      MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  X_GEN_TAC `s:(A#A)option->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (m:(A#A)option->(B#B)option) s SUBSET
    ec_tors (f',b1,b2,b3,b4,b6) n`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (m:(A#A)option->(B#B)option) (ec_tors (f,a1,a2,a3,a4,a6) n) =
      ec_tors (f',b1,b2,b3,b4,b6) n` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (ec_group(f:A ring,a1,a2,a3,a4,a6))
                        (ec_tors (f,a1,a2,a3,a4,a6) n)`;
    `subgroup_generated (ec_group(f':B ring,b1,b2,b3,b4,b6))
                        (ec_tors (f',b1,b2,b3,b4,b6) n)`;
    `m:(A#A)option->(B#B)option`; `s:(A#A)option->bool`]
   SUBGROUP_OF_ISOMORPHIC_IMAGE_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]);;

let GPC_TORS_ISO_FIXES = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 n iso g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        IMAGE iso (ec_tors (l,h a1,h a2,h a3,h a4,h a6) n) =
        ec_tors (l,h b1,h b2,h b3,h b4,h b6) n /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 iso R1 = iso R2
                 ==> R1 = R2) /\
        (!g R. g IN group_carrier(galois_group(k,l) h) /\
               R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
               ==> iso(ec_map g R) = ec_map g (iso R)) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> ((!R. R IN ec_tors (l,h b1,h b2,h b3,h b4,h b6) n
                  ==> ec_map g R = R) <=>
             (!R. R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                  ==> ec_map g R = R))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["k";"l";"h";"a1";"a2";"a3";"a4";"a6";"d";"img";"inj";"eqv";"g"]
    (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "gal") THEN
  REMOVE_THEN "img" (SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "fix") THEN
  X_GEN_TAC `R:(B#B)option` THEN DISCH_TAC THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "eqv" (MP_TAC o SPECL [`g:B->B`; `R:(B#B)option`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "eqv" (MP_TAC o SPECL [`g:B->B`; `R:(B#B)option`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 4. Irreducibility and unramifiedness along an equivariant            *)
(* isomorphism given on E[n] only.                                           *)
(* ------------------------------------------------------------------------- *)

let GPC_GALOIS_IRREDUCIBLE_ISO_IMP = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 n iso.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        IMAGE iso (ec_tors (l,h a1,h a2,h a3,h a4,h a6) n) =
        ec_tors (l,h b1,h b2,h b3,h b4,h b6) n /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                 ==> iso(ec_add (l,h a1,h a2,h a3,h a4,h a6) R1 R2) =
                     ec_add (l,h b1,h b2,h b3,h b4,h b6) (iso R1) (iso R2)) /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 iso R1 = iso R2
                 ==> R1 = R2) /\
        (!g R. g IN group_carrier(galois_group(k,l) h) /\
               R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
               ==> iso(ec_map g R) = ec_map g (iso R)) /\
        ec_galois_irreducible (k,l) h (l,h a1,h a2,h a3,h a4,h a6) n
        ==> ec_galois_irreducible (k,l) h (l,h b1,h b2,h b3,h b4,h b6) n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["k";"l";"h";"a1";"a2";"a3";"a4";"a6";"b1";"b2";"b3";"b4";"b6";
     "da";"db";"img";"add";"inj";"eqv";"irr"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `l:B ring`; `(h:A->B) b1`;
                 `(h:A->B) b2`; `(h:A->B) b3`; `(h:A->B) b4`; `(h:A->B) b6`;
                 `iso:(B#B)option->(B#B)option`; `n:num`]
    GPC_TORS_ISO_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub"))) THEN
  SUBGOAL_THEN
   `!g R. g IN group_carrier(galois_group(k,l) h) /\
          R IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
          ==> ec_map (g:B->B) R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n`
  (LABEL_TAC "gal") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s SUBSET ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n /\
          t SUBSET ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
          IMAGE (iso:(B#B)option->(B#B)option) s = IMAGE iso t
          ==> s = t`
  (LABEL_TAC "injs") THENL
   [REWRITE_TAC[INJECTIVE_ON_IMAGE] THEN USE_THEN "inj" ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o GEN_REWRITE_RULE I [ec_galois_irreducible]) THEN
  REWRITE_TAC[ec_galois_irreducible] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "irr")) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `~(ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n = {NONE})` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    USE_THEN "injs" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBSET_REFL; SING_SUBSET; IMAGE_CLAUSES];
    ALL_TAC] THEN
  X_GEN_TAC `s:(B#B)option->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st"))) THEN
  ABBREV_TAC
   `s0 = {R | R IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n /\
              (iso:(B#B)option->(B#B)option) R IN s}` THEN
  SUBGOAL_THEN
   `s0 SUBSET ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n /\
    IMAGE (iso:(B#B)option->(B#B)option) s0 = s`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN
    UNDISCH_TAC
     `(s:(B#B)option->bool) SUBSET
      ec_tors (l,(h:A->B) b1,h b2,h b3,h b4,h b6) n` THEN
    USE_THEN "img" (fun th -> REWRITE_TAC[GSYM th]) THEN SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o SPEC `s0:(B#B)option->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "sub" (MP_TAC o SPEC `s0:(B#B)option->bool`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:B->B`; `R:(B#B)option`] THEN
    EXPAND_TAC "s0" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL [USE_THEN "gal" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                    ALL_TAC] THEN
    REMOVE_THEN "eqv" (MP_TAC o SPECL [`g:B->B`; `R:(B#B)option`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "st" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (fun th ->
    UNDISCH_TAC `IMAGE (iso:(B#B)option->(B#B)option) s0 = s` THEN
    REWRITE_TAC[th])) THEN
  ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]);;

let GPC_GALOIS_IRREDUCIBLE_ISO_REV = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 n iso.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        IMAGE iso (ec_tors (l,h a1,h a2,h a3,h a4,h a6) n) =
        ec_tors (l,h b1,h b2,h b3,h b4,h b6) n /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                 ==> iso(ec_add (l,h a1,h a2,h a3,h a4,h a6) R1 R2) =
                     ec_add (l,h b1,h b2,h b3,h b4,h b6) (iso R1) (iso R2)) /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 iso R1 = iso R2
                 ==> R1 = R2) /\
        (!g R. g IN group_carrier(galois_group(k,l) h) /\
               R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
               ==> iso(ec_map g R) = ec_map g (iso R)) /\
        ec_galois_irreducible (k,l) h (l,h b1,h b2,h b3,h b4,h b6) n
        ==> ec_galois_irreducible (k,l) h (l,h a1,h a2,h a3,h a4,h a6) n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> EVERY (map2 LABEL_TAC
    ["k";"l";"h";"a1";"a2";"a3";"a4";"a6";"b1";"b2";"b3";"b4";"b6";
     "da";"db";"img";"add";"inj";"eqv";"irr"] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b1:A`; `b2:A`; `b3:A`;
                 `b4:A`; `b6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `l:B ring`; `(h:A->B) b1`;
                 `(h:A->B) b2`; `(h:A->B) b3`; `(h:A->B) b4`; `(h:A->B) b6`;
                 `iso:(B#B)option->(B#B)option`; `n:num`]
    GPC_TORS_ISO_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub"))) THEN
  SUBGOAL_THEN
   `!s t. s SUBSET ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n /\
          t SUBSET ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
          IMAGE (iso:(B#B)option->(B#B)option) s = IMAGE iso t
          ==> s = t`
  (LABEL_TAC "injs") THENL
   [REWRITE_TAC[INJECTIVE_ON_IMAGE] THEN USE_THEN "inj" ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "irr" (MP_TAC o GEN_REWRITE_RULE I [ec_galois_irreducible]) THEN
  REWRITE_TAC[ec_galois_irreducible] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "irr")) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `~(ec_tors (l,(h:A->B) b1,h b2,h b3,h b4,h b6) n = {NONE})` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    REMOVE_THEN "img" (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES];
    ALL_TAC] THEN
  X_GEN_TAC `s:(B#B)option->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st"))) THEN
  REMOVE_THEN "irr"
   (MP_TAC o SPEC `IMAGE (iso:(B#B)option->(B#B)option) s`) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REMOVE_THEN "sub" (MP_TAC o SPEC `s:(B#B)option->bool`) THEN
      ASM_REWRITE_TAC[];
      REMOVE_THEN "img" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      X_GEN_TAC `R:(B#B)option` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(R:(B#B)option) IN ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(s:(B#B)option->bool) SUBSET
          ec_tors (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REMOVE_THEN "eqv" (MP_TAC o SPECL [`g:B->B`; `R:(B#B)option`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      USE_THEN "st" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [DISJ1_TAC THEN USE_THEN "injs" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES];
    DISJ2_TAC THEN USE_THEN "injs" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

let EC_GALOIS_IRREDUCIBLE_ISO = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 b1 b2 b3 b4 b6 n iso.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        b1 IN ring_carrier k /\ b2 IN ring_carrier k /\ b3 IN ring_carrier k /\
        b4 IN ring_carrier k /\ b6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        ~(ec_disc(k,b1,b2,b3,b4,b6) = ring_0 k) /\
        IMAGE iso (ec_tors (l,h a1,h a2,h a3,h a4,h a6) n) =
        ec_tors (l,h b1,h b2,h b3,h b4,h b6) n /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                 ==> iso(ec_add (l,h a1,h a2,h a3,h a4,h a6) R1 R2) =
                     ec_add (l,h b1,h b2,h b3,h b4,h b6) (iso R1) (iso R2)) /\
        (!R1 R2. R1 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 R2 IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n /\
                 iso R1 = iso R2
                 ==> R1 = R2) /\
        (!g R. g IN group_carrier(galois_group(k,l) h) /\
               R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
               ==> iso(ec_map g R) = ec_map g (iso R))
        ==> (ec_galois_irreducible (k,l) h (l,h b1,h b2,h b3,h b4,h b6) n <=>
             ec_galois_irreducible (k,l) h (l,h a1,h a2,h a3,h a4,h a6) n) /\
            !q. ec_galois_unramified_at (k,l) h
                  (l,h b1,h b2,h b3,h b4,h b6) n q <=>
                ec_galois_unramified_at (k,l) h
                  (l,h a1,h a2,h a3,h a4,h a6) n q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                     `b6:A`; `n:num`; `iso:(B#B)option->(B#B)option`]
        GPC_GALOIS_IRREDUCIBLE_ISO_REV);
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`;
                     `b6:A`; `n:num`; `iso:(B#B)option->(B#B)option`]
        GPC_GALOIS_IRREDUCIBLE_ISO_IMP)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:num` THEN REWRITE_TAC[ec_galois_unramified_at] THEN
  SUBGOAL_THEN
   `!v m g. valuation_lies_over l (v,m) q /\
            g IN group_carrier
                  (inertia_group(k,l) h (subring_generated l v) m)
            ==> ((!R. R IN ec_tors (l,(h:A->B) b1,h b2,h b3,h b4,h b6) n
                      ==> ec_map (g:B->B) R = R) <=>
                 (!R. R IN ec_tors (l,h a1,h a2,h a3,h a4,h a6) n
                      ==> ec_map g R = R))`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP QGD_INERTIA_GALOIS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `b1:A`; `b2:A`; `b3:A`; `b4:A`; `b6:A`;
                   `n:num`; `iso:(B#B)option->(B#B)option`; `g:B->B`]
      GPC_TORS_ISO_FIXES) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Q has no unramified extension.                                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Conjugate places and conjugate inertia elements. For f in Gal(k/k0) and a *)
(* place (v,m) over q, Chevalley's theorem at the prime f^-1(m INTER O_k) of *)
(* O_k gives a place (v',m') over q with f(m' INTER O_k) = m INTER O_k; so   *)
(* every element of an inertia group over q is f g' f^-1 with g' in an       *)
(* inertia group over q.                                                     *)
(* ------------------------------------------------------------------------- *)

let GPD_CONJUGATE_PLACE = prove
 (`!(k:A ring) q v m f.
        galois_extension(subfield_generated k {},k) I /\
        valuation_lies_over k (v,m) q /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ?v' m'. valuation_lies_over k (v',m') q /\
                    IMAGE f (m' INTER ring_carrier(ring_of_integers k)) =
                    m INTER ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[valuation_lies_over] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    STRIP_ASSUME_TAC ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th ->
    MAP_EVERY (fun r -> ASSUME_TAC(MATCH_MP r th))
     [GALOIS_GROUP_RING_HOMOMORPHISM; GALOIS_GROUP_PERMUTES;
      GALOIS_GROUP_INVERSE] THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  ABBREV_TAC `Q = m INTER ring_carrier(ring_of_integers(k:A ring))` THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers k) (Q:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN
    MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(ring_of_integers k,ring_of_integers(k:A ring)) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_INTEGERS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ring_of_integers(k:A ring)`;
                 `f:A->A`; `Q:A->bool`] PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_carrier(ring_of_integers(k:A ring))`;
                 `{x | x IN ring_carrier(ring_of_integers k) /\
                       (f:A->A) x IN Q}`]
    VALUATION_SUBRING_DOMINATES) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v':A->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m':A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `m' INTER ring_carrier(ring_of_integers k) =
    {x | x IN ring_carrier(ring_of_integers(k:A ring)) /\ (f:A->A) x IN Q}`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_of_int k (&q) IN
      {x | x IN ring_carrier(ring_of_integers(k:A ring)) /\
           (f:A->A) x IN Q}`
    MP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; RING_OF_INT_IN_RING_OF_INTEGERS] THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
        RING_HOMOMORPHISM_RING_OF_INT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      EXPAND_TAC "Q" THEN
      ASM_REWRITE_TAC[IN_INTER; RING_OF_INT_IN_RING_OF_INTEGERS];
      UNDISCH_THEN
       `ring_carrier(ring_of_integers k) INTER m' =
        {x | x IN ring_carrier(ring_of_integers(k:A ring)) /\
             (f:A->A) x IN Q}`
       (SUBST1_TAC o SYM) THEN
      SIMP_TAC[IN_INTER]];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
    EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
    EXISTS_TAC `inverse (f:A->A) y` THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[CONJUNCT1(MATCH_MP PERMUTES_INVERSES th)]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `inverse(f:A->A)`]
      GALOIS_GROUP_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:A) IN Q` THEN EXPAND_TAC "Q" THEN SET_TAC[]]);;
let GPD_INERTIA_CONJUGATE = prove
 (`!(k:A ring) q v m f g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_lies_over k (v,m) q /\
        f IN
        group_carrier(galois_group(subfield_generated k {},k) I) /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> ?v' m' g'.
              valuation_lies_over k (v',m') q /\
              g' IN group_carrier
                     (inertia_group(subfield_generated k {},k) I
                        (subring_generated k v') m') /\
              g = f o g' o inverse f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
    GPD_CONJUGATE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v':A->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m':A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `v:A->bool`;
                 `m:A->bool`; `f:A->A`]
    INERTIA_GROUP_VALUATION_CONJUGATE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[valuation_lies_over]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC
     `g IN group_carrier
            (inertia_group(subfield_generated k {},k) (I:A->A)
               (subring_generated k v) m)` THEN
    REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of a finite Galois subfield fixed by a conjugation-stable    *)
(* set of Galois elements form a finite Galois subfield; if all inertia      *)
(* groups fix such a subfield l, every prime of l is unramified, so l is Q:  *)
(* an element of Q-bar fixed by all inertia groups is rational.              *)
(* ------------------------------------------------------------------------- *)

let GPD_FIXED_SUBFIELD_GALOIS = prove
 (`!(k:A ring) e ts.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        ts SUBSET
        group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!f g. f IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               g IN ts
               ==> ?g'. g' IN ts /\ g = f o g' o inverse f)
        ==> {y | y IN e /\ !g. g IN ts ==> g y = y} IN
            finite_galois_subfields(subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "conj"))))) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o
    check (fun th -> concl th = `(e:A->bool) subfield_of k`)) THEN
  SUBGOAL_THEN
   `{y | y IN e /\ !g. g IN ts ==> g y = y} =
    e INTER fixed_field k (ts:(A->A)->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_FIXED_FIELD] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e INTER fixed_field k (ts:(A->A)->bool)) subfield_of k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `f:A->A`;
                   `subfield_generated k {}:A ring`; `k:A ring`]
      GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (I:A->A) (ring_carrier(subfield_generated k {})) SUBSET
    e INTER fixed_field k (ts:(A->A)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_I; SUBSET; IN_INTER; IN_FIXED_FIELD] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`I:A->A`; `f:A->A`;
                   `subfield_generated k {}:A ring`; `k:A ring`;
                   `y:A`] GALOIS_GROUP_FIXES) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `subfield_generated k e:A ring`;
                   `e INTER fixed_field k (ts:(A->A)->bool)`]
      FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `subfield_generated (subfield_generated k e)
        (e INTER fixed_field k (ts:(A->A)->bool)) =
      subfield_generated k (e INTER fixed_field k ts)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM SET_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e INTER fixed_field k (ts:(A->A)->bool)`]
    GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `e INTER fixed_field k (ts:(A->A)->bool)`]
    GALOIS_CORRESPONDENCE_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)] THEN
                       REWRITE_TAC[CONJUNCT2 th]) THEN
  X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_FIXED_FIELD] THEN
  X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  REMOVE_THEN "conj" (MP_TAC o SPECL [`f:A->A`; `g:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':A->A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`I:A->A`; `f:A->A`;
                 `subfield_generated k {}:A ring`; `k:A ring`]
    GALOIS_GROUP_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP PERMUTES_INVERSES th)])
  THEN ASM_SIMP_TAC[]);;
let GPD_MULT_LE_1 = prove
 (`!e:num f:num. 1 <= e /\ 1 <= f /\ e * f <= 1 ==> e = 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e:num) * f = 1` (fun th -> MESON_TAC[th; MULT_EQ_1]) THEN
  MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ x <= 1 ==> (x:num) = 1`) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC);;

let GPD_FIXED_SUBFIELD_UNRAMIFIED = prove
 (`!(k:A ring) l p P.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        l IN finite_galois_subfields(subfield_generated k {},k) I /\
        (!q v m g y. prime q /\ valuation_lies_over k (v,m) q /\
                     g IN group_carrier
                           (inertia_group(subfield_generated k {},k) I
                              (subring_generated k v) m) /\
                     y IN l
                     ==> g y = y) /\
        prime p /\ prime_ideal (ring_of_integers(subfield_generated k l)) P /\
        ring_of_num (subfield_generated k l) p IN P
        ==> ramification_index
             (integer_ring,ring_of_integers(subfield_generated k l))
             (ring_of_int(subfield_generated k l)) P = 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fix")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers(subfield_generated k l)) subring_of
    (k:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS_SUBRING; SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated k
     (ring_carrier(ring_of_integers(subfield_generated k l))) =
    ring_of_integers(subfield_generated (k:A ring) l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RINGS_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_OF_INTEGERS;
                CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_carrier(ring_of_integers(subfield_generated k l)):
                  A->bool`;
                 `P:A->bool`] VALUATION_SUBRING_DOMINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (b,m) p` ASSUME_TAC THENL
   [REWRITE_TAC[valuation_lies_over] THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    UNDISCH_TAC `ring_of_num (subfield_generated k l) p IN (P:A->bool)` THEN
    REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `b:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier
     (inertia_group(subfield_generated k {},subfield_generated k l) I
        (ring_of_integers(subfield_generated k l)) P) = {I:A->A}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `b:A->bool`; `m:A->bool`;
                   `l:A->bool`] QBAR_INERTIA_GROUP_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `m INTER ring_carrier(ring_of_integers(subfield_generated k l)) =
      (P:A->bool)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `b:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_SING;
                                                   NOT_IN_EMPTY] THEN
    X_GEN_TAC `t:A->A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `y:A` THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      REMOVE_THEN "fix" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `b:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `I:A->A` THEN
      REWRITE_TAC[FUN_EQ_THM; I_THM; COND_ID] THEN
      MP_TAC(ISPEC
       `inertia_group(subfield_generated k {},k) (I:A->A)
          (subring_generated k b) m` GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 INERTIA_GROUP)]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0(subfield_generated k l):A})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `ring_of_num (subfield_generated k l) p IN (P:A->bool)` THEN
    ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; RING_OF_NUM_EQ_0;
                    RING_CHAR_SUBFIELD_GENERATED;
                    DIVIDES_ZERO] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated k {}:A ring) /\
    ring_homomorphism(subfield_generated k {},subfield_generated k l)
                     (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
      check (fun th -> can (term_match [] `finite_extension(a,b) (h:A->A)`)
                        (concl th))) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`; `I:A->A`; `P:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`; `p0:A->bool`; `P:A->bool`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`; `I:A->A`; `p0:A->bool`;
                 `P:A->bool`] NUMBER_FIELD_RAMIFICATION_INDEX_TOWER_Q) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`subfield_generated k {}:A ring`; `p0:A->bool`;
                 `p:num`] NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS_Q) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD; PRIME_SUBFIELD_SUBFIELD_GENERATED]
  THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated k {}:A ring`;
                   `subfield_generated k l:A ring`; `I:A->A`; `p0:A->bool`;
                   `P:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM RING_OF_INT_OF_NUM;
                RING_OF_INT_IN_RING_OF_INTEGERS] THEN
    UNDISCH_TAC `ring_of_num (subfield_generated k l) p IN (P:A->bool)` THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_SUBFIELD_GENERATED];
    DISCH_THEN(ACCEPT_TAC o MATCH_MP GPD_MULT_LE_1)]);;
let GPD_QBAR_INERTIA_FIXED = prove
 (`!(k:A ring) x.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        x IN ring_carrier k /\
        (!q v m g. prime q /\ valuation_lies_over k (v,m) q /\
                   g IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m)
                   ==> g x = x)
        ==> x IN ring_carrier(subfield_generated k {})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fx")))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `x:A`] FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `ts = {g:A->A | ?q v m.
           prime q /\ valuation_lies_over (k:A ring) (v,m) q /\
           g IN group_carrier
                 (inertia_group(subfield_generated k {},k) I
                    (subring_generated k v) m)}` THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `ts:(A->A)->bool`]
    GPD_FIXED_SUBFIELD_GALOIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "ts" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MESON_TAC[QGD_INERTIA_GALOIS];
      MAP_EVERY X_GEN_TAC [`f:A->A`; `g:A->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `v:A->bool`
         (X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC)))) THEN
      MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `m:A->bool`;
                     `f:A->A`; `g:A->A`] GPD_INERTIA_CONJUGATE) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `l = {y:A | y IN e /\ !g. g IN ts ==> g y = y}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN l` ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN EXPAND_TAC "ts" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q v m g y. prime q /\ valuation_lies_over (k:A ring) (v,m) q /\
                g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                y IN l
                ==> g y = y`
  (LABEL_TAC "lfix") THENL
   [EXPAND_TAC "l" THEN EXPAND_TAC "ts" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `extension_degree(subfield_generated k {},
                     subfield_generated k l) (I:A->A) = 1`
  MP_TAC THENL
   [MP_TAC(ISPEC `subfield_generated k l:A ring`
      NUMBER_FIELD_RAMIFIED_PRIME_EXISTS) THEN
    ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `P:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:A->bool`; `p:num`; `P:A->bool`]
      GPD_FIXED_SUBFIELD_UNRAMIFIED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC
     `1 < ramification_index
            (integer_ring,ring_of_integers (subfield_generated k l))
            (ring_of_int (subfield_generated (k:A ring) l)) P` THEN
    ASM_REWRITE_TAC[LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `subfield_generated k l:A ring`] EXTENSION_DEGREE_EQ_1) THEN
  ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; IMAGE_I] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Galois-fixed points: an action on points that is trivial on inertia at    *)
(* every prime is trivial.                                                   *)
(* ------------------------------------------------------------------------- *)

let GPD_QBAR_INERTIA_FIXED_GALOIS = prove
 (`!(k:A ring) x f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        x IN ring_carrier k /\
        (!q v m g. prime q /\ valuation_lies_over k (v,m) q /\
                   g IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m)
                   ==> g x = x) /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> f x = x`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`] GPD_QBAR_INERTIA_FIXED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `x:A`] GALOIS_GROUP_FIXES) THEN
  ASM_REWRITE_TAC[I_THM]);;

let EC_GALOIS_FIXED_OF_UNRAMIFIED = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 n s.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ~(n = 0) /\ s SUBSET ec_tors (k,h a1,h a2,h a3,h a4,h a6) n /\
        (!q v m g R.
             prime q /\ valuation_lies_over k (v,m) q /\
             g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m) /\
             R IN s
             ==> ec_map g R = R)
        ==> !g R. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                  R IN s
                  ==> ec_map g R = R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ur" o check (is_forall o concl)) THEN
  SUBGOAL_THEN `ring_char(k:A ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
      RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; option_INJ;
              PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `s SUBSET ec_tors (k,h a1,h a2,h a3,h a4,(h:real->A) a6) n` THEN
    REWRITE_TAC[SUBSET; ec_tors; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `SOME(x:A,y:A)`) THEN
    ASM_REWRITE_TAC[ec_curve] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q v m g'. prime q /\ valuation_lies_over (k:A ring) (v,m) q /\
               g' IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m)
               ==> g' x = (x:A) /\ g' y = (y:A)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "ur" (MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`;
                                      `g':A->A`; `SOME(x:A,y:A)`]) THEN
    ASM_REWRITE_TAC[ec_map; option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC GPD_QBAR_INERTIA_FIXED_GALOIS THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A subgroup of Gal(k/k0) containing all inertia groups and an open         *)
(* subgroup is the whole group (Krull topology: open subgroups are closed,   *)
(* and a closed subgroup is the Galois group over its fixed field).          *)
(* ------------------------------------------------------------------------- *)

let GPD_QBAR_SUBGROUP_INERTIA = prove
 (`!(k:A ring) N S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        N subgroup_of galois_group(subfield_generated k {},k) I /\
        FINITE S /\ S SUBSET ring_carrier k /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I) /\
             (!x. x IN S ==> g x = x)
             ==> g IN N) /\
        (!q v m g. prime q /\ valuation_lies_over k (v,m) q /\
                   g IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m)
                   ==> g IN N)
        ==> N = group_carrier
                 (galois_group(subfield_generated k {},k) I)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "in"))))))) THEN
  SUBGOAL_THEN
   `closed_in (krull_topology(subfield_generated k {},k) (I:A->A))
              N`
  MP_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
    EXISTS_TAC `galois_group(subfield_generated k {},k) (I:A->A)` THEN
    ASM_REWRITE_TAC[TOPOLOGICAL_GROUP_KRULL_TOPOLOGY] THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `N:(A->A)->bool`]
      OPEN_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `S:A->bool` THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `N:(A->A)->bool`]
    CLOSED_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `fixed_field k (N:(A->A)->bool) =
    ring_carrier(subfield_generated k {})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_FIXED_FIELD] THEN X_GEN_TAC `x:A` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC GPD_QBAR_INERTIA_FIXED THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REMOVE_THEN "in" MATCH_MP_TAC THEN
      ASM_MESON_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
        X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`I:A->A`; `f:A->A`;
                       `subfield_generated k {}:A ring`;
                       `k:A ring`; `x:A`] GALOIS_GROUP_FIXES) THEN
        ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]]];
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois elements acting trivially on t modulo a subgroup s form a      *)
(* subgroup (abstract groups).                                               *)
(* ------------------------------------------------------------------------- *)

let GPD_GROUP_DIFF = prove
 (`!(G:B group) a x y.
        a IN group_carrier G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_mul G a (group_inv G y))
                        (group_mul G y (group_inv G x)) =
            group_mul G a (group_inv G x) /\
            group_inv G (group_mul G x (group_inv G y)) =
            group_mul G y (group_inv G x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_RULE
   `group_mul (G:B group) (group_mul G a (group_inv G y))
                          (group_mul G y (group_inv G x)) =
    group_mul G a (group_inv G x)`;
               GROUP_RULE
   `group_inv (G:B group) (group_mul G x (group_inv G y)) =
    group_mul G y (group_inv G x)`]);;

let GPD_DIFF_SUBGROUP = prove
 (`!(G:A group) (E:B group) act s t.
        s subgroup_of E /\ t SUBSET group_carrier E /\
        (!g x. g IN group_carrier G /\ x IN t ==> act g x IN t) /\
        (!x. x IN t ==> act (group_id G) x = x) /\
        (!g1 g2 x. g1 IN group_carrier G /\ g2 IN group_carrier G /\ x IN t
                   ==> act (group_mul G g1 g2) x = act g1 (act g2 x))
        ==> {g | g IN group_carrier G /\
                 !x. x IN t ==> group_mul E (act g x) (group_inv E x) IN s}
            subgroup_of G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "id")
    (LABEL_TAC "comp"))))) THEN
  REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:B. x IN t ==> x IN group_carrier E` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN
  SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL_RINV];
    X_GEN_TAC `g:A` THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:A->B->B) g (act (group_inv G g) x) = x`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(act:A->B->B) (group_mul G g (group_inv G g)) x`
      THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "comp" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[GROUP_INV];
        ASM_SIMP_TAC[GROUP_MUL_RINV]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(act:A->B->B) (group_inv G g) x IN t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ABBREV_TAC `y = (act:A->B->B) (group_inv G g) x` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(act:A->B->B) g`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`E:B group`; `x:B`; `x:B`; `y:B`] GPD_GROUP_DIFF) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g1:A`; `g2:A`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(act:A->B->B) g2 x IN t` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `y = (act:A->B->B) g2 x` THEN
    MP_TAC(ISPECL [`E:B group`; `(act:A->B->B) g1 y`; `x:B`; `y:B`]
      GPD_GROUP_DIFF) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (term_match [] `!x y. x IN s /\ y IN s ==>
                                group_mul (E:B group) x y IN s`)
          (concl th))) THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "y" THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The action on E[n] modulo a subgroup s: trivial on inertia implies        *)
(* trivial.                                                                  *)
(* ------------------------------------------------------------------------- *)

let EC_GALOIS_QUOTIENT_FIXED_OF_UNRAMIFIED = prove
 (`!(k:A ring) h a1 a2 a3 a4 a6 n s.
        algebraically_closed_field k /\
        galois_extension(subfield_generated k {},k) I /\
        ring_monomorphism(rational_field,k) h /\
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        ~(n = 0) /\
        s subgroup_of ec_group(k,h a1,h a2,h a3,h a4,h a6) /\
        s SUBSET ec_tors (k,h a1,h a2,h a3,h a4,h a6) n /\
        (!g R. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               R IN s
               ==> ec_map g R IN s) /\
        (!q v m g R.
             prime q /\ valuation_lies_over k (v,m) q /\
             g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m) /\
             R IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n
             ==> ec_add (k,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                   (ec_neg (k,h a1,h a2,h a3,h a4,h a6) R) IN s)
        ==> !g R. g IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                  R IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n
                  ==> ec_add (k,h a1,h a2,h a3,h a4,h a6) (ec_map g R)
                        (ec_neg (k,h a1,h a2,h a3,h a4,h a6) R) IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ur" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "inertia_group"
                             with Failure _ -> false)) (concl th))) THEN
  SUBGOAL_THEN `field(k:A ring) /\ ring_char k = 0` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
      RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    QGA_RATIONAL_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                 `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] GALOIS_GROUP_RATIONAL) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g R. g IN group_carrier
                (galois_group(subfield_generated k {},k) I) /\
          R IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n
          ==> ec_map g R IN
              ec_tors (k,h a1,h a2,h a3,h a4,(h:real->A) a6) n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `a1:real`;
                   `a2:real`; `a3:real`; `a4:real`; `a6:real`; `n:num`;
                   `g:A->A`] EC_GALOIS_GROUP_EC_MAP_TORS) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ec_tors (k,h a1,h a2,h a3,h a4,(h:real->A) a6) n) /\
    (!R. R IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n
         ==> ec_curve (k,h a1,h a2,h a3,h a4,h a6) R) /\
    (!x y. SOME(x,y) IN ec_tors (k,h a1,h a2,h a3,h a4,h a6) n
           ==> x IN ring_carrier k /\ y IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                   `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                   `n:num`] EC_TORSION_CARD_LE) THEN
    ASM_REWRITE_TAC[GSYM ec_tors] THEN SIMP_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                 `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`]
    EC_GROUP_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `tt = ec_tors (k,h a1,h a2,h a3,h a4,(h:real->A) a6) n` THEN
  MP_TAC(ISPECL [`galois_group(subfield_generated k {},k) (I:A->A)`;
                 `ec_group(k,h a1,h a2,h a3,h a4,(h:real->A) a6)`;
                 `ec_map:(A->A)->(A#A)option->(A#A)option`;
                 `s:(A#A)option->bool`; `tt:(A#A)option->bool`]
    GPD_DIFF_SUBGROUP) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      REWRITE_TAC[IN] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; I_THM];
      REWRITE_TAC[EC_MAP_COMPOSE]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `{g | g IN group_carrier
                (galois_group(subfield_generated k {},k) I) /\
          !x. x IN tt
              ==> ec_add (k,h a1,h a2,h a3,h a4,h a6) (ec_map g x)
                    (ec_neg (k,h a1,h a2,h a3,h a4,(h:real->A) a6) x) IN s}`;
    `IMAGE FST {z:A#A | SOME z IN tt} UNION IMAGE SND {z:A#A | SOME z IN tt}`]
   GPD_QBAR_SUBGROUP_INERTIA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN
      SUBGOAL_THEN `FINITE {z:A#A | SOME z IN tt}` ASSUME_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE_INJ THEN ASM_REWRITE_TAC[option_INJ];
        ASM_SIMP_TAC[FINITE_IMAGE]];
      REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  FORALL_PAIR_THM] THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ec_map (g:A->A) R = R` SUBST1_TAC THENL
       [UNDISCH_TAC `(R:(A#A)option) IN tt` THEN
        SPEC_TAC(`R:(A#A)option`,`R:(A#A)option`) THEN
        REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map] THEN
        MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
        REWRITE_TAC[option_INJ; PAIR_EQ] THEN CONJ_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM; EXISTS_PAIR_THM] THEN
        ASM_SMT_TAC[FST; SND];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `(h:real->A) a1`; `(h:real->A) a2`;
                     `(h:real->A) a3`; `(h:real->A) a4`; `(h:real->A) a6`;
                     `R:(A#A)option`; `R:(A#A)option`] EC_ADD_NEG_EQ_NONE) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      UNDISCH_TAC
       `s subgroup_of ec_group(k,h a1,h a2,h a3,h a4,(h:real->A) a6)` THEN
      ASM_SIMP_TAC[subgroup_of];
      MAP_EVERY X_GEN_TAC [`q:num`; `v:A->bool`; `m:A->bool`; `g:A->A`] THEN
      STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[QGD_INERTIA_GALOIS]; ALL_TAC] THEN
      X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
      REMOVE_THEN "ur" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecgalq2_iface;;
type_invention_error := ellport_ecgalq2_tie;;
