(* ========================================================================= *)
(* The converse statement: for E over Z semistable at an odd prime p and not *)
(* peu ramifiee there, the residual representation is not flat at p after    *)
(* any base change of its coefficients to a finite field. With               *)
(* EC_GALOIS_REP_FLAT_AT_SEMISTABLE_BASE_CHANGE this is the iff.             *)
(*                                                                           *)
(*   flatness after the base change descends to F_p along the injective      *)
(*   coefficient map (GALOIS_REP_FLAT_AT_JOINT), so E[p] is a flat Galois    *)
(*   module over Z_(p) (CVW_FLAT_TORS)                                       *)
(*   FLAT_GALOIS_MODULE_CYCLOTOMIC_UNIT_KUMMER, with the cyclotomic          *)
(*   displacement on E[p], gives every point of E[p] a unit Kummer witness   *)
(*   at every place over p (EC_GALOIS_REP_FLAT_KUMMER_WITNESS)               *)
(*   TATE_UNIT_KUMMER, at the place of an embedding of k into an algebraic   *)
(*   closure of Q_p, moves a point with any such witness when p does not     *)
(*   divide v_p(Delta) (EC_GALOIS_REP_NOT_FLAT_AT_NOT_PEU_RAMIFIEE)          *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 5 theorems of this file are kept.    *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "FLT/ectateshape.ml";;
let ecflatconv_tie = !type_invention_error;;
let ecflatconv_hide =
  filter (fun c -> can get_const_type c && not(is_hidden c))
         ["V"; "Z"; "PI"; "FV"];;
type_invention_error := false;;
do_list hide_constant ecflatconv_hide;;
needs "FLT/flatkummer.ml";;
do_list unhide_constant ecflatconv_hide;;
type_invention_error := ecflatconv_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecflatconv_iface = !the_interface;;
let ellport_ecflatconv_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Flatness after a base change, and the unit Kummer witness.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Flatness of the residual representation after a base change              *)
(* iota : Z/p -> kk of its coefficients to a finite field gives flatness of  *)
(* E[p] itself: descend to F_p along iota (GALOIS_REP_FLAT_AT_JOINT, iota is *)
(* injective), then EC_GALOIS_REP_FLAT_AT_MODULE with the integer model in   *)
(* the rational form.                                                        *)
(* ------------------------------------------------------------------------- *)

let CVW_FLAT_TORS = prove
 (`!(k:A ring) (kk:K ring) iota A1 A2 A3 A4 A6 p P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ field kk /\ FINITE(ring_carrier kk) /\
        ring_homomorphism(integer_mod_ring p,kk) iota /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,
                          ring_of_int k A3,ring_of_int k A4,
                          ring_of_int k A6) p (P,Q) /\
        galois_rep_flat_at (subfield_generated k {},k) I
             kk {ring_0 kk}
             (\g. ring_matrix_map iota
                   (ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,
                                   ring_of_int k A3,ring_of_int k A4,
                                   ring_of_int k A6)
                     p (P,Q) g)) p
        ==> flat_galois_module
             (subring_generated k (rat_localized_at k p),k) (\x. x)
             (subgroup_generated
               (ec_group(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                           ring_of_int k A4,ring_of_int k A6))
               (ec_tors(k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) p))
             (\g. ec_map g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RATIONAL_FIELD_EMBEDDING_CHAR_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `real_of_int A1`;
                 `real_of_int A2`; `real_of_int A3`; `real_of_int A4`;
                 `real_of_int A6`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] EC_GALOIS_REP_FLAT_AT_MODULE) THEN
  ASM_REWRITE_TAC[RATIONAL_REAL_OF_INT; QGF_DISC_INT] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`k:A ring`; `kk:K ring`; `A1:int`; `A2:int`; `A3:int`;
                 `A4:int`; `A6:int`; `p:num`; `P:(A#A)option`;
                 `Q:(A#A)option`] FSA_REP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `integer_mod_ring p`; `{ring_0(integer_mod_ring p)}`;
    `kk:K ring`; `{ring_0(kk:K ring)}`;
    `kk:K ring`; `{ring_0(kk:K ring)}`; `iota:int->K`; `iota:int->K`;
    `ec_galois_rep (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                    ring_of_int k A4,ring_of_int (k:A ring) A6) p
                   (P:(A#A)option,Q)`; `p:num`]
   GALOIS_REP_FLAT_AT_JOINT) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`integer_mod_ring p`; `kk:K ring`; `iota:int->K`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FIELD_IMP_NONTRIVIAL_RING] THEN
    DISCH_TAC THEN X_GEN_TAC `x:int` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `kk:K ring`; `iota:int->K`;
                   `x:int`] RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL
     [`ring_carrier(quotient_ring (integer_mod_ring p)
                     {ring_0(integer_mod_ring p)})`;
      `ring_carrier(integer_mod_ring p)`] CARD_LE_FINITE) THEN
    ASM_SIMP_TAC[CARD_LE_QUOTIENT_RING; RING_IDEAL_0;
                 FINITE_INTEGER_MOD_RING; PRIME_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The converse statement.                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Not peu ramifiee: if no factorization Delta = p^(p e) D with p not        *)
(* dividing D exists, p does not divide the p-adic valuation of Delta.       *)
(* ------------------------------------------------------------------------- *)

let CVN_INDEX_NOT_MULTIPLE = prove
 (`!p (d:int).
        prime p /\ ~(d = &0) /\
        ~(?e D. d = (&p:int) pow (p * e) * D /\ ~((&p:int) divides D))
        ==> ~(p divides index p (num_of_int(abs d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[divides; NOT_EXISTS_THM] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`num_of_int(abs d)`; `p:num`] INDEX_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
  SUBGOAL_THEN `&(num_of_int(abs d)) = abs(d:int)` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(num_of_int(abs d) = 0) /\ ~(p = 1)`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(d:int = &0)` THEN INT_ARITH_TAC;
      ASM_MESON_TAC[PRIME_1]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    is_exists(dest_neg(concl th)))) THEN
  REWRITE_TAC[] THEN EXISTS_TAC `e:num` THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (INT_ARITH
   `(a:int) = abs d ==> d = a \/ d = --a`)) THENL
   [EXISTS_TAC `&m:int` THEN ASM_REWRITE_TAC[GSYM num_divides];
    EXISTS_TAC `--(&m:int)` THEN
    ASM_REWRITE_TAC[INT_DIVIDES_RNEG; GSYM num_divides] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The converse statement.                                                   *)
(* ------------------------------------------------------------------------- *)

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecflatconv_iface;;
type_invention_error := ellport_ecflatconv_tie;;
