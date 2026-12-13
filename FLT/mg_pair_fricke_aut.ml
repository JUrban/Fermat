(* ========================================================================= *)
(* The Fricke automorphism of the function field of X_H(N) over an algebraic *)
(* closure of the rationals.                                                 *)
(*                                                                           *)
(* Let k be an algebraically closed field, algebraic over the rationals,     *)
(* with an embedding iota into the complex numbers, and let W be the matrix  *)
(* (0 -1; N 0). The slash by W keeps the modular forms of Gamma_H(N), and    *)
(* the slash of a form with rational q-expansion is a combination, with      *)
(* coefficients in iota(k), of forms with integral q-expansions. So the map  *)
(* f/g |-> (f|W)/(g|W) on ratios of forms, an involution of the field of     *)
(* modular functions of Gamma_H(N) inside the complex Laurent series, keeps  *)
(* the image under iota of the q-expansion function field of Gamma_H(N) over *)
(* k and is there an automorphism over k: FRICKE_AUT_EXISTS. An automorphism *)
(* sg of k that acts on the N-th roots of unity as z |-> z^c carries it to   *)
(* its composite with the diamond automorphism of c: FRICKE_AUT_GALOIS.      *)
(*                                                                           *)
(* The general lemma FIELD_INVOLUTION_PULLBACK_SUBFIELD_GENERATED: an        *)
(* involution p of a subfield s of a field L' that maps the images of the    *)
(* generators of a subfield F of L under an embedding j : L -> L' into j(F)  *)
(* pulls back to an involutive automorphism of F.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 30 theorems of this file are kept.  *)

let mg_pair_fricke_aut_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ops_posdet.ml";;
needs "FLT/mg_ops_galois.ml";;
type_invention_error := true;;

let mg_pair_fricke_aut_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An algebraic closure of the rationals is a field in the setting of the    *)
(* theorems on Galois conjugates of q-coefficients.                          *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_OVER_PRIME_SUBFIELD_OF_RATIONAL = prove
 (`!(k:A ring) (h:real->A) x.
        algebraic_extension(rational_field,k) h /\ x IN ring_carrier k
        ==> algebraic_over(subfield_generated k {},k) I x`,
  REWRITE_TAC[algebraic_extension; field_extension] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ALGEBRAIC_OVER_RANGE] THEN
  ASM_SIMP_TAC[GSYM ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED;
               FIELD_EXTENSION_REFL] THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  SUBGOAL_THEN
   `subfield_generated rational_field {} =
    rational_field`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
    REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]);;

let QBAR_SETTING_ALGEBRAIC_CLOSURE_RATIONAL = prove
 (`!(k:B ring) (h:real->B).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h
     ==> qbar_setting k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC; algebraic_extension;
                  FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
      RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
    ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
    REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED; REAL_RING_CHAR];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_PRIME_SUBFIELD_OF_RATIONAL THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An involution of a subfield, pulled back along an embedding to a          *)
(* generated subfield.                                                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_INVOLUTION_PULLBACK_SUBFIELD_GENERATED = prove
 (`!(L:A ring) (L':B ring) (j:A->B) s p gens.
     field L /\ field L' /\ ring_homomorphism (L,L') j /\
     s subfield_of L' /\
     (!x. x IN s ==> p x IN s) /\
     (!x y. x IN s /\ y IN s
            ==> p(ring_add L' x y) = ring_add L' (p x) (p y) /\
                p(ring_mul L' x y) = ring_mul L' (p x) (p y)) /\
     p(ring_1 L') = ring_1 L' /\
     (!x. x IN s ==> p(p x) = x) /\
     (!x. x IN ring_carrier L /\ x IN gens
          ==> j x IN s /\
              ?y. y IN ring_carrier(subfield_generated L gens) /\
                  j y = p(j x))
     ==> ?w. ring_isomorphism
              (subfield_generated L gens,subfield_generated L gens) w /\
             (!x. x IN ring_carrier(subfield_generated L gens)
                  ==> w x IN ring_carrier(subfield_generated L gens) /\
                      j x IN s /\ j(w x) = p(j x) /\ w(w x) = x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pin") (CONJUNCTS_THEN2 (LABEL_TAC "pam")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pp")
     (LABEL_TAC "gen"))))))))) THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier L /\ y IN ring_carrier L /\ (j:A->B) x = j y
          ==> x = y`
  (LABEL_TAC "inj") THENL
   [MP_TAC(ISPECL [`L:A ring`; `L':B ring`; `j:A->B`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[ring_monomorphism] THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 L:A`) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subring_of; SUBSET] o
    MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN `(p:B->B) (ring_0 L') = ring_0 L'` ASSUME_TAC THENL
   [SUBGOAL_THEN `(p:B->B) (ring_0 L') IN ring_carrier L'` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add L' ((p:B->B) (ring_0 L')) (p (ring_0 L')) = p (ring_0 L')`
    MP_TAC THENL
     [USE_THEN "pam" (MP_TAC o SPECL [`ring_0 L':B`; `ring_0 L':B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_ADD_LZERO THEN REWRITE_TAC[RING_0];
      ASM_SIMP_TAC[RING_ADD_EQ_RIGHT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s ==> (p:B->B)(ring_neg L' x) = ring_neg L' (p x)`
  (LABEL_TAC "pneg") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_LNEG_UNIQUE THEN
    REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
    USE_THEN "pam" (MP_TAC o SPECL [`x:B`; `ring_neg L' x:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    SUBGOAL_THEN `ring_add L' (x:B) (ring_neg L' x) = ring_0 L'`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_RNEG THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s /\ ~(x = ring_0 L')
        ==> (p:B->B)(ring_inv L' x) = ring_inv L' (p x)`
  (LABEL_TAC "pinv") THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_RINV_UNIQUE THEN
    SUBGOAL_THEN `ring_inv L' (x:B) IN s` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
    REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
    USE_THEN "pam" (MP_TAC o SPECL [`x:B`; `ring_inv L' x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    SUBGOAL_THEN `ring_mul L' (x:B) (ring_inv L' x) = ring_1 L'`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(subfield_generated (L:A ring) gens)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (L:A ring) gens) subfield_of L`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subring_of; SUBSET] o
    MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MP_TAC(ISPECL [`L:A ring`; `L':B ring`; `j:A->B`]
    FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subfield_generated (L:A ring) gens)
        ==> (j:A->B) x IN s /\
            ?y. y IN ring_carrier(subfield_generated L gens) /\
                j y = p(j x)`
  (LABEL_TAC "main") THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INDUCT THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_0 L:A` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_1 L:A` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_neg L (y:A)` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)))) THEN
      SUBGOAL_THEN `~((j:A->B) x = ring_0 L')` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv L' ((j:A->B) x) IN s` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_inv L (y:A)` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBFIELD_INV]; ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC))
        (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC))))) THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_add L (y1:A) y2` THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC))
        (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC))))) THEN
      ASM_SIMP_TAC[] THEN EXISTS_TAC `ring_mul L (y1:A) y2` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `wf = \x:A. @y. y IN ring_carrier(subfield_generated L gens) /\
                   (j:A->B) y = p(j x)` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subfield_generated (L:A ring) gens)
        ==> (wf:A->A) x IN ring_carrier(subfield_generated L gens) /\
            (j:A->B)(wf x) = p(j x)`
  (LABEL_TAC "wf") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "wf" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subfield_generated (L:A ring) gens)
        ==> (wf:A->A)(wf x) = x`
  (LABEL_TAC "wfwf") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subfield_generated (L:A ring) gens,subfield_generated L gens)
     (wf:A->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM; CONJUNCT2 SUBFIELD_GENERATED] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      USE_THEN "inj" MATCH_MP_TAC THEN
      REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN
      REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN
      REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `wf:A->A` THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC `wf:A->A` THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coefficient maps of q-expansion function fields over a field k embedded   *)
(* by iota into the complex numbers (the forms of                            *)
(* LAURENT_COEFFMAP_CX_INTEGRAL_RATIO and                                    *)
(* QEXP_FUNCTION_FIELD_C_COEFFMAP_CX_RATIO for any such k).                  *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_COEFFMAP = prove
 (`!(k:A ring) (k':B ring) (k'':C ring) (h:A->B) (h':B->C) z.
        field k /\ field k' /\ field k'' /\
        ring_homomorphism(k,k') h /\ ring_homomorphism(k',k'') h' /\
        z IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k',k'') h' (laurent_coeffmap (k,k') h z) =
            laurent_coeffmap (k,k'') (h' o h) z`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[laurent_coeffmap] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`;
                 `z:((1->num)->A)#((1->num)->A)->bool`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[laurent_coeffmap; o_THM] THEN SIMP_TAC[]);;

let LAURENT_COEFFMAP_LAURENT_EMBED = prove
 (`!(k:A ring) (k':B ring) (h:A->B) s.
     field k /\ field k' /\ ring_homomorphism(k,k') h /\
     s IN ring_carrier(powser_ring k (:1))
     ==> laurent_coeffmap (k,k') h (laurent_embed k s) =
         laurent_embed k' (\m. h(s m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\m. (h:A->B)(s m)) IN ring_carrier(powser_ring k' (:1))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(s:(1->num)->A) IN ring_carrier(powser_ring k (:1))` THEN
    REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV] THEN
    REWRITE_TAC[ring_powerseries] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k':B ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[LRF_EMBED; LAURENT_COEFFMAP; LAURENT_COEFF_EMBED] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[coeff] THEN
  ASM_MESON_TAC[RING_HOMOMORPHISM_0]);;

let LAURENT_COEFFMAP_INTEGRAL_RATIO = prove
 (`!(k:B ring) (iota:B->complex) (f:complex->complex) gg pf pg.
     field k /\ ring_homomorphism (k,complex_ring) iota /\
     is_integral_qexp f pf /\ is_integral_qexp gg pg /\
     ~(int_series_c k pg = ring_0 (laurent_field k))
     ==> ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
         laurent_coeffmap (k,complex_ring) iota
          (ring_div (laurent_field k)
            (int_series_c k pf) (int_series_c k pg)) =
         ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)))
          (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) gg (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p:(1->num)->int. int_series_c (k:B ring) p IN
                  ring_carrier(laurent_field k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. laurent_coeffmap (k:B ring,complex_ring) iota (int_series_c k p) =
        int_series_c complex_ring p`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_INT_SERIES_C THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `int_series_c complex_ring pf =
      laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) /\
    int_series_c complex_ring pg =
      laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one)) =
      ring_0 (laurent_field complex_ring))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    UNDISCH_TAC `~(int_series_c (k:B ring) pg =
                   ring_0 (laurent_field k))` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (k:B ring)`; `laurent_field complex_ring`;
                 `laurent_coeffmap (k:B ring,complex_ring) iota`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_SIMP_TAC[LAURENT_FIELD]);;

let QEXP_FUNCTION_FIELD_C_COEFFMAP_RATIO = prove
 (`!(k:B ring) (iota:B->complex) G s x.
     field k /\ ring_homomorphism (k,complex_ring) iota /\
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
     s = {x | ?w f gg. modular_form w G f /\ modular_form w G gg /\
                       ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                       x = ring_div (laurent_field complex_ring)
                            (laurent_embed complex_ring
                              (\m:1->num. qcoefficient (&1) f (m one)))
                            (laurent_embed complex_ring
                              (\m:1->num. qcoefficient (&1) gg (m one)))} /\
     x IN ring_carrier(qexp_function_field_c k G)
     ==> laurent_coeffmap (k,complex_ring) iota x IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:mat2->bool`;
    `s:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
    FORM_RATIOS_C_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "sdef" o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "s")) THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> try fst(dest_const t) = "subfield_of"
                                with Failure _ -> false)) (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[subfield_of; subring_of; SUBSET] th)
    else NO_TAC) THEN
  SUBGOAL_THEN `field(laurent_field (k:B ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  MP_TAC(ISPECL [`laurent_field (k:B ring)`; `laurent_field complex_ring`;
                 `laurent_coeffmap (k:B ring,complex_ring) iota`]
    FIELD_HOMOMORPHISM_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:B ring) G) SUBSET
    {y | y IN ring_carrier(laurent_field k) /\
         laurent_coeffmap (k,complex_ring) iota y IN s}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:(((1->num)->B)#((1->num)->B)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      MP_TAC(ISPEC `k:B ring` LAURENT_CONST) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`; `c:B`]
        LAURENT_COEFFMAP_CONST) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
      X_GEN_TAC `y:(((1->num)->B)#((1->num)->B)->bool)` THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
        (X_CHOOSE_THEN `gg:complex->complex` (X_CHOOSE_THEN
         `pf:(1->num)->int` (X_CHOOSE_THEN `pg:(1->num)->int`
          STRIP_ASSUME_TAC))))) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        try fst(dest_var(lhs(concl th))) = "y" with Failure _ -> false)) THEN
      MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`; `f:complex->complex`;
                     `gg:complex->complex`;
                     `pf:(1->num)->int`; `pg:(1->num)->int`]
        LAURENT_COEFFMAP_INTEGRAL_RATIO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER];
        USE_THEN "sdef" (SUBST1_TAC o SYM) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC
         [`w:num`; `f:complex->complex`; `gg:complex->complex`] THEN
        ASM_REWRITE_TAC[]]];
    MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL; RING_INV] THEN
    ASM_SMT_TAC[IN_SUBFIELD_INV]]);;

(* ------------------------------------------------------------------------- *)
(* Four identities of fields.                                                *)
(* ------------------------------------------------------------------------- *)

let FIELD_EQ_DIV_MUL_SELF = prove
 (`!(r:A ring) a b.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r)
        ==> a = ring_div r (ring_mul r a b) b`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_DIV_MUL_SELF = prove
 (`!(r:A ring) a b.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r)
        ==> ring_mul r (ring_div r a b) b = a`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_ADD_MUL_DIV_MUL = prove
 (`!(r:A ring) a b d y.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        d IN ring_carrier r /\ y IN ring_carrier r /\ ~(d = ring_0 r)
        ==> ring_mul r (ring_add r (ring_mul r a (ring_div r b d)) y) d =
            ring_add r (ring_mul r a b) (ring_mul r y d)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_DIV_MUL_MUL_SELF = prove
 (`!(r:A ring) a b d.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        d IN ring_carrier r /\ ~(b = ring_0 r) /\ ~(d = ring_0 r)
        ==> ring_div r a b = ring_div r (ring_mul r a d) (ring_mul r b d)`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Fricke matrix W = (0 -1; N 0) and its adjugate.                       *)
(* ------------------------------------------------------------------------- *)

let FRICKE_MAT_DET_POS = prove
 (`!N. ~(N = 0)
       ==> &0 <
           ring_matrix_det integer_ring (ring_mat2 (&0) (-- &1) (&N) (&0)) /\
           &0 <
               ring_matrix_det integer_ring
                   (mat2_adj (ring_mat2 (&0) (-- &1) (&N) (&0)))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MAT2_DET_ADJ; INTEGER_MATRIX_DET_MAT2] THEN
  SUBGOAL_THEN `&0 < (&N:int)` MP_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC; INT_ARITH_TAC]);;

let SLASH_NEG_ID = prove
 (`!w (h:complex->complex) z.
     modular_slash (&w) (ring_mat2 (-- &1) (&0) (&0) (-- &1)) h z =
     inv((-- Cx(&1)) pow w) * h z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULAR_SLASH_NUM; AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2;
              int_of_num_th; int_neg_th; CX_NEG;
              COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID] THEN
  SUBGOAL_THEN `(-- Cx(&1) * z) / -- Cx(&1) = z`
   (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC COMPLEX_FIELD);;

let SLASH_FRICKE_ADJ = prove
 (`!w N (h:complex->complex) z.
     ~(N = 0) /\ z IN upper_halfplane
     ==> modular_slash (&w) (mat2_adj (ring_mat2 (&0) (-- &1) (&N) (&0))) h z =
         inv((-- Cx(&1)) pow w) *
         modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0)) h z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SLASH_NEG_ID] THEN
  MP_TAC(ISPECL [`w:num`; `(ring_mat2 (&0) (-- &1) (&N) (&0):mat2)`;
                 `(ring_mat2 (-- &1) (&0) (&0) (-- &1):mat2)`;
                 `h:complex->complex`;
                 `z:complex`] SLASH_MUL) THEN
  ASM_SIMP_TAC[FRICKE_MAT_DET_POS] THEN
  REWRITE_TAC[INTEGER_MATRIX_DET_MAT2; INTEGER_MATRIX_MUL_MAT2; mat2_adj] THEN
  ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[MAT2_EQ] THEN INT_ARITH_TAC);;

let MODULAR_FORM_GAMMAH_SLASH_FRICKE_ADJ = prove
 (`!w N Hs (h:complex->complex).
     ~(N = 0) /\ zmod_unit_subgroup N Hs /\ modular_form w (gammaH N Hs) h
     ==> modular_form w (gammaH N Hs)
          (modular_slash (&w) (mat2_adj (ring_mat2 (&0) (-- &1) (&N) (&0)))
           h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`w:num`; `gammaH N Hs`;
    `modular_slash (&w) (mat2_adj (ring_mat2 (&0) (-- &1) (&N) (&0):mat2))
        (h:complex->complex)`;
    `\z. inv((-- Cx(&1)) pow w) *
         modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
             (h:complex->complex) z`]
   MODULAR_FORM_EQ) THEN
  REWRITE_TAC[GAMMAH_SUBSET_SL2Z] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SLASH_FRICKE_ADJ]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC MODULAR_FORM_CMUL THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_FRICKE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A form whose q-expansion vanishes has vanishing slashes.                  *)
(* ------------------------------------------------------------------------- *)

let FORM_QCOEFF_ZERO_SLASH_POSDET = prove
 (`!G w gm (h:complex->complex).
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         &0 < ring_matrix_det integer_ring gm /\ modular_form w G h /\
     (!n. qcoefficient (&1) h n = Cx(&0))
     ==> !n. qcoefficient (&1) (modular_slash (&w) gm h) n = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> (h:complex->complex) z = Cx(&0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:complex->complex`; `\z:complex. Cx(&0)`]
      QEXP1_UHP_EQ) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`0`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MODULAR_FORM_CONST];
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01; FUN_EQ_THM] THEN
      ASM_REWRITE_TAC[COND_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (modular_slash (&w) gm (h:complex->complex)) =
    qcoefficient (&1) (\z. Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[SLASH_APPLY] THEN
    SUBGOAL_THEN `fractional_linear gm z IN upper_halfplane` ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    SIMP_TAC[QCOEFF_CONST; REAL_LT_01; COND_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The slash by the adjugate of W acts on ratios of forms as the slash by W. *)
(* ------------------------------------------------------------------------- *)

let FRICKE_ADJ_RATIO = prove
 (`!w N Hs (f:complex->complex) gg.
     ~(N = 0) /\ zmod_unit_subgroup N Hs /\
     modular_form w (gammaH N Hs) f /\ modular_form w (gammaH N Hs) gg /\
     ~(!n. qcoefficient (&1) gg n = Cx(&0))
     ==> ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
            (modular_slash (&w) (mat2_adj (ring_mat2 (&0) (-- &1) (&N) (&0)))
             f) (m one)))
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
            (modular_slash (&w) (mat2_adj (ring_mat2 (&0) (-- &1) (&N) (&0)))
             gg) (m one))) =
         ring_div (laurent_field complex_ring)
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
            (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0)) f) (m one)))
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
            (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0)) gg)
                (m one)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      gammaH N Hs` ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  MP_TAC(SPEC `N:num` FRICKE_MAT_DET_POS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!u. modular_form w (gammaH N Hs) u
        ==> modular_form w (gammaH N Hs)
             (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2) u) /\
            modular_form w (gammaH N Hs)
             (modular_slash (&w)
              (mat2_adj (ring_mat2 (&0) (-- &1) (&N) (&0):mat2))
              u)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORM_GAMMAH_SLASH_FRICKE;
                 MODULAR_FORM_GAMMAH_SLASH_FRICKE_ADJ];
    ALL_TAC] THEN
  MATCH_MP_TAC QEXP1_RATIO_EQ_CROSS THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
      MAP_EVERY EXISTS_TAC [`w:num`; `gammaH N Hs`] THEN
      ASM_SIMP_TAC[] THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
      EXISTS_TAC `gammaH N Hs` THEN ASM_SIMP_TAC[] THEN NO_TAC) THEN
  ASM_SIMP_TAC[SLASH_FRICKE_ADJ] THEN REPEAT STRIP_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The map on ratios of forms given by a slash, in the form with the         *)
(* denominators cleared.                                                     *)
(* ------------------------------------------------------------------------- *)

let FORM_RATIO_PULL_SPEC = prove
 (`!G gm p xx yy w (f:complex->complex) gg.
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
         &0 < ring_matrix_det integer_ring gm /\
     (!k h. modular_form k G h ==> modular_form k G (modular_slash (&k) gm h))
         /\
     (!w f gg. modular_form w G f /\ modular_form w G gg /\
               ~(!n. qcoefficient (&1) gg n = Cx(&0))
               ==> p (ring_div (laurent_field complex_ring)
                       (laurent_embed complex_ring
                         (\m:1->num. qcoefficient (&1) f (m one)))
                       (laurent_embed complex_ring
                         (\m:1->num. qcoefficient (&1) gg (m one)))) =
                   ring_div (laurent_field complex_ring)
                    (laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                       (m one)))
                    (laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg)
                       (m one)))) /\
     modular_form w G f /\ modular_form w G gg /\
     xx IN ring_carrier(laurent_field complex_ring) /\
     yy IN ring_carrier(laurent_field complex_ring) /\
     ring_mul (laurent_field complex_ring) xx
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one))) =
     laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) /\
     (~(!n. qcoefficient (&1) gg n = Cx(&0)) ==> yy = p xx)
     ==> ring_mul (laurent_field complex_ring) yy
          (laurent_embed complex_ring
            (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg) (m one)))
                =
         laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f) (m one))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mf") (CONJUNCTS_THEN2 (LABEL_TAC "pf")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "yp")))))))))) THEN
  SUBGOAL_THEN `field(laurent_field complex_ring)` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  ASM_CASES_TAC `!n. qcoefficient (&1) (gg:complex->complex) n = Cx(&0)` THENL
   [SUBGOAL_THEN `!n. qcoefficient (&1) (f:complex->complex) n = Cx(&0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LAURENT_EMBED_QCOEFF_EQ_0] THEN
      USE_THEN "eq" (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one)) =
        ring_0 (laurent_field complex_ring)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_EQ_0];
        ASM_SIMP_TAC[RING_MUL_RZERO]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm gg) (m one)) =
      ring_0 (laurent_field complex_ring) /\
      laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f) (m one)) =
      ring_0 (laurent_field complex_ring)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[LAURENT_EMBED_QCOEFF_EQ_0] THEN CONJ_TAC THEN
      MATCH_MP_TAC FORM_QCOEFF_ZERO_SLASH_POSDET THEN
      EXISTS_TAC `G:mat2->bool` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1) (modular_slash (&w) gm (gg:complex->complex)) n =
      Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `G:mat2->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "yp" (fun th -> SUBST1_TAC(MP th (ASSUME
    `~(!n. qcoefficient (&1) (gg:complex->complex) n = Cx(&0))`))) THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`;
    `xx:((1->num)->complex)#((1->num)->complex)->bool`;
    `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one))`]
   FIELD_EQ_DIV_MUL_SELF) THEN
  ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "pf" (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC FIELD_DIV_MUL_SELF THEN
  ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A combination, with coefficients in iota(k), of forms with integral       *)
(* q-expansions, over a form gg with integral q-expansion, is the image of   *)
(* an element of the q-expansion function field over k.                      *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_FORM_COMBINATION_QEXP = prove
 (`!(k:B ring) (iota:B->complex) G w (c:num->B)
    (gs:num->complex->complex) (ps:num->(1->num)->int) gg pg n.
     field k /\ ring_homomorphism (k,complex_ring) iota /\
     ring_mat2 (&1) (&1) (&0) (&1) IN G /\
     modular_form w G gg /\ is_integral_qexp gg pg /\
     ~(int_series_c k pg = ring_0 (laurent_field k)) /\
     (!i. i < n
          ==> c i IN ring_carrier k /\ modular_form w G (gs i) /\
              is_integral_qexp (gs i) (ps i))
     ==> ?y. y IN ring_carrier(qexp_function_field_c k G) /\
             ring_mul (laurent_field complex_ring)
              (laurent_coeffmap (k,complex_ring) iota y)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) gg (m one))) =
             laurent_embed complex_ring
              (\m:1->num. qcoefficient (&1)
                 (\z. vsum {i | i < n} (\i. iota(c i) * gs i z)) (m one))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  SUBGOAL_THEN
   `field(laurent_field (k:B ring)) /\ field(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:B ring) G) subfield_of
    laurent_field k`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subring_of; SUBSET] o
    MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPEC `k:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> laurent_const (k:B ring) a IN
            ring_carrier(qexp_function_field_c k G)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[IN_INTER; IN_UNION; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    DISJ1_TAC THEN EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one)) =
      ring_0 (laurent_field complex_ring))`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_EMBED_QCOEFF_EQ_0] THEN
    MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`; `gg:complex->complex`;
                   `gg:complex->complex`; `pg:(1->num)->int`;
                   `pg:(1->num)->int`] LAURENT_COEFFMAP_INTEGRAL_RATIO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0;
                CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
    EXISTS_TAC `ring_0 (laurent_field (k:B ring))` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_EMBED_QCOEFF_IN] THEN
    MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "all") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool`
    STRIP_ASSUME_TAC) THEN
  USE_THEN "all" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < n ==> modular_form w G ((gs:num->complex->complex) i)`
  ASSUME_TAC THENL [ASM_SMT_TAC[LT]; ALL_TAC] THEN
  SUBGOAL_THEN `{i | i = n \/ i < n} = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  MP_TAC(ISPECL
   [`\z:complex. iota((c:num->B) n) * (gs:num->complex->complex) n z`;
    `\z:complex. vsum {i | i < n}
        (\i. iota((c:num->B) i) * (gs:num->complex->complex) i z)`]
   (CONJUNCT1 LAURENT_EMBED_QCOEFF_ADD_CONST)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THEN
    MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC MODULAR_FORM_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC MODULAR_FORM_VSUM THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. (iota((c:num->B) n):complex)`;
    `(gs:num->complex->complex) n`] QEXP1_LAURENT_SERIES_MUL) THEN
  REWRITE_TAC[CONJUNCT2 LAURENT_EMBED_QCOEFF_ADD_CONST] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC QEXP1_MODULAR_FORM_TPOW THENL
     [MAP_EVERY EXISTS_TAC [`0`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[MODULAR_FORM_CONST];
      MAP_EVERY EXISTS_TAC [`w:num`; `G:mat2->bool`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_div (laurent_field (k:B ring))
      (int_series_c k (ps (n:num))) (int_series_c k pg) IN
    ring_carrier(qexp_function_field_c k G)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `G:mat2->bool`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    ASM_REWRITE_TAC[SUBSET; INT_FORM_RATIOS_C] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `(gs:num->complex->complex) n`; `gg:complex->complex`;
      `(ps:num->(1->num)->int) n`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_add (laurent_field (k:B ring))
     (ring_mul (laurent_field k) (laurent_const k (c (n:num)))
       (ring_div (laurent_field k)
         (int_series_c k (ps n)) (int_series_c k pg))) y` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`;
                 `(gs:num->complex->complex) n`; `gg:complex->complex`;
                 `(ps:num->(1->num)->int) n`; `pg:(1->num)->int`]
    LAURENT_COEFFMAP_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k:B ring,complex_ring) iota y IN
    ring_carrier(laurent_field complex_ring) /\
    laurent_const complex_ring (iota((c:num->B) n)) IN
    ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
      SIMP_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_COMPLEX_RING; RING_MUL;
               RING_ADD] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> t = `y:((1->num)->B)#((1->num)->B)->bool`))
        (lhs(concl th)))) THEN
  MATCH_MP_TAC FIELD_ADD_MUL_DIV_MUL THEN
  ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN]);;

(* ------------------------------------------------------------------------- *)
(* The ratio of the Fricke slashes of two forms of Gamma_H(N) with integral  *)
(* q-expansions is the image of an element of the function field over k.    *)
(* ------------------------------------------------------------------------- *)

let FRICKE_SLASH_RATIO_IN_QEXP_FIELD = prove
 (`!(k:B ring) (iota:B->complex) N Hs w (f:complex->complex) gg pf pg.
     qbar_setting k /\ ring_homomorphism (k,complex_ring) iota /\
     ~(N = 0) /\ zmod_unit_subgroup N Hs /\
     modular_form w (gammaH N Hs) f /\ modular_form w (gammaH N Hs) gg /\
     is_integral_qexp f pf /\ is_integral_qexp gg pg /\
     ~(int_series_c k pg = ring_0 (laurent_field k))
     ==> ?y. y IN ring_carrier(qexp_function_field_c k (gammaH N Hs)) /\
             laurent_coeffmap (k,complex_ring) iota y =
             ring_div (laurent_field complex_ring)
              (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
                (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0)) f)
                    (m one)))
              (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
                (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0)) gg)
                    (m one)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[QBAR_SETTING_ALGEBRAIC;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      gammaH N Hs` ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (k:B ring)) /\ field(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u pu. modular_form w (gammaH N Hs) u /\ is_integral_qexp u pu
           ==> ?y. y IN ring_carrier
                         (qexp_function_field_c (k:B ring) (gammaH N Hs)) /\
                   ring_mul (laurent_field complex_ring)
                    (laurent_coeffmap (k,complex_ring) iota y)
                    (laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) gg (m one))) =
                   laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
                    (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
                     u)
                        (m one))`
  (LABEL_TAC "comb") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`w:num`; `N:num`; `Hs:num->bool`; `u:complex->complex`;
                   `k:B ring`; `iota:B->complex`]
      EXISTS_SLASH_FRICKE_EQ_SUM_SMUL_OF_RATCAST_QEXPANSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
      EXISTS_TAC `real_of_int((pu:(1->num)->int) (\i:1. n))` THEN
      SIMP_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT] THEN
      ASM_SMT_TAC[IS_INTEGRAL_QEXP];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->B`
     (X_CHOOSE_THEN `gs:num->complex->complex`
      (X_CHOOSE_THEN `ps:num->(1->num)->int` STRIP_ASSUME_TAC)))) THEN
    MP_TAC(ISPECL
     [`k:B ring`; `iota:B->complex`; `gammaH N Hs`; `w:num`; `c:num->B`;
      `gs:num->complex->complex`; `ps:num->(1->num)->int`;
      `gg:complex->complex`; `pg:(1->num)->int`; `n:num`]
     INTEGRAL_FORM_COMBINATION_QEXP) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    AP_THM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "comb" (MP_TAC o SPECL
   [`f:complex->complex`; `pf:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `yf:((1->num)->B)#((1->num)->B)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ef"))) THEN
  USE_THEN "comb" (MP_TAC o SPECL
   [`gg:complex->complex`; `pg:(1->num)->int`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `yg:((1->num)->B)#((1->num)->B)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eg"))) THEN
  SUBGOAL_THEN
   `ring_carrier(qexp_function_field_c (k:B ring) (gammaH N Hs)) subfield_of
    laurent_field k`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subring_of; SUBSET] o
    MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`; `gg:complex->complex`;
                 `gg:complex->complex`; `pg:(1->num)->int`;
                 `pg:(1->num)->int`] LAURENT_COEFFMAP_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC `N:num` FRICKE_MAT_DET_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1)
        (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
         (gg:complex->complex)) n =
        Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `gammaH N Hs` THEN
    ASM_SIMP_TAC[MODULAR_FORM_GAMMAH_SLASH_FRICKE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k:B ring,complex_ring) iota yf IN
    ring_carrier(laurent_field complex_ring) /\
    laurent_coeffmap (k:B ring,complex_ring) iota yg IN
    ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap (k:B ring,complex_ring) iota yg =
      ring_0 (laurent_field complex_ring))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "eg" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; LAURENT_EMBED_QCOEFF_IN] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_EQ_0];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div (laurent_field (k:B ring)) yf yg` THEN CONJ_TAC THENL
   [REWRITE_TAC[ring_div] THEN ASM_SMT_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (k:B ring)`; `laurent_field complex_ring`;
                 `laurent_coeffmap (k:B ring,complex_ring) iota`]
    FIELD_HOMOMORPHISM_DIV) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`;
    `laurent_coeffmap (k:B ring,complex_ring) iota yf`;
    `laurent_coeffmap (k:B ring,complex_ring) iota yg`;
    `laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one))`]
   FIELD_DIV_MUL_MUL_SELF) THEN
  ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke automorphism of the q-expansion function field of Gamma_H(N)   *)
(* over k: an involution wf over k such that, for forms f and gg of          *)
(* Gamma_H(N) with x * q(gg) = q(f) after iota, wf(x) * q(gg|W) = q(f|W).    *)
(* ------------------------------------------------------------------------- *)

let FRICKE_AUT_EXISTS =
  let s_tm =
   `{x | ?w f gg. modular_form w (gammaH N Hs) f /\
                  modular_form w (gammaH N Hs) gg /\
                  ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                  x = ring_div (laurent_field complex_ring)
                       (laurent_embed complex_ring
                         (\m:1->num. qcoefficient (&1) f (m one)))
                       (laurent_embed complex_ring
                         (\m:1->num. qcoefficient (&1) gg (m one)))}`
  and w_tm = `(ring_mat2 (&0) (-- &1) (&N) (&0):mat2)` in
  prove
 (`!(k:B ring) (iota:B->complex) N Hs.
     qbar_setting k /\ ring_homomorphism (k,complex_ring) iota /\
     ~(N = 0) /\ zmod_unit_subgroup N Hs
     ==> ?wf. wf IN group_carrier
                 (galois_group (k,qexp_function_field_c k (gammaH N Hs))
                               (laurent_const k)) /\
              (!x. x IN ring_carrier(qexp_function_field_c k (gammaH N Hs))
                   ==> wf(wf x) = x) /\
              (!x w f gg.
                 x IN ring_carrier(qexp_function_field_c k (gammaH N Hs)) /\
                 modular_form w (gammaH N Hs) f /\
                 modular_form w (gammaH N Hs) gg /\
                 ring_mul (laurent_field complex_ring)
                  (laurent_coeffmap (k,complex_ring) iota x)
                  (laurent_embed complex_ring
                    (\m:1->num. qcoefficient (&1) gg (m one))) =
                 laurent_embed complex_ring
                  (\m:1->num. qcoefficient (&1) f (m one))
                 ==> ring_mul (laurent_field complex_ring)
                      (laurent_coeffmap (k,complex_ring) iota (wf x))
                      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
                        (modular_slash (&w)
                         (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
                         gg) (m one))) =
                     laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
                        (modular_slash (&w)
                         (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)
                         f) (m one)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[QBAR_SETTING_ALGEBRAIC;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      gammaH N Hs` ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (k:B ring)) /\ field(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  MP_TAC(SPEC `N:num` FRICKE_MAT_DET_POS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!k h. modular_form k (gammaH N Hs) h
           ==> modular_form k (gammaH N Hs)
                (modular_slash (&k) (ring_mat2 (&0) (-- &1) (&N) (&0):mat2) h))
                    /\
    (!k h. modular_form k (gammaH N Hs) h
           ==> modular_form k (gammaH N Hs)
                (modular_slash (&k)
                 (mat2_adj (ring_mat2 (&0) (-- &1) (&N) (&0):mat2)) h))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORM_GAMMAH_SLASH_FRICKE;
                 MODULAR_FORM_GAMMAH_SLASH_FRICKE_ADJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gammaH N Hs`; w_tm]
    FORM_RATIO_SLASH_PULL_EXISTS_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `p:(((1->num)->complex)#((1->num)->complex)->bool)->
      (((1->num)->complex)#((1->num)->complex)->bool)` (LABEL_TAC "pf")) THEN
  MP_TAC(ISPECL [`gammaH N Hs`; s_tm] FORM_RATIOS_C_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`gammaH N Hs`; w_tm;
    `p:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`; s_tm]
    FORM_RATIO_SLASH_PULL_HOM_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pin")
   (CONJUNCTS_THEN2 (LABEL_TAC "pam") (LABEL_TAC "pc"))) THEN
  MP_TAC(ISPECL [`gammaH N Hs`; w_tm;
    `p:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `p:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`; s_tm]
    FORM_RATIO_SLASH_PULL_ADJ_INVERSE_POSDET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "pf" (fun th -> ASM_SIMP_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRICKE_ADJ_RATIO THEN
    EXISTS_TAC `Hs:num->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "pp")] THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o CONJUNCT1) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(p:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool))
      (ring_1 (laurent_field complex_ring)) =
      ring_1 (laurent_field complex_ring)`
    ASSUME_TAC THENL
     [REWRITE_TAC[SYM th] THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  MP_TAC(ISPEC `k:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`laurent_field (k:B ring)`; `laurent_field complex_ring`;
    `laurent_coeffmap (k:B ring,complex_ring) iota`; s_tm;
    `p:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
     int_form_ratios_c k (gammaH N Hs)`]
   FIELD_INVOLUTION_PULLBACK_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `x IN ring_carrier(qexp_function_field_c (k:B ring) (gammaH N Hs))`
    ASSUME_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[IN_INTER];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_COEFFMAP_RATIO THEN
      EXISTS_TAC `gammaH N Hs` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [IN_UNION]) THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC o
        GEN_REWRITE_RULE I [IN_IMAGE]) THEN
      EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_COMPLEX_RING];
      FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE RAND_CONV [INT_FORM_RATIOS_C]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
        (X_CHOOSE_THEN `gg:complex->complex` (X_CHOOSE_THEN
         `pf:(1->num)->int` (X_CHOOSE_THEN `pg:(1->num)->int`
          STRIP_ASSUME_TAC))))) THEN
      MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`; `f:complex->complex`;
                     `gg:complex->complex`;
                     `pf:(1->num)->int`; `pg:(1->num)->int`]
        LAURENT_COEFFMAP_INTEGRAL_RATIO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      USE_THEN "pf" (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC FRICKE_SLASH_RATIO_IN_QEXP_FIELD THEN
      MAP_EVERY EXISTS_TAC [`pf:(1->num)->int`; `pg:(1->num)->int`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `w0:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w0"))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `qexp_function_field_c (k:B ring) (gammaH N Hs)`;
    `laurent_const (k:B ring)`;
    `w0:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`]
   GALOIS_GROUP_OF_RING_ISOMORPHISM) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> laurent_const (k:B ring) c IN
            ring_carrier(qexp_function_field_c k (gammaH N Hs))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[IN_INTER; IN_UNION; IN_IMAGE] THEN ASM_SIMP_TAC[] THEN
    DISJ1_TAC THEN EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(qexp_function_field_c (k:B ring) (gammaH N Hs))
        ==> x IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; GSYM SUBSET;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  ABBREV_TAC
   `wf = \x. if x IN ring_carrier
                      (qexp_function_field_c (k:B ring) (gammaH N Hs))
             then (w0:(((1->num)->B)#((1->num)->B)->bool)->
                      (((1->num)->B)#((1->num)->B)->bool)) x
             else x` THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `wf:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`x:((1->num)->B)#((1->num)->B)->bool`; `w:num`;
    `f:complex->complex`; `gg:complex->complex`] THEN
  STRIP_TAC THEN MATCH_MP_TAC FORM_RATIO_PULL_SPEC THEN
  MAP_EVERY EXISTS_TAC
   [`gammaH N Hs`;
    `p:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`;
    `laurent_coeffmap (k:B ring,complex_ring) iota x`] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism from the rationals to the complex numbers acts on Laurent  *)
(* series as Cx.                                                             *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_CX_RATIONAL_COMPLEX = prove
 (`ring_homomorphism(rational_field,complex_ring) Cx`,
  REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
              COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV;
              CX_NEG; CX_ADD; CX_MUL]);;

let LAURENT_COEFFMAP_RATIONAL_COMPLEX_UNIQUE = prove
 (`!hq y. ring_homomorphism (rational_field,complex_ring) hq /\
          y IN ring_carrier(laurent_field rational_field)
          ==> laurent_coeffmap (rational_field,complex_ring) hq y =
              laurent_coeffmap (rational_field,complex_ring) Cx y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_coeffmap] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  MP_TAC(ISPECL [`hq:real->complex`; `Cx`; `rational_field`; `complex_ring`;
                 `{}:real->bool`]
    RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; NOT_IN_EMPTY;
                  RING_HOMOMORPHISM_CX_RATIONAL_COMPLEX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `subfield_generated rational_field {} = rational_field`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* A diamond automorphism of the function field of X_H(M) over k acts, after *)
(* iota, on ratios of forms as the slash by a matrix of Gamma_0(M) with      *)
(* upper left entry d modulo M.                                              *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_H_BAR_SLASH_SPEC =
  let s_tm =
   `{x | ?w f gg. modular_form w (gammaH M {n | &n IN (H:int->bool)}) f /\
                  modular_form w (gammaH M {n | &n IN H}) gg /\
                  ~(!n. qcoefficient (&1) gg n = Cx(&0)) /\
                  x = ring_div (laurent_field complex_ring)
                       (laurent_embed complex_ring
                         (\m:1->num. qcoefficient (&1) f (m one)))
                       (laurent_embed complex_ring
                         (\m:1->num. qcoefficient (&1) gg (m one)))}` in
  let ins_tm = vsubst
   [s_tm,`sv:(((1->num)->complex)#((1->num)->complex)->bool)->bool`]
   `!x. x IN ring_carrier
              (qexp_function_field_c (k:B ring)
                 (gammaH M {n | &n IN (H:int->bool)}))
        ==> x IN ring_carrier(laurent_field k) /\
            laurent_coeffmap (k,complex_ring) (iota:B->complex) x IN
            (sv:(((1->num)->complex)#((1->num)->complex)->bool)->bool)` in
  prove
 (`!(k:B ring) (h:real->B) (iota:B->complex) M (H:int->bool) d s gm x w
    (f:complex->complex) gg.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) iota /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     s IN group_carrier
           (galois_group
             (k,laurent_base_change (rational_field,k) h
                  (xh_function_field M H))
             (laurent_const k)) /\
     is_diamond_aut_h_bar k h M H d s /\
     gm IN congruence_subgroup_0 M /\ (gm$1$1 == &d) (mod &M) /\
     x IN ring_carrier
           (laurent_base_change (rational_field,k) h
              (xh_function_field M H)) /\
     modular_form w (gammaH M {n | &n IN H}) f /\
     modular_form w (gammaH M {n | &n IN H}) gg /\
     ring_mul (laurent_field complex_ring)
      (laurent_coeffmap (k,complex_ring) iota x)
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one))) =
     laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
     ==> ring_mul (laurent_field complex_ring)
          (laurent_coeffmap (k,complex_ring) iota (s x))
          (slash_qexp_c w gg gm) = slash_qexp_c w f gm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,k) (h:real->B)
      (xh_function_field M H) =
    qexp_function_field_c k (gammaH M {n | &n IN (H:int->bool)})`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      gammaH M {n | &n IN (H:int->bool)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (k:B ring)) /\ field(laurent_field complex_ring) /\
    field(laurent_field rational_field)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (gm:mat2)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_IN_SL2Z) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k h. modular_form k (gammaH M {n | &n IN (H:int->bool)}) h
          ==> modular_form k (gammaH M {n | &n IN H})
              (modular_slash (&k) gm h)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_GAMMAH_SLASH_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gammaH M {n | &n IN (H:int->bool)}`; `gm:mat2`]
    FORM_RATIO_SLASH_PULL_EXISTS_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `p:(((1->num)->complex)#((1->num)->complex)->bool)->
      (((1->num)->complex)#((1->num)->complex)->bool)` (LABEL_TAC "pf")) THEN
  MP_TAC(ISPECL [`gammaH M {n | &n IN (H:int->bool)}`; s_tm]
    FORM_RATIOS_C_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[subring_of; SUBSET] o
    MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPECL [`gammaH M {n | &n IN (H:int->bool)}`; `gm:mat2`;
    `p:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool)`; s_tm]
    FORM_RATIO_SLASH_PULL_HOM_POSDET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pin")
   (CONJUNCTS_THEN2 (LABEL_TAC "pam") (LABEL_TAC "pc"))) THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL] THEN
  SUBGOAL_THEN ins_tm (LABEL_TAC "inS") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_COEFFMAP_RATIO THEN
      EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier
              (qexp_function_field_c (k:B ring)
                 (gammaH M {n | &n IN (H:int->bool)}))
        ==> laurent_coeffmap (k,complex_ring) iota (s x) =
            p(laurent_coeffmap (k,complex_ring) iota x)`
  (LABEL_TAC "main") THENL
   [ALL_TAC;
    REWRITE_TAC[slash_qexp_c] THEN MATCH_MP_TAC FORM_RATIO_PULL_SPEC THEN
    MAP_EVERY EXISTS_TAC
     [`gammaH M {n | &n IN (H:int->bool)}`;
      `p:(((1->num)->complex)#((1->num)->complex)->bool)->
         (((1->num)->complex)#((1->num)->complex)->bool)`;
      `laurent_coeffmap (k:B ring,complex_ring) iota x`] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `(s:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) x IN
      ring_carrier
       (qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)}))`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_IN_CARRIER]; ALL_TAC] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  FIRST_ASSUM(LABEL_TAC "dia" o CONJUNCT2 o
    GEN_REWRITE_RULE I [is_diamond_aut_h_bar]) THEN
  SUBGOAL_THEN
   `(p:(((1->num)->complex)#((1->num)->complex)->bool)->
       (((1->num)->complex)#((1->num)->complex)->bool))
    (ring_1 (laurent_field complex_ring)) =
    ring_1 (laurent_field complex_ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `complex_ring` LAURENT_CONST) THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 (qexp_function_field_c (k:B ring)
      (gammaH M {n | &n IN (H:int->bool)})) =
    ring_1 (laurent_field k) /\
    ring_add (qexp_function_field_c k (gammaH M {n | &n IN H})) =
    ring_add (laurent_field k) /\
    ring_mul (qexp_function_field_c k (gammaH M {n | &n IN H})) =
    ring_mul (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_coeffmap (k:B ring,complex_ring) iota o
     (s:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool))`;
    `(p:(((1->num)->complex)#((1->num)->complex)->bool)->
        (((1->num)->complex)#((1->num)->complex)->bool)) o
     laurent_coeffmap (k:B ring,complex_ring) iota`;
    `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)})`;
    `laurent_field complex_ring`;
    `IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
     int_form_ratios_c k (gammaH M {n | &n IN (H:int->bool)})`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED_IDEMPOT; o_THM] THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `qexp_function_field_c (k:B ring)
       (gammaH M {n | &n IN (H:int->bool)})` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[RING_HOMOMORPHISM; o_THM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [INT_FORM_RATIOS_C]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:num` (X_CHOOSE_THEN `f1:complex->complex`
    (X_CHOOSE_THEN `g1:complex->complex` (X_CHOOSE_THEN
     `pf:(1->num)->int` (X_CHOOSE_THEN `pg:(1->num)->int`
      STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) = `y:((1->num)->B)#((1->num)->B)->bool`)) THEN
  MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!q. laurent_coeffmap (rational_field,k) (h:real->B)
          (int_series_c rational_field q) = int_series_c k q`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC LAURENT_COEFFMAP_INT_SERIES_C THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(int_series_c rational_field pg = ring_0 (laurent_field rational_field))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(int_series_c (k:B ring) pg = ring_0 (laurent_field k))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->B)
     (ring_div (laurent_field rational_field)
       (int_series_c rational_field pf) (int_series_c rational_field pg)) =
    ring_div (laurent_field k) (int_series_c k pf) (int_series_c k pg)`
  (LABEL_TAC "hq") THENL
   [MP_TAC(ISPECL [`laurent_field rational_field`; `laurent_field (k:B ring)`;
                   `laurent_coeffmap (rational_field,k) (h:real->B)`]
      FIELD_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[INT_SERIES_C_IN_CARRIER; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  USE_THEN "dia" (MP_TAC o SPECL
   [`w1:num`; `f1:complex->complex`; `g1:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "hq" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:((1->num)->real)#((1->num)->real)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
     (ASSUME_TAC o REWRITE_RULE[slash_qexp_c])))) THEN
  SUBGOAL_THEN `y0 IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `y0 IN ring_carrier(xh_function_field M H)` THEN
    REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    SMT_TAC[QEXP_FUNCTION_FIELD_C_RAT_SUBFIELD; subfield_of; subring_of;
              SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k:B ring`; `complex_ring`; `h:real->B`;
                 `iota:B->complex`;
                 `y0:((1->num)->real)#((1->num)->real)->bool`]
    LAURENT_COEFFMAP_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`(iota:B->complex) o (h:real->B)`;
                 `y0:((1->num)->real)#((1->num)->real)->bool`]
    LAURENT_COEFFMAP_RATIONAL_COMPLEX_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`; `f1:complex->complex`;
                 `g1:complex->complex`; `pf:(1->num)->int`;
                 `pg:(1->num)->int`] LAURENT_COEFFMAP_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "pf" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1) (modular_slash (&w1) gm (g1:complex->complex)) n =
      Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`;
                 `y0:((1->num)->real)#((1->num)->real)->bool`]
    LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
                  RING_HOMOMORPHISM_CX_RATIONAL_COMPLEX] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`;
    `laurent_coeffmap (rational_field,complex_ring) Cx y0`;
    `laurent_embed complex_ring
      (\m:1->num. qcoefficient (&1)
       (modular_slash (&w1) gm (g1:complex->complex))
       (m one))`]
   FIELD_EQ_DIV_MUL_SELF) THEN
  ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A map that fixes k acts trivially on Laurent series.                      *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFFMAP_FIXING_CARRIER = prove
 (`!(k:B ring) (t:B->B) z.
     field k /\ (!a. a IN ring_carrier k ==> t a = a) /\
     z IN ring_carrier(laurent_field k)
     ==> laurent_coeffmap (k,k) t z = z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[laurent_coeffmap] THEN
  SUBGOAL_THEN
   `(\i. (t:B->B)(laurent_coeff k i z)) = (\i. laurent_coeff k i z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC LAURENT_COEFF_IN_CARRIER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC LAURENT_OF_COEFF THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion of the Fricke slash of a form with integral q-expansion   *)
(* is the image of a series over k, and its conjugate by an automorphism tg  *)
(* of k that acts on the M-th roots of unity as z |-> z^c is the q-expansion *)
(* of the slash by a matrix of Gamma_0(M) with lower right entry c mod M.    *)
(* ------------------------------------------------------------------------- *)

let FRICKE_SLASH_QEXP_SERIES = prove
 (`!(k:B ring) (iota:B->complex) M Hs w (u:complex->complex) pu tg c gm.
     qbar_setting k /\ ring_homomorphism (k,complex_ring) iota /\
     ~(M = 0) /\ zmod_unit_subgroup M Hs /\
     modular_form w (gammaH M Hs) u /\ is_integral_qexp u pu /\
     ring_automorphism k tg /\
     (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
          ==> tg z = ring_pow k z c) /\
     gm IN congruence_subgroup_0 M /\ (gm$2$2 == &c) (mod &M)
     ==> ?a. a IN ring_carrier(laurent_field k) /\
             laurent_coeffmap (k,complex_ring) iota a =
             laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
               (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0)) u)
                   (m one)) /\
             laurent_coeffmap (k,complex_ring) iota
               (laurent_coeffmap (k,k) tg a) =
             laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
               (modular_slash (&w) gm
                (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0)) u))
               (m one))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[QBAR_SETTING_ALGEBRAIC;
                  ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k:B ring,k) tg` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `w:num`; `u:complex->complex`; `k:B ring`;
                 `iota:B->complex`] QCOEFF_FRICKE_SLASH_QBAR_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_GAMMAH_IMP_GAMMA1 THEN
      EXISTS_TAC `Hs:num->bool` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `n:num` THEN
      EXISTS_TAC `real_of_int((pu:(1->num)->int) (\i:1. n))` THEN
      SIMP_TAC[RATIONAL_INTEGER; INTEGER_REAL_OF_INT] THEN
      ASM_SMT_TAC[IS_INTEGRAL_QEXP]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->B` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`tg:B->B`; `c:num`])))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `gm:mat2`) THEN
  SUBGOAL_THEN
   `(\m:1->num. (a:num->B) (m one)) IN ring_carrier(powser_ring k (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                INFINITE; FINITE_MONOMIAL_VARS_1] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `laurent_embed (k:B ring) (\m:1->num. (a:num->B) (m one))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD; ring_monomorphism;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_LAURENT_EMBED; FIELD_COMPLEX_RING];
    ASM_SIMP_TAC[LAURENT_COEFFMAP_LAURENT_EMBED; FIELD_COMPLEX_RING] THEN
    SUBGOAL_THEN
     `(\m:1->num. (tg:B->B) ((a:num->B) (m one))) IN
      ring_carrier(powser_ring k (:1))`
    ASSUME_TAC THENL
     [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                  INFINITE; FINITE_MONOMIAL_VARS_1] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_LAURENT_EMBED; FIELD_COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois law of the Fricke automorphism: for an automorphism sg of k    *)
(* over the rationals that acts on the M-th roots of unity as z |-> z^c, a   *)
(* Fricke automorphism wf and the diamond automorphism of c satisfy          *)
(* wf o sg = sg o <c> o wf on the function field of X_H(M) over k.           *)
(* ------------------------------------------------------------------------- *)

let FRICKE_AUT_GALOIS = prove
 (`!(k:B ring) (h:real->B) (iota:B->complex) M (H:int->bool) wf sg c x.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) iota /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H} /\
     (?s. s IN group_carrier
                (galois_group
                  (k,laurent_base_change (rational_field,k) h
                       (xh_function_field M H))
                  (laurent_const k)) /\
          is_diamond_aut_h_bar k h M H c s) /\
     wf IN group_carrier
            (galois_group
              (k,laurent_base_change (rational_field,k) h
                   (xh_function_field M H))
              (laurent_const k)) /\
     (!x w f gg.
        x IN ring_carrier
              (laurent_base_change (rational_field,k) h
                 (xh_function_field M H)) /\
        modular_form w (gammaH M {n | &n IN H}) f /\
        modular_form w (gammaH M {n | &n IN H}) gg /\
        ring_mul (laurent_field complex_ring)
         (laurent_coeffmap (k,complex_ring) iota x)
         (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) gg (m one)))
             =
        laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
        ==> ring_mul (laurent_field complex_ring)
             (laurent_coeffmap (k,complex_ring) iota (wf x))
             (slash_qexp_c w gg (ring_mat2 (&0) (-- &1) (&M) (&0))) =
            slash_qexp_c w f (ring_mat2 (&0) (-- &1) (&M) (&0))) /\
     sg IN group_carrier(galois_group (rational_field,k) h) /\
     (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
          ==> sg z = ring_pow k z c) /\
     x IN ring_carrier
           (laurent_base_change (rational_field,k) h
              (xh_function_field M H))
     ==> wf (laurent_coeffmap (k,k) sg x) =
         laurent_coeffmap (k,k) sg (diamond_aut_h_bar k h M H c (wf x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "exd")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "spec")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sgz")
     MP_TAC)))))))))) THEN
  SPEC_TAC(`x:((1->num)->B)#((1->num)->B)->bool`,
           `x:((1->num)->B)#((1->num)->B)->bool`) THEN
  SUBGOAL_THEN `qbar_setting (k:B ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC QBAR_SETTING_ALGEBRAIC_CLOSURE_RATIONAL THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "exd" (STRIP_ASSUME_TAC o
    MATCH_MP IS_DIAMOND_AUT_H_BAR_DIAMOND_AUT_H_BAR) THEN
  ABBREV_TAC
   `dm:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool) =
    diamond_aut_h_bar k h M H c` THEN
  SUBGOAL_THEN `coprime(c,M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[is_diamond_aut_h_bar]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,k) (h:real->B)
      (xh_function_field M H) =
    qexp_function_field_c k (gammaH M {n | &n IN (H:int->bool)})`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
             ASSUME_TAC th) THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real->B`; `sg:B->B`; `rational_field`; `k:B ring`]
    IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `tg = inverse (sg:B->B)` THEN
  SUBGOAL_THEN `(!a. sg((tg:B->B) a) = a) /\ (!a. tg(sg a) = a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tg" THEN ASM_SMT_TAC[PERMUTES_INVERSES]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism (k:B ring) tg` ASSUME_TAC THENL
   [REWRITE_TAC[ring_automorphism] THEN
    MATCH_MP_TAC RING_ISOMORPHISM_INVERSE THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:B ring,k) sg /\ ring_homomorphism (k,k) tg`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `1`; `M:num`] CONG_SOLVE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c':num`) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
        ==> (tg:B->B) z = ring_pow k z c'`
  (LABEL_TAC "tgz") THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(tg:B->B) z IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow k ((tg:B->B) z) M = ring_1 k` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `tg:B->B`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:B`; `M:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_order k ((tg:B->B) z) divides M` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW_EQ_1]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_order k ((tg:B->B) z) = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `z = ring_pow k ((tg:B->B) z) c`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [USE_THEN "sgz" (MP_TAC o SPEC `(tg:B->B) z`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN
    MP_TAC(ISPECL [`k:B ring`; `(tg:B->B) z`; `1`; `c * c':num`]
      RING_POW_EQ_GEN) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[CONG_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `c:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `((gm:mat2)$2$2 == &c') (mod &M)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&c * &c':int == &1) (mod &M)` MP_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_congruent] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `((gm:mat2)$1$1 == &c) (mod &M)` THEN
    UNDISCH_TAC `gm IN congruence_subgroup_0 M` THEN
    SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT]
    THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_const (k:B ring)`;
    `wf:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `k:B ring`; `qexp_function_field_c (k:B ring)
       (gammaH M {n | &n IN (H:int->bool)})`]
   IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`laurent_const (k:B ring)`;
    `dm:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `k:B ring`; `qexp_function_field_c (k:B ring)
       (gammaH M {n | &n IN (H:int->bool)})`]
   IN_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `gammaH M {n | &n IN (H:int->bool)}`;
                 `sg:B->B`]
    QEXP_FUNCTION_FIELD_C_BAR_COEFFMAP_AUTOMORPHISM) THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)}),
      qexp_function_field_c k (gammaH M {n | &n IN H}))
     (wf:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) /\
    ring_homomorphism
     (qexp_function_field_c k (gammaH M {n | &n IN H}),
      qexp_function_field_c k (gammaH M {n | &n IN H}))
     (dm:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) /\
    ring_homomorphism
     (qexp_function_field_c k (gammaH M {n | &n IN H}),
      qexp_function_field_c k (gammaH M {n | &n IN H}))
     (laurent_coeffmap (k,k) sg)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (k:B ring)) /\ field(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier
              (qexp_function_field_c (k:B ring)
                 (gammaH M {n | &n IN (H:int->bool)}))
        ==> x IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C; GSYM SUBSET;
                RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(wf:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) o
     laurent_coeffmap (k:B ring,k) sg`;
    `laurent_coeffmap (k:B ring,k) sg o
     (dm:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) o
     (wf:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool))`;
    `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)})`;
    `qexp_function_field_c (k:B ring) (gammaH M {n | &n IN (H:int->bool)})`;
    `IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
     int_form_ratios_c k (gammaH M {n | &n IN (H:int->bool)})`]
   RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; SUBFIELD_GENERATED_IDEMPOT; o_THM] THEN
  REWRITE_TAC[GSYM QEXP_FUNCTION_FIELD_C] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
    ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(sg:B->B) a IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP_CONST];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [INT_FORM_RATIOS_C]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
    (X_CHOOSE_THEN `gg:complex->complex` (X_CHOOSE_THEN
     `pf:(1->num)->int` (X_CHOOSE_THEN `pg:(1->num)->int`
      STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) = `y:((1->num)->B)#((1->num)->B)->bool`)) THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k:B ring,k) sg
     (ring_div (laurent_field k) (int_series_c k pf) (int_series_c k pg)) =
    ring_div (laurent_field k) (int_series_c k pf) (int_series_c k pg)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`laurent_field (k:B ring)`; `laurent_field (k:B ring)`;
                   `laurent_coeffmap (k:B ring,k) sg`]
      FIELD_HOMOMORPHISM_DIV) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; INT_SERIES_C_IN_CARRIER;
                 LAURENT_COEFFMAP_INT_SERIES_C];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`; `f:complex->complex`;
                 `gg:complex->complex`; `pf:(1->num)->int`;
                 `pg:(1->num)->int`] LAURENT_COEFFMAP_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `x0 = ring_div (laurent_field (k:B ring))
           (int_series_c k pf) (int_series_c k pg)` THEN
  ABBREV_TAC
   `u = (wf:(((1->num)->B)#((1->num)->B)->bool)->
            (((1->num)->B)#((1->num)->B)->bool)) x0` THEN
  SUBGOAL_THEN
   `u IN ring_carrier
          (qexp_function_field_c (k:B ring)
             (gammaH M {n | &n IN (H:int->bool)}))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 (&1) (&1) (&0) (&1):mat2) IN
      gammaH M {n | &n IN (H:int->bool)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAT2_TPOW_IN_GAMMAH THEN ASM_SMT_TAC[zmod_unit_subgroup];
    ALL_TAC] THEN
  MP_TAC(SPEC `M:num` FRICKE_MAT_DET_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (gm:mat2)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `gm:mat2`] GAMMA0_IN_SL2Z) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. modular_form w (gammaH M {n | &n IN (H:int->bool)}) v
        ==> modular_form w (gammaH M {n | &n IN H})
              (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) v) /\
            modular_form w (gammaH M {n | &n IN H}) (modular_slash (&w) gm v)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_FORM_GAMMAH_SLASH_FRICKE;
                 MODULAR_FORM_GAMMAH_SLASH_GAMMA0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
     (laurent_coeffmap (k:B ring,complex_ring) iota u)
     (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
        (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) gg)
            (m one))) =
    laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
        (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f)
            (m one))`
  (LABEL_TAC "F2") THENL
   [USE_THEN "spec" (MP_TAC o SPECL
     [`x0:((1->num)->B)#((1->num)->B)->bool`; `w:num`;
      `f:complex->complex`; `gg:complex->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_DIV_MUL_SELF THEN
      ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0];
      ASM_REWRITE_TAC[slash_qexp_c]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!n. qcoefficient (&1)
      (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
       (gg:complex->complex)) n = Cx(&0)) /\
    ~(!n. qcoefficient (&1)
      (modular_slash (&w) gm
       (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
        (gg:complex->complex))) n = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ALL_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC FORM_SLASH_QCOEFF_NONZERO_POSDET THEN
    EXISTS_TAC `gammaH M {n | &n IN (H:int->bool)}` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`; `H:int->bool`;
    `c:num`;
    `dm:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `gm:mat2`; `u:((1->num)->B)#((1->num)->B)->bool`; `w:num`;
    `modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
        (f:complex->complex)`;
    `modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
        (gg:complex->complex)`]
   DIAMOND_AUT_H_BAR_SLASH_SPEC) THEN
  ASM_SIMP_TAC[slash_qexp_c] THEN DISCH_THEN(LABEL_TAC "F4") THEN
  MP_TAC(ISPECL
   [`k:B ring`; `iota:B->complex`; `M:num`; `{n | &n IN (H:int->bool)}`;
    `w:num`; `f:complex->complex`; `pf:(1->num)->int`; `tg:B->B`; `c':num`;
    `gm:mat2`] FRICKE_SLASH_QEXP_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `af:((1->num)->B)#((1->num)->B)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "af1") (LABEL_TAC "af2")))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `iota:B->complex`; `M:num`; `{n | &n IN (H:int->bool)}`;
    `w:num`; `gg:complex->complex`; `pg:(1->num)->int`; `tg:B->B`; `c':num`;
    `gm:mat2`] FRICKE_SLASH_QEXP_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ag:((1->num)->B)#((1->num)->B)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "ag1") (LABEL_TAC "ag2")))) THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "cmul" o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `tg:B->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "tmul" o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `iota:B->complex`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_THEN(LABEL_TAC "inj") THEN
  SUBGOAL_THEN
   `u IN ring_carrier(laurent_field (k:B ring)) /\
    laurent_coeffmap (k,k) tg u IN ring_carrier(laurent_field k) /\
    laurent_coeffmap (k,k) tg ag IN ring_carrier(laurent_field k) /\
    (dm:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) u IN
    ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field (k:B ring)) u ag = af`
  (LABEL_TAC "F7") THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "af1" SUBST1_TAC THEN USE_THEN "ag1" SUBST1_TAC THEN
    USE_THEN "F2" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring)
     (laurent_coeffmap (k:B ring,complex_ring) iota
       (laurent_coeffmap (k,k) tg u))
     (laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
        (modular_slash (&w) gm
         (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) gg))
             (m one)))
             =
    laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
        (modular_slash (&w) gm
         (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2) f))
             (m one))`
  (LABEL_TAC "F8") THENL
   [USE_THEN "af2" (SUBST1_TAC o SYM) THEN
    USE_THEN "ag2" (SUBST1_TAC o SYM) THEN
    USE_THEN "F7" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(dm:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) u =
    laurent_coeffmap (k:B ring,k) tg u`
  SUBST1_TAC THENL
   [USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `laurent_coeffmap (k:B ring,complex_ring) iota
        ((dm:(((1->num)->B)#((1->num)->B)->bool)->
             (((1->num)->B)#((1->num)->B)->bool)) u) IN
      ring_carrier(laurent_field complex_ring) /\
      laurent_coeffmap (k:B ring,complex_ring) iota
        (laurent_coeffmap (k,k) tg u) IN
      ring_carrier(laurent_field complex_ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`laurent_field complex_ring`;
      `laurent_coeffmap (k:B ring,complex_ring) iota
        ((dm:(((1->num)->B)#((1->num)->B)->bool)->
             (((1->num)->B)#((1->num)->B)->bool)) u)`;
      `laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
        (modular_slash (&w) gm
         (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
          (gg:complex->complex))) (m one))`] FIELD_EQ_DIV_MUL_SELF) THEN
    MP_TAC(ISPECL
     [`laurent_field complex_ring`;
      `laurent_coeffmap (k:B ring,complex_ring) iota
        (laurent_coeffmap (k,k) tg u)`;
      `laurent_embed complex_ring (\m:1->num. qcoefficient (&1)
        (modular_slash (&w) gm
         (modular_slash (&w) (ring_mat2 (&0) (-- &1) (&M) (&0):mat2)
          (gg:complex->complex))) (m one))`] FIELD_EQ_DIV_MUL_SELF) THEN
    ASM_REWRITE_TAC[LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `k:B ring`; `tg:B->B`; `sg:B->B`;
                 `u:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_COEFFMAP_FIXING_CARRIER THEN
  ASM_REWRITE_TAC[o_THM]);;

(* ------------------------------------------------------------------------- *)
(* The Fricke automorphism of the function field of X_H(M) over k, with its  *)
(* slash property, its involution and its Galois law.                        *)
(* ------------------------------------------------------------------------- *)

let FRICKE_AUT_XH = prove
 (`!(k:B ring) (h:real->B) (iota:B->complex) M (H:int->bool).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) iota /\
     ~(M = 0) /\ zmod_unit_subgroup M {n | &n IN H}
     ==> ?wf.
          wf IN group_carrier
                 (galois_group
                   (k,laurent_base_change (rational_field,k) h
                        (xh_function_field M H))
                   (laurent_const k)) /\
          (!x. x IN ring_carrier
                     (laurent_base_change (rational_field,k) h
                        (xh_function_field M H))
               ==> wf(wf x) = x) /\
          (!x w f gg.
             x IN ring_carrier
                   (laurent_base_change (rational_field,k) h
                      (xh_function_field M H)) /\
             modular_form w (gammaH M {n | &n IN H}) f /\
             modular_form w (gammaH M {n | &n IN H}) gg /\
             ring_mul (laurent_field complex_ring)
              (laurent_coeffmap (k,complex_ring) iota x)
              (laurent_embed complex_ring
                (\m:1->num. qcoefficient (&1) gg (m one))) =
             laurent_embed complex_ring
                 (\m:1->num. qcoefficient (&1) f (m one))
             ==> ring_mul (laurent_field complex_ring)
                  (laurent_coeffmap (k,complex_ring) iota (wf x))
                  (slash_qexp_c w gg (ring_mat2 (&0) (-- &1) (&M) (&0))) =
                 slash_qexp_c w f (ring_mat2 (&0) (-- &1) (&M) (&0))) /\
          (!sg c x.
             (?s. s IN group_carrier
                        (galois_group
                          (k,laurent_base_change (rational_field,k) h
                               (xh_function_field M H))
                          (laurent_const k)) /\
                  is_diamond_aut_h_bar k h M H c s) /\
             sg IN group_carrier(galois_group (rational_field,k) h) /\
             (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
                  ==> sg z = ring_pow k z c) /\
             x IN ring_carrier
                   (laurent_base_change (rational_field,k) h
                      (xh_function_field M H))
             ==> wf (laurent_coeffmap (k,k) sg x) =
                 laurent_coeffmap (k,k) sg
                  (diamond_aut_h_bar k h M H c (wf x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qbar_setting (k:B ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC QBAR_SETTING_ALGEBRAIC_CLOSURE_RATIONAL THEN
    EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(k:B ring) /\ ring_homomorphism(rational_field,k) (h:real->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,k) (h:real->B)
      (xh_function_field M H) =
    qexp_function_field_c k (gammaH M {n | &n IN (H:int->bool)})`
  ASSUME_TAC THENL
   [REWRITE_TAC[xh_function_field; xh_function_field_c] THEN
    MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `iota:B->complex`; `M:num`;
                 `{n | &n IN (H:int->bool)}`] FRICKE_AUT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `wf:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->B)#((1->num)->B)->bool)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[slash_qexp_c] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `iota:B->complex`; `M:num`; `H:int->bool`;
    `wf:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `sg:B->B`; `c:num`; `x:((1->num)->B)#((1->num)->B)->bool`]
   FRICKE_AUT_GALOIS) THEN
  ASM_REWRITE_TAC[slash_qexp_c] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `s:(((1->num)->B)#((1->num)->B)->bool)->
                (((1->num)->B)#((1->num)->B)->bool)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two main statements. In the first the slash has no determinant factor *)
(* (as in QCOEFF_FRICKE_SLASH_QBAR_CONJ, of which it is the form for an      *)
(* algebraic closure k of the rationals with its Galois group).              *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_pair_fricke_aut_saved_interface;;
type_invention_error := mg_pair_fricke_aut_saved_tie;;
