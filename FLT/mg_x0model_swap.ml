(* ========================================================================= *)
(* THE ATKIN-LEHNER INVOLUTION OF X_0(N q) AT A PRIME q NOT DIVIDING N       *)
(* EXCHANGES THE TWO CHARTS OF THE COVERING.                                 *)
(*                                                                           *)
(* The covering of the places of the function field of X_0(N q) by two       *)
(* charts and annuli (X0NQ_COVERING_EXPLICIT of FLT/                         *)
(* mg_x0model_cover.ml: the charts are the two prolongations of a            *)
(* prolongation tuple, their domains are the places of strict first or       *)
(* second kind together with the sets x0nq_fixed_dom_fst, _snd, the place    *)
(* maps are the two reductions, the nodes are the supersingular places,      *)
(* enumerated by xs, and the crossing e joins xs e with its image under      *)
(* Frobenius) has the Atkin-Lehner involution w = atkin_lehner_bar k0 hq N q *)
(* as an automorphism that SWAPS the charts (curve_cover_automorphism of     *)
(* FLT/mg_cover_group_defs.ml with the flag T), over the identity of         *)
(* the constants, with the identity as both residue maps, and with the map   *)
(* pe of the crossings given by Frobenius: xs (pe e) is the image of xs e    *)
(* under Frobenius (X0NQ_COVERING_ATKIN_LEHNER_SWAP).                        *)
(*                                                                           *)
(* How the proof goes.                                                       *)
(*  - w is an automorphism of the function field over the constants, the     *)
(*    base change of the Atkin-Lehner involution over the rationals, and     *)
(*    w o w = I: over the rationals the square fixes the generators          *)
(*    j(q^d), d dividing N q (X0NQ_ATKIN_LEHNER_INVOLUTION_FULL_SQUARE,      *)
(*    X0NQ_ATKIN_LEHNER_BAR_INVOLUTION).                                     *)
(*  - The integers of the second chart are the w-preimage of those of the    *)
(*    first, with the residue of f on the second chart the residue of w f    *)
(*    on the first (clauses of prolongation_tuple): with w o w = I the two   *)
(*    charts are exchanged.                                                  *)
(*  - w exchanges the two reductions of a place                              *)
(*    (X0NQ_REDUCE_FST_ATKIN_LEHNER, X0NQ_REDUCE_SND_ATKIN_LEHNER), hence    *)
(*    the places of strict first and second kind, by the definitions.        *)
(*  - Over a supersingular place the second reduction is Frobenius of the    *)
(*    first (the Kronecker law of a place specialization, and Frobenius      *)
(*    twice is the identity there): w maps the annulus over xs e into the    *)
(*    annulus over Frobenius (xs e).                                         *)
(*  - The fixed parts of the domains. Over a cusp: w exchanges the infinity  *)
(*    side and the zero side (X0NQ_INFTY_SIDE_ATKIN_LEHNER_IFF). Over an     *)
(*    affine place:                                                          *)
(*    the modular unit u = Delta(z)/Delta(q z) has neither zero nor pole at  *)
(*    a place whose reduction is affine, and w u = q^12 / u                  *)
(*    (X0NQ_ATKIN_LEHNER_BAR_MODULAR_UNIT); the value of u is a unit of v    *)
(*    exactly on the first domain; on the second domain u / q^12 is integral *)
(*    for the second chart and so has an integral value (the pointwise law   *)
(*    of the chart).                                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

let mg_x0model_swap_saved_tie = !type_invention_error;;
(* The needs lines. The covering vocabulary comes first: its files of        *)
(* glued curves use the name places as a variable and must be read before    *)
(* ANT/number_field_places.ml, which the files of the model bring.           *)
type_invention_error := false;;
needs "FLT/mg_cover_swap_morphism.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cusps_al.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_modular_unit_residue.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_frame.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_atkinlehner_legs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := false;;
needs "FLT/atkinlehnerunitseries.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseriesord.ml";;
type_invention_error := true;;

let mg_x0model_swap_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A power of a nonunit of a valuation subring is a nonunit: with p in v     *)
(* and 1/p not in v, the power p^n, n > 0, lies in v, is not 0, and its      *)
(* inverse is not in v. (VALUATION_SUBRING_NONUNIT_POW of FLT/               *)
(* valkronecker.ml, a file that this one does not need, has the statement    *)
(* for the elements of the maximal ideal; this is the form for an element    *)
(* that is not 0.)                                                           *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_NONZERO_NONUNIT_POW = prove
 (`!(k:A ring) v p n.
        valuation_subring k v /\ p IN v /\ ~(ring_inv k p IN v) /\ ~(n = 0)
        ==> ring_pow k p n IN v /\ ~(ring_pow k p n = ring_0 k) /\
            ~(ring_inv k (ring_pow k p n) IN v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_inv k (ring_0 k:A) IN v)` THEN
    REWRITE_TAC[RING_INV_0] THEN ASM_MESON_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_POW; FIELD_POW_EQ_0; RING_INV_POW] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `ring_inv k (p:A)`; `n:num`]
    VALUATION_SUBRING_POW_IN) THEN
  ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* For a nonunit c of a valuation subring v (c in v, 1/c not in v) and a     *)
(* with 1/a in v, the quotient a / c, written as the inverse of c / a, is    *)
(* not in v.                                                                 *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_NONUNIT_QUOTIENT = prove
 (`!(k:A ring) v c a.
        valuation_subring k v /\ c IN v /\ ~(c = ring_0 k) /\
        ~(ring_inv k c IN v) /\
        a IN ring_carrier k /\ ~(a = ring_0 k) /\ ring_inv k a IN v
        ==> ~(ring_inv k (ring_mul k c (ring_inv k a)) IN v)`,
  let lemma = prove
   (`!k a c:A. field k /\ a IN ring_carrier k /\ c IN ring_carrier k /\
               ~(a = ring_0 k) /\ ~(c = ring_0 k)
               ==> ring_mul k (ring_inv k (ring_mul k c (ring_inv k a)))
                              (ring_inv k a) = ring_inv k c`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`;
    `ring_inv k (ring_mul k c (ring_inv k (a:A)))`; `ring_inv k (a:A)`]
   IN_SUBRING_MUL) THEN
  ASM_SIMP_TAC[lemma]);;

(* ------------------------------------------------------------------------- *)
(* The value of a function at the image of a rational place under an         *)
(* involution s of the function field over the constants, when s u = c / u   *)
(* for a constant c and u has neither zero nor pole at the place P: u lies   *)
(* in P and in s P, its value at P is not 0, and its value at s P is c       *)
(* divided by its value at P.                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_INVOLUTION_INV = prove
 (`!k l (h:A->B) s P u c.
        field_extension (k,l) h /\ ring_automorphism l s /\
        (!a. a IN ring_carrier k ==> s(h a) = h a) /\
        (!x. s(s x) = x) /\
        curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
        u IN ring_carrier l /\ ~(u = ring_0 l) /\ curve_ord l P u = &0 /\
        c IN ring_carrier k /\
        s u = ring_mul l (h c) (ring_inv l u)
        ==> u IN P /\ ~(curve_eval (k,l) h P u = ring_0 k) /\
            u IN IMAGE s P /\
            curve_eval (k,l) h (IMAGE s P) u =
            ring_mul k c (ring_inv k (curve_eval (k,l) h P u))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe au fc inv pl dg ul unz ord cc su" THEN
  USE_THEN "pl" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u:B`]
    CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN P` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) u IN P` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) u IN ring_carrier l` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) P ((s:B->B) u) =
    ring_mul k c (ring_inv k (curve_eval (k,l) h P u))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `(h:A->B) c`; `ring_inv l (u:B)`] CURVE_EVAL_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`]
      CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u:B`]
      CURVE_EVAL_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_EVAL_NONZERO THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(s:B->B) u` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `I:A->A`;
                   `P:B->bool`; `(s:B->B) u`] CURVE_EVAL_IMAGE) THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* An involution s of the function field over the constants and a function   *)
(* u with neither zero nor pole at the image s Q of a rational place Q.      *)
(* Then 1 / (s u) lies in Q, and its value at Q is the inverse of the value  *)
(* of u at s Q.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_INVOLUTION_IMAGE_INV = prove
 (`!k l (h:A->B) s Q u.
        field_extension (k,l) h /\ ring_automorphism l s /\
        (!a. a IN ring_carrier k ==> s(h a) = h a) /\
        (!x. s(s x) = x) /\
        curve_place (k,l) h Q /\ curve_place_degree (k,l) h Q = 1 /\
        curve_place_degree (k,l) h (IMAGE s Q) = 1 /\
        u IN ring_carrier l /\ ~(u = ring_0 l) /\
        curve_ord l (IMAGE s Q) u = &0
        ==> ring_inv l (s u) IN Q /\
            curve_eval (k,l) h Q (ring_inv l (s u)) =
            ring_inv k (curve_eval (k,l) h (IMAGE s Q) u)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe au fc inv pl dg dgi ul unz ord" THEN
  USE_THEN "pl" (STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (s:B->B) Q)`
  (LABEL_TAC "pli") THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:A->A` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (s:B->B) (IMAGE s Q) = Q` (LABEL_TAC "ss") THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    USE_THEN "inv" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) u IN ring_carrier l /\ ~(s u = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM;
                    RING_MONOMORPHISM_EQ_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `IMAGE (s:B->B) Q`; `u:B`] CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                 `(s:B->B) u`] CURVE_PLACE_UNIT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                 `(s:B->B) u`] CURVE_EVAL_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `I:A->A`;
                 `IMAGE (s:B->B) Q`; `u:B`] CURVE_EVAL_IMAGE) THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM]);;

(* ========================================================================= *)
(* THE INVOLUTION.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution of the function field of level N q over a     *)
(* field k0 with a homomorphism from the rationals: a ring automorphism      *)
(* that fixes the constants and extends the involution over the rationals    *)
(* along the coefficient map. (The statement of                              *)
(* ATKIN_LEHNER_BAR_IN_GALOIS_GROUP of FLT/drlevelgeomautplace.ml, a         *)
(* file that this one does not need, with the automorphism clauses written   *)
(* out.)                                                                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq
        ==> ring_automorphism (modular_function_field_bar k0 hq (N * q))
              (atkin_lehner_bar k0 hq N q) /\
            (!c. c IN ring_carrier k0
                 ==> atkin_lehner_bar k0 hq N q (laurent_const k0 c) =
                     laurent_const k0 c) /\
            is_base_change_aut_of k0 hq
              (x0_function_field_full rational_field (N * q))
              (atkin_lehner_involution_full N q)
              (atkin_lehner_bar k0 hq N q) /\
            atkin_lehner_bar k0 hq N q IN
            group_carrier
             (galois_group
               (k0,laurent_base_change (rational_field,k0) hq
                     (x0_function_field_full rational_field (N * q)))
               (laurent_const k0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ATKIN_LEHNER_BAR; modular_function_field_bar] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`;
    `x0_function_field_full rational_field (N * q)`;
    `atkin_lehner_involution_full N q`] BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD];
      REWRITE_TAC[x0_function_field_full;
                  SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
                  ATKIN_LEHNER_INVOLUTION_FULL] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
        SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
        REWRITE_TAC[RING_AUTOMORPHISM_I]]];
    ALL_TAC] THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution over the rationals is an involution of the    *)
(* full function field of level N p: when an Atkin-Lehner automorphism       *)
(* exists, the chosen one swaps j(q^d) and j(q^(d p)) for the divisors d of  *)
(* N, so its square fixes the generators j(q^d), d dividing N p; otherwise   *)
(* it is the identity.                                                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ATKIN_LEHNER_INVOLUTION_FULL_SQUARE = prove
 (`!N p x.
        ~(N = 0) /\ prime p /\ ~(p divides N) /\
        x IN ring_carrier(x0_function_field_full rational_field (N * p))
        ==> atkin_lehner_involution_full N p
              (atkin_lehner_involution_full N p x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `?s. s IN group_carrier
              (galois_group
                (rational_field,
                 x0_function_field_full rational_field (N * p))
                (laurent_const rational_field)) /\
        is_atkin_lehner_aut_full N p s`
  THENL
   [ALL_TAC; ASM_REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL; I_THM]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL) THEN
  REWRITE_TAC[IS_ATKIN_LEHNER_AUT_FULL] THEN DISCH_THEN(LABEL_TAC "al") THEN
  MP_TAC(SPECL [`N:num`; `p:num`] ATKIN_LEHNER_INVOLUTION_FULL_GALOIS) THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (x0_function_field_full rational_field (N * p),
      x0_function_field_full rational_field (N * p))
     (atkin_lehner_involution_full N p)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N * p`; `x0_function_field_full rational_field (N * p)`;
    `atkin_lehner_involution_full N p o atkin_lehner_involution_full N p`;
    `I:(((1->num)->real)#((1->num)->real)->bool)->
       (((1->num)->real)#((1->num)->real)->bool)`]
   X0_FUNCTION_FIELD_FULL_HOM_EXT) THEN
  REWRITE_TAC[o_THM; I_THM; RING_HOMOMORPHISM_I] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `p divides d` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      SUBGOAL_THEN `p * e = e * p` SUBST_ALL_TAC THENL
       [MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
      SUBGOAL_THEN `~(e = 0) /\ e divides N` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `~(e * p = 0)` THEN
          REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN SIMP_TAC[];
          UNDISCH_TAC `(e * p) divides (N * p)` THEN
          ASM_MESON_TAC[DIVIDES_RMUL2_EQ; PRIME_IMP_NZ]];
        ALL_TAC] THEN
      REMOVE_THEN "al" (MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `d divides N` ASSUME_TAC THENL
       [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC `p:num` THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `d divides (N * p)` THEN REWRITE_TAC[MULT_SYM];
          ONCE_REWRITE_TAC[COPRIME_SYM] THEN
          ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
        ALL_TAC] THEN
      REMOVE_THEN "al" (MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC
     `x:((1->num)->real)#((1->num)->real)->bool`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution of the function field of level N q over k0    *)
(* is an involution: the base change of an involution.                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ATKIN_LEHNER_BAR_INVOLUTION = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N)
        ==> !x. atkin_lehner_bar k0 hq N q (atkin_lehner_bar k0 hq N q x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC BASE_CHANGE_AUT_INVOLUTION THEN
  MAP_EVERY EXISTS_TAC
   [`k0:B ring`; `hq:real->B`;
    `x0_function_field_full rational_field (N * q)`;
    `atkin_lehner_involution_full N q`] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_FULL_GALOIS) THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SMT_TAC[PERMUTES_IN_IMAGE];
    MATCH_MP_TAC X0NQ_ATKIN_LEHNER_INVOLUTION_FULL_SQUARE THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The modular unit u = Delta(z)/Delta(q z) under the Atkin-Lehner           *)
(* involution of level N q: w u = q^12 / u (the base change of               *)
(* ATKIN_LEHNER_INVOLUTION_FULL_MODULAR_UNIT_SERIES; it asks an              *)
(* Atkin-Lehner automorphism over the rationals to exist).                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_ATKIN_LEHNER_BAR_MODULAR_UNIT = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N)
        ==> atkin_lehner_bar k0 hq N q
              (laurent_coeffmap (rational_field,k0) hq
                (modular_unit_series q)) =
            ring_mul (laurent_field k0)
             (laurent_const k0 (ring_pow k0 (ring_of_num k0 q) 12))
             (ring_inv (laurent_field k0)
               (laurent_coeffmap (rational_field,k0) hq
                 (modular_unit_series q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_unit_series q IN
    ring_carrier(x0_function_field_full rational_field (N * q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `q:num`; `N * q`]
      X0_FUNCTION_FIELD_FULL_MONO) THEN
    ANTS_TAC THENL
     [MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]; REWRITE_TAC[SUBSET]] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[is_base_change_aut_of] THEN
  DISCH_THEN(MP_TAC o SPEC `modular_unit_series q` o
    el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    ATKIN_LEHNER_INVOLUTION_FULL_MODULAR_UNIT_SERIES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
     EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `modular_unit_series q IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_UNIT_SERIES_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(laurent_field(rational_field))` ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
    `ring_homomorphism (laurent_field rational_field,laurent_field k0)
       (laurent_coeffmap (rational_field,k0) (hq:real->B))`);
    MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ
     (ASSUME `field(laurent_field(rational_field))`) (ASSUME
      `ring_homomorphism (laurent_field rational_field,laurent_field k0)
         (laurent_coeffmap (rational_field,k0) (hq:real->B))`));
    LAURENT_CONST; RING_INV; FIELD_RATIONAL_FIELD;
    LAURENT_COEFFMAP_CONST; IN_RATIONAL_FIELD; RATIONAL_CLOSED] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(&q:real) pow 12 =
    ring_pow rational_field (ring_of_num rational_field q) 12`
  SUBST1_TAC THENL [REWRITE_TAC[RATIONAL_FIELD_OPS]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
                (ASSUME `ring_homomorphism(rational_field,k0) (hq:real->B)`);
               RING_OF_NUM;
               MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
                (ASSUME
                  `ring_homomorphism(rational_field,k0) (hq:real->B)`)]);;

(* ========================================================================= *)
(* THE TWO REDUCTIONS OF A PLACE.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Both reductions of a place of level N q are places of the function field  *)
(* of X_0(N) over k: the restrictions along the two degeneracy maps, which   *)
(* are finite for q prime, then the place map.                               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_REDUCE_PLACES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> curve_place (k,x0_function_field k N) (laurent_const k)
              (place_spec_reduce_fst k0 hq N q sp W) /\
            curve_place (k,x0_function_field k N) (laurent_const k)
              (place_spec_reduce_snd k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[place_specialization] THEN STRIP_TAC THEN
  REWRITE_TAC[place_spec_reduce_fst; place_spec_reduce_snd] THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     CURVE_PLACE_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
        ASM_SIMP_TAC[FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME];
        UNDISCH_TAC
         `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W` THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]];
      REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
      `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
      `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     CURVE_PLACE_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
        ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
        UNDISCH_TAC
         `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
                      (laurent_const k0) W` THEN
        REWRITE_TAC[curve_place; o_THM; hecke_beta_bar] THEN
        ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; PRIME_IMP_NZ]];
      REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Over a supersingular place the second reduction is the image of the       *)
(* first under Frobenius: one of the two reductions is Frobenius of the      *)
(* other (the Kronecker law of a place specialization), Frobenius twice      *)
(* fixes a supersingular place, and Frobenius is one to one on places.       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_REDUCE_SS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ ~(q divides N) /\
        field k /\ ring_char k = q /\ algebraically_closed_field k /\
        perfect_field k /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        place_spec_reduce_fst k0 hq N q sp W IN ss_places q N k
        ==> place_spec_reduce_snd k0 hq N q sp W =
            IMAGE (FST(arith_frob_c k q N))
                  (place_spec_reduce_fst k0 hq N q sp W)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 hh pq nz nd fk ch ac pf ps pl ss" THEN
  SUBGOAL_THEN
   `(!y. curve_place (k:A ring,x0_function_field k N) (laurent_const k) y
         ==> IMAGE (FST(arith_frob_c k q N)) y =
             frob_on_places_geom_level k q N y) /\
    (!y. y IN ss_places q N (k:A ring)
         ==> IMAGE (FST(arith_frob_c k q N)) y IN ss_places q N k) /\
    (!y. y IN ss_places q N (k:A ring)
         ==> IMAGE (FST(arith_frob_c k q N))
                   (IMAGE (FST(arith_frob_c k q N)) y) = y) /\
    (!y. y IN ss_places q N (k:A ring)
         ==> curve_place (k,x0_function_field k N) (laurent_const k) y) /\
    (!y y'. curve_place (k:A ring,x0_function_field k N) (laurent_const k) y /\
            curve_place (k,x0_function_field k N) (laurent_const k) y' /\
            frob_on_places_geom_level k q N y =
            frob_on_places_geom_level k q N y'
            ==> y = y')`
  (CONJUNCTS_THEN2 (LABEL_TAC "f1") (CONJUNCTS_THEN2 (LABEL_TAC "f2")
    (CONJUNCTS_THEN2 (LABEL_TAC "f3") (CONJUNCTS_THEN2 (LABEL_TAC "f4")
      (LABEL_TAC "f5"))))) THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ARITH_FROB_C_SMUL_EQ_FROB_ON_PLACES THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ARITH_FROB_C_SMUL_MEM_SS_PLACES THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC X0_SS_PLACES_FROB_SQ_FIXED THEN ASM_REWRITE_TAC[];
      SIMP_TAC[SS_PLACES; IN_ELIM_THM];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `q:num`; `N:num`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "W"] X0NQ_SWAP_REDUCE_PLACES THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ps" (MP_TAC o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [place_specialization]) THEN
  REWRITE_TAC[place_spec_d1] THEN
  DISCH_THEN(fun th -> USE_THEN "pl" (MP_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[GSYM place_spec_reduce_fst; GSYM place_spec_reduce_snd] THEN
  USE_THEN "ss" MP_TAC THEN
  W(fun gl -> SPEC_TAC
     (mg_x8_term gl (Xf("place_spec_reduce_snd",
        [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "sp"; Xv "W"])),
      `y2:(((1->num)->A)#((1->num)->A)->bool)->bool`)) THEN
  W(fun gl -> SPEC_TAC
     (mg_x8_term gl (Xf("place_spec_reduce_fst",
        [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "sp"; Xv "W"])),
      `y1:(((1->num)->A)#((1->num)->A)->bool)->bool`)) THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["f1"; "f2"; "f3"; "f4"; "f5"] THEN
  MESON_TAC[]);;

(* ========================================================================= *)
(* THE MODULAR UNIT AT A PLACE AND AT ITS IMAGE.                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A place of level N q that is not cuspidal (j takes a value of v there)    *)
(* is not a pole of j.                                                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_NOT_CUSPIDAL_J = prove
 (`!(k0:B ring) (hq:real->B) N q v P.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        v SUBSET ring_carrier k0 /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) P /\
        ~prolong_tuple_is_cuspidal k0 hq N q v P
        ==> modular_jbar k0 hq IN P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_IS_CUSPIDAL; NOT_FORALL_THM; NOT_IMP;
              INT_NOT_LE] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `laurent_const k0 (a:B) IN P` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k0 (a:B) IN
    ring_carrier(modular_function_field_bar k0 hq (N * q))`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jbar k0 hq IN
    ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  ASSUME_TAC THENL
   [REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC MODULAR_JBAR_IN_BASE_CHANGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (modular_function_field_bar k0 hq (N * q))
      (modular_jbar k0 hq) (laurent_const k0 (a:B)) IN P`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
      `laurent_const (k0:B ring)`;
      `P:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `ring_sub (modular_function_field_bar k0 hq (N * q))
         (modular_jbar k0 hq) (laurent_const k0 (a:B))`]
     CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
    ASM_SIMP_TAC[RING_SUB] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC INT_LT_IMP_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jbar k0 hq =
    ring_add (modular_function_field_bar k0 hq (N * q))
      (ring_sub (modular_function_field_bar k0 hq (N * q))
         (modular_jbar k0 hq) (laurent_const k0 (a:B)))
      (laurent_const k0 a)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r x y) y = (x:A)`];
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The series of the modular unit is not 0: Delta is not 0, and the          *)
(* substitution q -> q^p is one to one.                                      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_UNIT_SERIES_NONZERO = prove
 (`!p. ~(p = 0)
       ==> ~(modular_unit_series p = ring_0(laurent_field rational_field))`,
  GEN_TAC THEN DISCH_TAC THEN ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  SUBGOAL_THEN `field(laurent_field rational_field)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `delta_series_n p IN ring_carrier(laurent_field rational_field)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `p:num`; `delta_series`]
      LAURENT_QEXPAND) THEN
    ASM_SIMP_TAC[delta_series_n; DELTA_SERIES_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(delta_series_n p = ring_0(laurent_field rational_field))`
  ASSUME_TAC THENL
   [REWRITE_TAC[delta_series_n] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`rational_field`; `p:num`; `delta_series`;
      `ring_0(laurent_field rational_field)`] LAURENT_QEXPAND_INJECTIVE) THEN
    ASM_REWRITE_TAC[DELTA_SERIES_IN_CARRIER; RING_0;
                    DELTA_SERIES_NONZERO] THEN
    MP_TAC(ISPECL [`rational_field`; `p:num`]
      RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[modular_unit_series; FIELD_MUL_EQ_0; RING_INV;
               DELTA_SERIES_IN_CARRIER; FIELD_INV_EQ_0;
               DELTA_SERIES_NONZERO]);;

(* ------------------------------------------------------------------------- *)
(* The modular unit u = Delta(z)/Delta(q z) in the function field of level   *)
(* N q: it lies in the field, is not 0, and w u = q^12 / u in the field.     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_UNIT_BASICS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N)
        ==> modular_unit_series q IN
            ring_carrier(x0_function_field_full rational_field (N * q)) /\
            laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ~(laurent_coeffmap (rational_field,k0) hq (modular_unit_series q) =
              ring_0(modular_function_field_bar k0 hq (N * q))) /\
            ring_pow k0 (ring_of_num k0 q) 12 IN ring_carrier k0 /\
            atkin_lehner_bar k0 hq N q
              (laurent_coeffmap (rational_field,k0) hq
                (modular_unit_series q)) =
            ring_mul (modular_function_field_bar k0 hq (N * q))
             (laurent_const k0 (ring_pow k0 (ring_of_num k0 q) 12))
             (ring_inv (modular_function_field_bar k0 hq (N * q))
               (laurent_coeffmap (rational_field,k0) hq
                 (modular_unit_series q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_unit_series q IN ring_carrier(laurent_field rational_field) /\
    ~(modular_unit_series q = ring_0(laurent_field rational_field))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_UNIT_SERIES_IN_CARRIER;
                 X0NQ_SWAP_UNIT_SERIES_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_unit_series q IN
    ring_carrier(x0_function_field_full rational_field (N * q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `q:num`; `N * q`]
      X0_FUNCTION_FIELD_FULL_MONO) THEN
    ANTS_TAC THENL
     [MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL]; REWRITE_TAC[SUBSET]] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULAR_UNIT_SERIES_MEM_MODULAR_FUNCTION_FIELD_FULL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_MODULAR_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k0) (hq:real->B)
      (modular_unit_series q) IN
    ring_carrier
     (subfield_generated (laurent_field k0)
       (IMAGE (laurent_const k0) (ring_carrier k0) UNION
        IMAGE (laurent_coeffmap (rational_field,k0) hq)
              (ring_carrier
                (x0_function_field_full rational_field (N * q)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`modular_unit_series q`; `ring_0(laurent_field rational_field)`]) THEN
    ASM_SIMP_TAC[RING_0] THEN
    MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[];
    SIMP_TAC[RING_POW; RING_OF_NUM];
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    ASM_SMT_TAC[RING_INV_SUBFIELD_GENERATED_FIELD; LAURENT_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* At a rational place P of level N q that is not a pole of j the modular    *)
(* unit u has a value that is not 0, and its value at the image of P under   *)
(* the Atkin-Lehner involution is q^12 divided by its value at P.            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_UNIT_VALUE = prove
 (`!(k0:B ring) (hq:real->B) N q P.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N) /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) P /\
        curve_place_degree (k0,modular_function_field_bar k0 hq (N * q))
                           (laurent_const k0) P = 1 /\
        modular_jbar k0 hq IN P
        ==> laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
            IN P /\
            ~(curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                (laurent_const k0) P
                (laurent_coeffmap (rational_field,k0) hq
                  (modular_unit_series q)) = ring_0 k0) /\
            laurent_coeffmap (rational_field,k0) hq (modular_unit_series q)
            IN IMAGE (atkin_lehner_bar k0 hq N q) P /\
            curve_eval (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) (IMAGE (atkin_lehner_bar k0 hq N q) P)
              (laurent_coeffmap (rational_field,k0) hq
                (modular_unit_series q)) =
            ring_mul k0 (ring_pow k0 (ring_of_num k0 q) 12)
             (ring_inv k0
               (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                 (laurent_const k0) P
                 (laurent_coeffmap (rational_field,k0) hq
                   (modular_unit_series q))))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 hh nz pq nd pl dg jp" THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SWAP_UNIT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension (k0:B ring,modular_function_field_bar k0 hq (N * q))
      (laurent_const k0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`;
    `P:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_EVAL_INVOLUTION_INV THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE FIXED PARTS OF THE TWO DOMAINS.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution maps the fixed part of the first domain into  *)
(* the fixed part of the second: the second reduction of w P is the first    *)
(* reduction of P; over a cusp the infinity side goes to the zero side; over *)
(* an affine place the value of the modular unit at w P is q^12 divided by   *)
(* its value at P, a unit of v.                                              *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_FIXED_DOM_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic Ws P.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        valuation_subring k0 v /\ ring_of_num k0 q IN v /\
        ~(ring_inv k0 (ring_of_num k0 q) IN v) /\
        P IN x0nq_fixed_dom_fst k k0 hq N q v red sp Ws
        ==> IMAGE (atkin_lehner_bar k0 hq N q) P IN
            x0nq_fixed_dom_snd k k0 hq N q v red sp Ws`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[x0nq_fixed_dom_fst; x0nq_fixed_dom_snd; IN_ELIM_THM] THEN
  INTRO_TAC "fk0 ac alg pq nz nd vl fk ch hr ha hb ps vs qv qni pl r1p fx \
             nss cs" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ (v:B->bool) SUBSET ring_carrier k0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; valuation_subring; subring_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aw")
   (CONJUNCTS_THEN2 (LABEL_TAC "cw") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv") THEN
  SUBGOAL_THEN
   `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
      (laurent_const k0) (IMAGE (atkin_lehner_bar k0 hq N q) P)`
  (LABEL_TAC "wpl") THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (atkin_lehner_bar (k0:B ring) hq N q)
          (IMAGE (atkin_lehner_bar k0 hq N q) P) = P`
  (LABEL_TAC "ww") THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    USE_THEN "inv" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_REDUCE_SND_ATKIN_LEHNER THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r2w") THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REMOVE_THEN "cs" MP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_REDUCE_FST_NOT_AFFINE_OF_CUSPIDAL THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
      `P:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     X0NQ_SWAP_NOT_CUSPIDAL_J) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N * q`;
      `P:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
      `P:(((1->num)->B)#((1->num)->B)->bool)->bool`]
     X0NQ_SWAP_UNIT_VALUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_NONUNIT_QUOTIENT THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    MATCH_MP_TAC VALUATION_SUBRING_NONZERO_NONUNIT_POW THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic";
      Xf("IMAGE",[Xf("atkin_lehner_bar",
                     [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"]); Xv "P"])]
     X0NQ_INFTY_SIDE_ATKIN_LEHNER_IFF THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* For a place Q of level N q whose second reduction is affine: the image    *)
(* w Q is not a pole of j (its first reduction is the second reduction of    *)
(* Q), so the modular unit u has neither zero nor pole at w Q; hence         *)
(* 1 / (w u) lies in Q and its value at Q is the inverse of the value of u   *)
(* at w Q.                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_INV_UNIT_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic Q.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        valuation_subring k0 v /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) Q /\
        is_affine_geom_place k N (place_spec_reduce_snd k0 hq N q sp Q)
        ==> ring_inv (modular_function_field_bar k0 hq (N * q))
              (atkin_lehner_bar k0 hq N q
                (laurent_coeffmap (rational_field,k0) hq
                  (modular_unit_series q))) IN Q /\
            curve_eval (k0,modular_function_field_bar k0 hq (N * q))
              (laurent_const k0) Q
              (ring_inv (modular_function_field_bar k0 hq (N * q))
                (atkin_lehner_bar k0 hq N q
                  (laurent_coeffmap (rational_field,k0) hq
                    (modular_unit_series q)))) =
            ring_inv k0
             (curve_eval (k0,modular_function_field_bar k0 hq (N * q))
               (laurent_const k0) (IMAGE (atkin_lehner_bar k0 hq N q) Q)
               (laurent_coeffmap (rational_field,k0) hq
                 (modular_unit_series q)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz nd vl fk ch hr ha hb ps vs pl af" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ (v:B->bool) SUBSET ring_carrier k0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ; valuation_subring; subring_of]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aw")
   (CONJUNCTS_THEN2 (LABEL_TAC "cw") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv") THEN
  SUBGOAL_THEN
   `field_extension (k0:B ring,modular_function_field_bar k0 hq (N * q))
      (laurent_const k0)`
  (LABEL_TAC "fe") THENL
   [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
      (laurent_const k0) (IMAGE (atkin_lehner_bar k0 hq N q) Q)`
  (LABEL_TAC "wpl") THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "Q"] X0NQ_REDUCE_FST_ATKIN_LEHNER THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r1w") THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic";
    Xf("IMAGE",[Xf("atkin_lehner_bar",
                   [Xv "k0"; Xv "hq"; Xv "N"; Xv "q"]); Xv "Q"])]
   X0NQ_REDUCE_FST_NOT_AFFINE_OF_CUSPIDAL THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `IMAGE (atkin_lehner_bar (k0:B ring) hq N q)
           (Q:(((1->num)->B)#((1->num)->B)->bool)->bool)`]
   X0NQ_SWAP_NOT_CUSPIDAL_J) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`;
    `Q:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`;
    `IMAGE (atkin_lehner_bar (k0:B ring) hq N q)
           (Q:(((1->num)->B)#((1->num)->B)->bool)->bool)`]
   MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SWAP_UNIT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    [CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th);
     CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`; `q:num`;
    `IMAGE (atkin_lehner_bar (k0:B ring) hq N q)
           (Q:(((1->num)->B)#((1->num)->B)->bool)->bool)`]
   ORD_COEFF_EMB_MODULAR_UNIT_SERIES_EQ_0_OF_NOT_IS_CUSP) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_EVAL_INVOLUTION_IMAGE_INV THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 1 / (w u) is an integer of the second chart: the modular unit u is a      *)
(* unit of the integers of the first chart (it is integral there with        *)
(* nonzero residue), and the integers of the second chart are the            *)
(* w-preimage of those of the first.                                         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_INV_UNIT_SND_INTEGER = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    redbar iota w1 r1 w2 r2.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        algebraically_closed_field k /\ IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (k,red)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> ring_inv (modular_function_field_bar k0 hq (N * q))
              (atkin_lehner_bar k0 hq N q
                (laurent_coeffmap (rational_field,k0) hq
                  (modular_unit_series q))) IN w2`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz nd vl fk ch hr ha hb ps ack im ker pt" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "aw" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv") THEN
  SUBGOAL_THEN
   `field(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    ring_homomorphism
     (modular_function_field_bar k0 hq (N * q),
      modular_function_field_bar k0 hq (N * q))
     (atkin_lehner_bar k0 hq N q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
        MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
      ASM_SIMP_TAC[field_extension];
      ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SWAP_UNIT_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC
    [CONJUNCT1(CONJUNCT2 th); CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
  ABBREV_TAC
   `u = laurent_coeffmap (rational_field,k0) (hq:real->B)
          (modular_unit_series q)` THEN
  ABBREV_TAC `L = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  ABBREV_TAC `w = atkin_lehner_bar (k0:B ring) hq N q` THEN
  SUBGOAL_THEN
   `(w:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)) u IN ring_carrier L /\
    ring_inv L u IN ring_carrier L /\
    ring_inv L (w u) IN ring_carrier L /\
    w (ring_inv L (w u)) = ring_inv L u`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[RING_INV];
      DISCH_TAC THEN ASM_SIMP_TAC[RING_INV] THEN
      MP_TAC(ISPECL
       [`L:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `L:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `w:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->B)#((1->num)->B)->bool)`] FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "k"; Xv "red"; Xv "redbar"; Xv "iota";
    Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "u"]
   X0F_MODULAR_UNIT_FST_INTEGER THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uw1")
   (CONJUNCTS_THEN2 (LABEL_TAC "ru") (K ALL_TAC))) THEN
  USE_THEN "pt" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "rp1" (el 4 cs) THEN LABEL_TAC "p8" (el 7 cs) THEN
    LABEL_TAC "p9" (el 8 cs)) THEN
  REMOVE_THEN "rp1" (MP_TAC o SPEC `u:((1->num)->B)#((1->num)->B)->bool` o
    el 4 o CONJUNCTS o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "p8" (MP_TAC o SPEC
   `ring_inv L (u:((1->num)->B)#((1->num)->B)->bool)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "p9" (MP_TAC o SPEC
   `ring_inv L
     ((w:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool)) u)`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Atkin-Lehner involution maps the fixed part of the second domain      *)
(* into the fixed part of the first: the first reduction of w P is the       *)
(* second reduction of P; over a cusp the zero side goes to the infinity     *)
(* side; over an affine place 1 / (w u) is an integer of the second chart    *)
(* that lies in every place of the fibre of P, so its value at P, the        *)
(* inverse of the value of u at w P, lies in v (the pointwise law of the     *)
(* chart).                                                                   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_FIXED_DOM_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic
    redbar iota w1 r1 w2 r2 dom2 nodes2 Ws P.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\
        field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        hecke_alpha_bar_integral k0 hq N q /\
        hecke_beta_bar_integral k0 hq N q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        valuation_subring k0 v /\
        algebraically_closed_field k /\ IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        prolongation_tuple k k0 hq q N v red (k,red)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        component_chart (k0,modular_function_field_bar k0 hq (N * q))
          (laurent_const k0) v
          (x0_function_field k N,laurent_const k o red) (w2,iota o r2)
          (dom2,nodes2,place_spec_reduce_snd k0 hq N q sp) /\
        x0nq_fixed_dom_snd k k0 hq N q v red sp Ws SUBSET dom2 /\
        P IN x0nq_fixed_dom_snd k k0 hq N q v red sp Ws
        ==> IMAGE (atkin_lehner_bar k0 hq N q) P IN
            x0nq_fixed_dom_fst k k0 hq N q v red sp Ws`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz nd vl fk ch hr ha hb ps vs ack im ker pt cc \
             sub pin" THEN
  USE_THEN "sub" (MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  DISCH_THEN(fun th -> USE_THEN "pin" (LABEL_TAC "pd" o MATCH_MP th)) THEN
  USE_THEN "pin" (MP_TAC o
    REWRITE_RULE[x0nq_fixed_dom_snd; IN_ELIM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl")
   (CONJUNCTS_THEN2 (LABEL_TAC "r2p") (CONJUNCTS_THEN2 (LABEL_TAC "fx")
     (CONJUNCTS_THEN2 (LABEL_TAC "nss") (LABEL_TAC "cs"))))) THEN
  REWRITE_TAC[x0nq_fixed_dom_fst; IN_ELIM_THM] THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aw")
   (CONJUNCTS_THEN2 (LABEL_TAC "cw") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `curve_place (k0:B ring,modular_function_field_bar k0 hq (N * q))
      (laurent_const k0) (IMAGE (atkin_lehner_bar k0 hq N q) P)`
  (LABEL_TAC "wpl") THENL
   [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
    ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
    ALL_TAC] THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_REDUCE_FST_ATKIN_LEHNER THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r1w") THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REMOVE_THEN "cs" MP_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(K ALL_TAC);
    MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_INFTY_SIDE_ATKIN_LEHNER_IFF THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT] THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_SWAP_INV_UNIT_SND THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N * q`;
    `P:(((1->num)->B)#((1->num)->B)->bool)->bool`]
   MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN DISCH_THEN(LABEL_TAC "dg") THEN
  MG_X8_SPECL_TAC
   [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1";
    Xv "w2"; Xv "r2"] X0NQ_SWAP_INV_UNIT_SND_INTEGER THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "cc" (MP_TAC o el 6 o CONJUNCTS o
    GEN_REWRITE_RULE I [component_chart]) THEN
  DISCH_THEN(fun th -> USE_THEN "pd" (fun pd -> USE_THEN "dg" (fun dg ->
    MP_TAC(MATCH_MP th (CONJ pd dg))))) THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q))
      (atkin_lehner_bar k0 hq N q
        (laurent_coeffmap (rational_field,k0) hq
          (modular_unit_series q)))`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P':(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    STRIP_TAC THEN
    USE_THEN "cc" (MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [component_chart]) THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic"; Xv "P'"] X0NQ_SWAP_INV_UNIT_SND THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE ATKIN-LEHNER INVOLUTION AS AN AUTOMORPHISM OF THE COVERING.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a covering of X_0(N q) of the shape of X0NQ_COVERING_EXPLICIT (the    *)
(* charts of a prolongation tuple, the explicit domains, the two reductions  *)
(* as place maps, the supersingular places enumerated by xs with their       *)
(* Frobenius images as the second nodes, the annulus e the set of the        *)
(* places over xs e): the Atkin-Lehner involution is an automorphism of the  *)
(* covering that swaps the charts, with the identity residue maps and the    *)
(* Frobenius permutation pe of the crossings.                                *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SWAP_AUTOMORPHISM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\
        valuation_lies_over k0 (v,m) q /\
        field k /\ ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        absolute_value k0 abv /\
        (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        prolongation_tuple k k0 hq q N v red (k,red)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        curve_two_component_covering
          (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0)
          (v,abv,ring_of_num k0 q)
          (x0_function_field k N,laurent_const k o red)
          (w1,iota o r1)
          ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) U /\
                place_spec_strict_fst k k0 hq N q sp U} UNION
           x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k),
           ss_places q N k,place_spec_reduce_fst k0 hq N q sp)
          (w2,iota o r2)
          ({U | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                            (laurent_const k0) U /\
                place_spec_strict_snd k k0 hq N q sp U} UNION
           x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k),
           ss_places q N k,place_spec_reduce_snd k0 hq N q sp)
          mm (adom,t1,t2,qe,wd)
          (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e))) /\
        (!e. e < mm
             ==> adom e =
                 {W | curve_place
                       (k0,modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0) W /\
                      place_spec_reduce_fst k0 hq N q sp W = xs e} /\
                 wd e = place_width_char k q N (xs e))
        ==> ?pe. curve_cover_automorphism
                   (k0,modular_function_field_bar k0 hq (N * q))
                   (laurent_const k0) (v,abv)
                   (x0_function_field k N,laurent_const k o red)
                   (w1,iota o r1)
                   ({U | curve_place
                          (k0,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0) U /\
                         place_spec_strict_fst k k0 hq N q sp U} UNION
                    x0nq_fixed_dom_fst k k0 hq N q v red sp
                      (ss_places q N k),
                    place_spec_reduce_fst k0 hq N q sp)
                   (w2,iota o r2)
                   ({U | curve_place
                          (k0,modular_function_field_bar k0 hq (N * q))
                          (laurent_const k0) U /\
                         place_spec_strict_snd k k0 hq N q sp U} UNION
                    x0nq_fixed_dom_snd k k0 hq N q v red sp
                      (ss_places q N k),
                    place_spec_reduce_snd k0 hq N q sp)
                   mm adom
                   (xs,(\e. IMAGE (FST(arith_frob_c k q N)) (xs e)))
                   T (I,I,pe) (atkin_lehner_bar k0 hq N q,I) /\
                 (!e. e < mm
                      ==> xs (pe e) =
                          IMAGE (FST(arith_frob_c k q N)) (xs e))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq nz nd vl fk hr im ker av ub ps pt cov ad" THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_COVER_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "vs qv qnz qni ch ack pf un" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    HECKE_INPUTS_ALL_TRANSPOSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ha")
   (CONJUNCTS_THEN2 (LABEL_TAC "hb") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aw")
   (CONJUNCTS_THEN2 (LABEL_TAC "cw") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_INVOLUTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv") THEN
  USE_THEN "cov" (MP_TAC o REWRITE_RULE[] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "xsur")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "xinj")
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "xin")))))) THEN
  SUBGOAL_THEN
   `!e. e < mm
        ==> ?e'. e' < mm /\
                 (xs:num->(((1->num)->A)#((1->num)->A)->bool)->bool) e' =
                 IMAGE (FST(arith_frob_c (k:A ring) q N)) (xs e)`
  (X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "pe") o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["xsur"; "xin"] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `pe:num->num` THEN
  SUBGOAL_THEN
   `!y. y IN ss_places q N (k:A ring)
        ==> IMAGE (FST(arith_frob_c k q N))
                  (IMAGE (FST(arith_frob_c k q N)) y) = y`
  (LABEL_TAC "fr2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC X0_SS_PLACES_FROB_SQ_FIXED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_SWAP; RING_AUTOMORPHISM_I; I_THM;
              IMAGE_I; o_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!f. f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))
         ==> atkin_lehner_bar k0 hq N q f IN
             ring_carrier(modular_function_field_bar k0 hq (N * q)))`
  (LABEL_TAC "wc") THENL
   [USE_THEN "aw" (fun th ->
      MESON_TAC[th; ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER]);
    ALL_TAC] THEN
  USE_THEN "pt" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [PROLONGATION_TUPLE] th) in
    LABEL_TAC "rp1" (el 4 cs) THEN LABEL_TAC "rp2" (el 5 cs) THEN
    LABEL_TAC "p8" (el 7 cs) THEN LABEL_TAC "p9" (el 8 cs) THEN
    LABEL_TAC "p10" (el 9 cs)) THEN
  SUBGOAL_THEN
   `(!f. f IN w1
         ==> f IN ring_carrier(modular_function_field_bar (k0:B ring) hq
                                 (N * q))) /\
    (!f. f IN w2
         ==> f IN ring_carrier(modular_function_field_bar (k0:B ring) hq
                                 (N * q)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "w1c") (LABEL_TAC "w2c")) THENL
   [USE_THEN "rp1" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    USE_THEN "rp2" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (LABEL_TAC "c2" o CONJUNCT2 o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["pe"; "fr2"; "xin"; "xinj"] THEN
    SMT_TAC[];
    MAP_EVERY X_GEN_TAC
     [`e:num`; `P:(((1->num)->B)#((1->num)->B)->bool)->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(pe:num->num) e < mm` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `(P:(((1->num)->B)#((1->num)->B)->bool)->bool) IN adom (e:num)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
      ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
      ALL_TAC] THEN
    MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_REDUCE_FST_ATKIN_LEHNER THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_SWAP_REDUCE_SS THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `atkin_lehner_bar (k0:B ring) hq N q f IN
      ring_carrier(modular_function_field_bar k0 hq (N * q))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "p8" (MP_TAC o SPEC
     `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "p9" (MP_TAC o SPEC
     `atkin_lehner_bar (k0:B ring) hq N q
        (f:((1->num)->B)#((1->num)->B)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "p10" (MP_TAC o SPEC
     `atkin_lehner_bar (k0:B ring) hq N q
        (f:((1->num)->B)#((1->num)->B)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    X_GEN_TAC `f:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `f IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `atkin_lehner_bar (k0:B ring) hq N q f IN
      ring_carrier(modular_function_field_bar k0 hq (N * q))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "p9" (MP_TAC o SPEC
     `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "p8" (MP_TAC o SPEC
     `atkin_lehner_bar (k0:B ring) hq N q
        (f:((1->num)->B)#((1->num)->B)->bool)`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "p10" (MP_TAC o SPEC
     `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "fd")) THENL
     [ALL_TAC;
      USE_THEN "fd" (ASSUME_TAC o CONJUNCT1 o
        REWRITE_RULE[x0nq_fixed_dom_fst; IN_ELIM_THM])] THEN
    MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_REDUCE_SND_ATKIN_LEHNER THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r2w") THEN
    ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
        ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
        ALL_TAC] THEN
      MG_X8_SPECL_TAC
       [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
        Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_REDUCE_FST_ATKIN_LEHNER THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r1w") THEN
      ASM_REWRITE_TAC[place_spec_strict_snd] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_spec_strict_fst]) THEN
      MESON_TAC[];
      DISJ2_TAC THEN
      MG_X8_SPECL_TAC
       [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
        Xv "sp"; Xv "sppic"; Xf("ss_places",[Xv "q"; Xv "N"; Xv "k"]);
        Xv "P"] X0NQ_SWAP_FIXED_DOM_FST THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `P:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "fd")) THENL
     [ALL_TAC;
      USE_THEN "fd" (ASSUME_TAC o CONJUNCT1 o
        REWRITE_RULE[x0nq_fixed_dom_snd; IN_ELIM_THM])] THEN
    MG_X8_SPECL_TAC
     [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_REDUCE_FST_ATKIN_LEHNER THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r1w") THEN
    ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `I:B->B` THEN
        ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM];
        ALL_TAC] THEN
      MG_X8_SPECL_TAC
       [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
        Xv "sp"; Xv "sppic"; Xv "P"] X0NQ_REDUCE_SND_ATKIN_LEHNER THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "r2w") THEN
      ASM_REWRITE_TAC[place_spec_strict_fst] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [place_spec_strict_snd]) THEN
      MESON_TAC[];
      DISJ2_TAC THEN
      USE_THEN "c2" (fun c2 -> MG_X8_SPECL_TAC
       [Xv "k"; Xv "k0"; Xv "hq"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
        Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1"; Xv "r1";
        Xv "w2"; Xv "r2"; Xt(lhand(rand(concl c2)));
        Xf("ss_places",[Xv "q"; Xv "N"; Xv "k"]);
        Xf("ss_places",[Xv "q"; Xv "N"; Xv "k"]); Xv "P"]
       X0NQ_SWAP_FIXED_DOM_SND) THEN
      ASM_REWRITE_TAC[SUBSET_UNION]];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* X_0(N q) at a prime q not dividing N: the covering by two charts of       *)
(* X0NQ_COVERING_EXPLICIT, and with it the Atkin-Lehner involution as an     *)
(* automorphism of the covering that swaps the charts, with the identity     *)
(* residue maps and the Frobenius permutation of the crossings.              *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_swap_saved_interface;;
type_invention_error := mg_x0model_swap_saved_tie;;
