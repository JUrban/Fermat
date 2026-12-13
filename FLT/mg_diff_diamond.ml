(* ========================================================================= *)
(* The diamond correspondence of X_1(M) on q-expansions of differentials:    *)
(* if om has the q-expansion of a cusp form f of weight 2 on Gamma_1(M)      *)
(* (through an embedding of the base field in C), the correspondence of the  *)
(* diamond automorphism <d> has the q-expansion of the form <d> f            *)
(* (COEFFMAP_DIFF_QEXP_CORRESPONDENCE_DIAMOND_AUT_BAR).                      *)
(*                                                                           *)
(* The complex coefficient map carries the function field into the field of  *)
(* ratios of forms on Gamma_1(M), and the diamond automorphism to the slash  *)
(* by a matrix of Gamma_0(M) with upper left entry d. The derivative         *)
(* theta(j) is a ratio of two forms of level one (the bracket of the         *)
(* numerator and the denominator of j, by the Serre derivative), so that     *)
(* the identity w theta(j) = f can be slashed as an identity between forms.  *)
(* ========================================================================= *)

let mg_diff_diamond_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_diff_hecke.ml";;
type_invention_error := true;;

let mg_diff_diamond_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgd_la",`:((1->num)->A)#((1->num)->A)->bool`);;
new_type_abbrev("mgd_lb",`:((1->num)->B)#((1->num)->B)->bool`);;
new_type_abbrev("mgd_lq",`:((1->num)->real)#((1->num)->real)->bool`);;
new_type_abbrev("mgd_lc",
  `:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* Two ring homomorphisms from Q agree. Coefficient maps from Q through a    *)
(* field k into C, and the derivative theta = q d/dq.                        *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_FIELD_HOMOMORPHISM_INT_FRAC = prove
 (`!(k:A ring) h.
        ring_homomorphism(rational_field,k) h
        ==> !m n. ~(n = &0)
                  ==> h(real_of_int m / real_of_int n) =
                      ring_div k (ring_of_int k m) (ring_of_int k n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `real_of_int m / real_of_int n =
    ring_div rational_field (ring_of_int rational_field m)
     (ring_of_int rational_field n) /\
    ring_unit rational_field (ring_of_int rational_field n)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RING_OF_INT] THEN
    REWRITE_TAC[RATIONAL_FIELD_OF_INT; RATIONAL_FIELD_CLAUSES] THEN
    SIMP_TAC[RATIONAL_FIELD_OPS; RATIONAL_REAL_OF_INT] THEN
    ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_div] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP RING_HOMOMORPHISM_MUL th) o
      lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_OF_INT] THEN MATCH_MP_TAC RING_INV THEN
    REWRITE_TAC[RING_OF_INT];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]));;

let RATIONAL_FIELD_HOMOMORPHISMS_EQ = prove
 (`!(k:A ring) h h'.
        ring_homomorphism(rational_field,k) h /\
        ring_homomorphism(rational_field,k) h'
        ==> !x. rational x ==> h x = h' x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RATIONAL_INT_FRAC; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `m:int`; `n:int`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h':real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_INT_FRAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_INT_FRAC) THEN
  ASM_SIMP_TAC[]);;

let LAURENT_COEFFMAP_RATIONAL_COMPLEX = prove
 (`!(k:B ring) (h:real->B) (io:B->complex) y.
        field k /\ ring_homomorphism (rational_field,k) h /\
        ring_homomorphism (k,complex_ring) io /\
        y IN ring_carrier(laurent_field rational_field)
        ==> laurent_coeffmap (k,complex_ring) io
              (laurent_coeffmap (rational_field,k) h y) =
            laurent_coeffmap (rational_field,complex_ring) Cx y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_COEFF_EQ THEN
  EXISTS_TAC `complex_ring` THEN
  MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`; `y:mgd_lq`]
    LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_COMPLEX_RING; FIELD_RATIONAL_FIELD;
               RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  X_GEN_TAC `i:int` THEN
  MP_TAC(ISPECL [`complex_ring`; `(io:B->complex) o (h:real->B)`; `Cx`]
    RATIONAL_FIELD_HOMOMORPHISMS_EQ) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX; o_THM] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; DISCH_THEN MATCH_MP_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `y:mgd_lq`; `i:int`]
    LAURENT_COEFF_IN_CARRIER) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES;
                  IN_ELIM_THM]);;

let LAURENT_COEFFMAP_LAURENT_THETA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) w.
        field k /\ field l /\ ring_homomorphism (k,l) h /\
        w IN ring_carrier(laurent_field k)
        ==> laurent_coeffmap (k,l) h (laurent_theta k w) =
            laurent_theta l (laurent_coeffmap (k,l) h w)`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `l:B ring` THEN
  ASM_SIMP_TAC[LAURENT_THETA; LAURENT_COEFFMAP] THEN GEN_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; RING_OF_INT;
    LAURENT_COEFF_IN_CARRIER]));;

(* ------------------------------------------------------------------------- *)
(* The q-expansion series of a function with a q-expansion of width 1:       *)
(* theta of it is the series of q d/dq, and the series determines the        *)
(* function on the upper half-plane.                                         *)
(* ------------------------------------------------------------------------- *)

let LAURENT_THETA_EMBED_QCOEFF = prove
 (`!f. qexp1 f
       ==> laurent_theta complex_ring
             (laurent_embed complex_ring
               (\m:1->num. qcoefficient (&1) f (m one))) =
           laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) (qderiv f) (m one))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[laurent_theta] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(MATCH_MP QEXP1_QDERIV th)]) THEN
  SUBGOAL_THEN
   `!a:(1->num)->complex. a IN ring_carrier(powser_ring complex_ring (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
                FINITE_MONOMIAL_VARS_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`;
    `laurent_embed complex_ring
       (\m:1->num. Cx(&(m one)) * qcoefficient (&1) f (m one))`]
    LAURENT_OF_COEFF) THEN
  ASM_SIMP_TAC[LRF_EMBED; FIELD_COMPLEX_RING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:int` THEN
  ASM_SIMP_TAC[LAURENT_COEFF_EMBED; FIELD_COMPLEX_RING; COEFF] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_INT;
              COMPLEX_MUL_RZERO] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM int_of_num_th; INT_OF_NUM_OF_INT]);;

let LAURENT_EMBED_QCOEFF_EQ_IMP = prove
 (`!f g. qexp1 f /\ qexp1 g /\
         laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) =
         laurent_embed complex_ring (\m:1->num. qcoefficient (&1) g (m one))
         ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC QEXP1_UHP_EQ THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(CONJUNCT2(MATCH_MP LAURENT_FIELD FIELD_COMPLEX_RING)) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\m:1->num. qcoefficient (&1) (f:complex->complex) (m one)`;
    `\m:1->num. qcoefficient (&1) (g:complex->complex) (m one)`] o CONJUNCT2)
    THEN
  ASM_REWRITE_TAC[POWSER_RING; IN_ELIM_THM; SUBSET_UNIV; ring_powerseries;
                  COMPLEX_RING_CLAUSES; IN_UNIV; INFINITE;
                  FINITE_MONOMIAL_VARS_1] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(\v:1. n:num)`) THEN REWRITE_TAC[]);;

let QEXP1_LEVEL_ONE = prove
 (`!k f. modular_form k (group_carrier modular_group) f ==> qexp1 f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXP1_GAMMA0 THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `1`] THEN ASM_REWRITE_TAC[GAMMA0_1]);;

let QEXP1_MUL_QEXP1 = prove
 (`!f g. qexp1 f /\ qexp1 g ==> qexp1 (\z. f z * g z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QEXP1_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The level one input: theta(j) is a ratio of two forms of level one, of    *)
(* weights w + 2 and w. With j = a / b, a and b of weight w0, take the       *)
(* denominator b^2 and the numerator b D(a) - D(b) a, D the Serre            *)
(* derivative (the multiples of E2 cancel).                                  *)
(* ------------------------------------------------------------------------- *)

let FIELD_THETA_RATIO_LEMMA = prove
 (`!(r:A ring) a b a' b' t x.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        t IN ring_carrier r /\ x IN ring_carrier r /\
        ~(b = ring_0 r) /\
        a' = ring_add r (ring_mul r (ring_div r a b) b') (ring_mul r b t) /\
        ring_add r x (ring_mul r b' a) = ring_mul r b a'
        ==> ring_mul r t (ring_mul r b b) = x`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let LAURENT_THETA_JQ_LEVEL_ONE = prove
 (`?w D R.
      modular_form w (group_carrier modular_group) D /\
          modular_form (w + 2) (group_carrier modular_group) R /\
      ~(!n. qcoefficient (&1) D n = Cx(&0)) /\
      ring_mul (laurent_field complex_ring)
        (laurent_theta complex_ring (modular_jq complex_ring))
        (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) D (m one))) =
      laurent_embed complex_ring (\m:1->num. qcoefficient (&1) R (m one))`,
  MP_TAC(ISPECL [`complex_ring`; `group_carrier modular_group`]
         MODULAR_JQ_IN_INT_FORM_RATIOS_C) THEN
  REWRITE_TAC[FIELD_COMPLEX_RING; SUBSET_REFL; INT_FORM_RATIOS_C;
              IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`w:num`; `f:complex->complex`; `fd:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
    MATCH_MP INT_SERIES_C_COMPLEX_OF_INTEGRAL_QEXP)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LAURENT_EMBED_QCOEFF_EQ_0]) THEN
  SUBGOAL_THEN `qexp1 f /\ qexp1 fd` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[QEXP1_LEVEL_ONE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form (w + 2) (group_carrier modular_group)
       (serre w (f:complex->complex)) /\
    modular_form (w + 2) (group_carrier modular_group)
        (serre w (fd:complex->complex))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SERRE_MODULAR_FORM]; ALL_TAC] THEN
  ABBREV_TAC
   `R = \z. (fd:complex->complex) z * serre w f z - serre w fd z * f z` THEN
  SUBGOAL_THEN `modular_form ((w + w) + 2) (group_carrier modular_group)
      (R:complex->complex)`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC MODULAR_FORM_SUB THEN CONJ_TAC THENL
     [SUBST1_TAC(ARITH_RULE `(w + w) + 2 = w + (w + 2)`);
      SUBST1_TAC(ARITH_RULE `(w + w) + 2 = (w + 2) + w`)] THEN
    MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 (qderiv f) /\ qexp1 (qderiv fd) /\ qexp1 (R:complex->complex)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[QEXP1_QDERIV]; ASM_SIMP_TAC[QEXP1_QDERIV];
      MATCH_MP_TAC QEXP1_LEVEL_ONE THEN EXISTS_TAC `(w + w) + 2` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`w + w`; `\z. (fd:complex->complex) z * fd z`; `R:complex->complex`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`fd:complex->complex`; `fd:complex->complex`; `fd:complex->complex`;
      `fd:complex->complex`] QEXP1_RATIO_ADD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_embed complex_ring
      (\m:1->num. qcoefficient (&1) (\z. (fd:complex->complex) z * fd z)
       (m one)) =
    ring_mul (laurent_field complex_ring)
     (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) fd (m one)))
     (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) fd (m one)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QEXP1_LAURENT_SERIES_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FIELD_THETA_RATIO_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (f:complex->complex) (m one))`;
    `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (qderiv f) (m one))`;
    `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (qderiv fd) (m one))`] THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; LAURENT_THETA; RING_DIV;
               LAURENT_EMBED_QCOEFF_IN; LAURENT_EMBED_QCOEFF_EQ_0] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`;
      `ring_div (laurent_field complex_ring)
        (laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (f:complex->complex) (m one)))
        (laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (fd:complex->complex) (m one)))`;
      `laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) (fd:complex->complex) (m one))`]
     LAURENT_THETA_MUL) THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; RING_DIV; LAURENT_EMBED_QCOEFF_IN;
                 FIELD_DIV_RMUL; LAURENT_FIELD; LAURENT_EMBED_QCOEFF_EQ_0;
                 LAURENT_THETA_EMBED_QCOEFF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:complex->complex`;
    `\z:complex. qderiv fd z * (f:complex->complex) z`]
   (CONJUNCT1 LAURENT_EMBED_QCOEFF_ADD_CONST)) THEN
  MP_TAC(ISPECL [`qderiv fd`; `f:complex->complex`]
    QEXP1_LAURENT_SERIES_MUL) THEN
  MP_TAC(ISPECL [`qderiv fd`; `f:complex->complex`] QEXP1_MUL_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(\z. (R:complex->complex) z + qderiv fd z * f z) =
    (\z. fd z * qderiv f z)`
  SUBST1_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[FUN_EQ_THM; serre; complex_div] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC QEXP1_LAURENT_SERIES_MUL THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism of a generated subfield, in terms of the operations       *)
(* of the ambient field (the inverse included).                              *)
(* ------------------------------------------------------------------------- *)

let RING_INV_SUBFIELD_GENERATED_GEN = prove
 (`!(r:A ring) s x.
        field r /\ x IN ring_carrier(subfield_generated r s)
        ==> ring_inv r x IN ring_carrier(subfield_generated r s) /\
            ring_inv (subfield_generated r s) x = ring_inv r x`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC IN_SUBFIELD_INV THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ASM_CASES_TAC `x:A = ring_0 r` THENL
     [ASM_REWRITE_TAC[RING_INV_0] THEN
      MP_TAC(ISPEC `subfield_generated r (s:A->bool)` RING_INV_0) THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
      MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]]]);;

let SUBFIELD_GENERATED_ENDOMORPHISM_CLAUSES = prove
 (`!(r:A ring) u (f:A->A).
        field r /\
        ring_homomorphism (subfield_generated r u,subfield_generated r u) f
        ==> f (ring_0 r) = ring_0 r /\ f (ring_1 r) = ring_1 r /\
            (!x. x IN ring_carrier(subfield_generated r u)
                 ==> f x IN ring_carrier(subfield_generated r u) /\
                     f (ring_neg r x) = ring_neg r (f x) /\
                     f (ring_inv r x) = ring_inv r (f x)) /\
            (!x y. x IN ring_carrier(subfield_generated r u) /\
                   y IN ring_carrier(subfield_generated r u)
                   ==> f (ring_add r x y) = ring_add r (f x) (f y) /\
                       f (ring_mul r x y) = ring_mul r (f x) (f y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(subfield_generated r (u:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated r (u:A->bool)`; `subfield_generated r (u:A->bool)`;
    `f:A->A`] FIELD_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A->bool`; `x:A`]
    RING_INV_SUBFIELD_GENERATED_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `u:A->bool`; `(f:A->A) x`]
    RING_INV_SUBFIELD_GENERATED_GEN) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dictionary: the complex coefficient map carries the function field    *)
(* of X_1(M) over k into the field s of ratios of forms on Gamma_1(M), and   *)
(* the diamond automorphism to the slash pull p by a matrix gm of            *)
(* Gamma_0(M) with upper left entry d. The two sides are compared on the     *)
(* generators: the constants and the ratios of forms with integral           *)
(* q-expansions.                                                             *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_BAR_COEFFMAP_SLASH_PULL = prove
 (`!(k:B ring) (h:real->B) M d (io:B->complex) gm p s.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ring_homomorphism (k,complex_ring) io /\
     is_diamond_aut M d (diamond_aut M d) /\
     gm IN congruence_subgroup_0 M /\ (gm$1$1 == &d) (mod &M) /\
     (!w f g. modular_form w (congruence_subgroup_1 M) f /\
      modular_form w (congruence_subgroup_1 M) g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0))
              ==> p (ring_div (laurent_field complex_ring)
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) f (m one)))
                      (laurent_embed complex_ring
                        (\m:1->num. qcoefficient (&1) g (m one)))) =
                  ring_div (laurent_field complex_ring)
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm f)
                      (m one)))
                   (laurent_embed complex_ring
                     (\m:1->num. qcoefficient (&1) (modular_slash (&w) gm g)
                      (m one)))) /\
     s = {x | ?w f g. modular_form w (congruence_subgroup_1 M) f /\
                      modular_form w (congruence_subgroup_1 M) g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) g (m one)))}
     ==> !x. x IN ring_carrier(x1_function_field_bar k h M)
             ==> laurent_coeffmap (k,complex_ring) io x IN s /\
                 laurent_coeffmap (k,complex_ring) io
                   (diamond_aut_bar k h M d x) =
                 p (laurent_coeffmap (k,complex_ring) io x)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pp") MP_TAC) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(SYM th) THEN
    SUBGOAL_THEN
     `!w f g. modular_form w (congruence_subgroup_1 M) f /\
         modular_form w (congruence_subgroup_1 M) g /\
              ~(!n. qcoefficient (&1) g n = Cx(&0))
              ==> ring_div (laurent_field complex_ring)
                    (laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) f (m one)))
                    (laurent_embed complex_ring
                      (\m:1->num. qcoefficient (&1) g (m one))) IN
                  (s:mgd_lc->bool)`
    (LABEL_TAC "sin") THENL
     [REPEAT STRIP_TAC THEN SUBST1_TAC th THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC
       [`w:num`; `f:complex->complex`; `g:complex->complex`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  SUBGOAL_THEN `(gm:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w (ff:complex->complex).
        modular_form w (congruence_subgroup_1 M) ff
        ==> modular_form w (congruence_subgroup_1 M)
            (modular_slash (&w) gm ff)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULAR_FORM_SLASH_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 M`; `s:mgd_lc->bool`]
         FORM_RATIOS_C_SUBFIELD) THEN
  MP_TAC(ISPECL
         [`congruence_subgroup_1 M`; `gm:mat2`; `p:mgd_lc->mgd_lc`;
          `s:mgd_lc->bool`]
    FORM_RATIO_SLASH_PULL_HOM) THEN
  MP_TAC(ISPECL
         [`congruence_subgroup_1 M`; `gm:mat2`; `p:mgd_lc->mgd_lc`;
          `s:mgd_lc->bool`]
    FORM_RATIO_SLASH_PULL_NEG_INV) THEN
  ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
  DISCH_THEN(LABEL_TAC "ni") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mem")
    (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "cst"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cs")) THEN
  SUBGOAL_THEN
   `(p:mgd_lc->mgd_lc) (ring_0 (laurent_field complex_ring)) =
    ring_0 (laurent_field complex_ring) /\
    p (ring_1 (laurent_field complex_ring)) =
    ring_1 (laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(CONJUNCT1(MATCH_MP LAURENT_CONST FIELD_COMPLEX_RING)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC
     [GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
      GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`; `diamond_aut M
          d`]
    BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_c; GSYM x1_function_field;
                  DIAMOND_AUT_IN_GALOIS_GROUP; GSYM diamond_aut_bar] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[is_base_change_aut_of] THEN
  DISCH_THEN(LABEL_TAC "bc") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  ABBREV_TAC `sg = diamond_aut_bar (k:B ring) h M d` THEN
  ASM_SIMP_TAC[X1_FUNCTION_FIELD_BAR; IN_GALOIS_GROUP; ring_automorphism] THEN
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
  ABBREV_TAC
   `gens = IMAGE (laurent_const (k:B ring)) (ring_carrier k) UNION
           int_form_ratios_c k (congruence_subgroup_1 M)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM)
    (LABEL_TAC "fix"))) THEN
  MP_TAC(ISPECL
   [`laurent_field (k:B ring)`; `gens:mgd_lb->bool`; `sg:mgd_lb->mgd_lb`]
   SUBFIELD_GENERATED_ENDOMORPHISM_CLAUSES) THEN
  ASM_SIMP_TAC[LAURENT_FIELD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `io:B->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    MAP_EVERY (fun l -> ASSUME_TAC(MATCH_MP l th))
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
      RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL]) THEN
  MP_TAC(ISPECL
   [`laurent_field (k:B ring)`; `laurent_field complex_ring`;
    `laurent_coeffmap (k:B ring,complex_ring) io`]
   FIELD_HOMOMORPHISM_INV) THEN
  ASM_SIMP_TAC[LAURENT_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(laurent_field (k:B ring))
        ==> laurent_coeffmap (k,complex_ring) io x IN
            ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_COMPLEX_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (laurent_field (k:B ring)) gens) SUBSET
    {x | x IN ring_carrier(subfield_generated (laurent_field k) gens) /\
         laurent_coeffmap (k,complex_ring) io x IN (s:mgd_lc->bool) /\
         laurent_coeffmap (k,complex_ring) io ((sg:mgd_lb->mgd_lb) x) =
         (p:mgd_lc->mgd_lc) (laurent_coeffmap (k,complex_ring) io x)}`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [EXPAND_TAC "gens" THEN REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      USE_THEN "fix" (fun th ->
        ASM_SIMP_TAC[th; LAURENT_COEFFMAP_CONST; FIELD_COMPLEX_RING]) THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      EXPAND_TAC "gens" THEN REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
      ASM_SMT_TAC[LAURENT_CONST];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`rational_field`; `k:B ring`; `h:real->B`; `congruence_subgroup_1
            M`]
      LAURENT_COEFFMAP_INT_FORM_RATIOS_C) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC LAND_CONV [GSYM th] THEN LABEL_TAC "img" th) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:mgd_lq` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [INT_FORM_RATIOS_C] THEN
    REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`w:num`; `f:complex->complex`; `g:complex->complex`;
      `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    SUBGOAL_THEN
     `(y:mgd_lq) IN
      ring_carrier(qexp_function_field_c rational_field
                   (congruence_subgroup_1 M))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rational_field`; `congruence_subgroup_1 M`]
        QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
      REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:mgd_lq) IN ring_carrier(laurent_field rational_field) /\
      diamond_aut M d y IN ring_carrier(laurent_field rational_field)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC QEXP_FIELD_CARRIER_SUBSET THEN
      EXISTS_TAC `congruence_subgroup_1 M` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`M:num`; `d:num`] DIAMOND_AUT_IN_GALOIS_GROUP) THEN
      REWRITE_TAC[IN_GALOIS_GROUP; x1_function_field;
                  x1_function_field_c] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      DISCH_THEN(fun th ->
        ASM_REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]);
      ALL_TAC] THEN
    REMOVE_THEN "bc" (MP_TAC o SPEC `y:mgd_lq`) THEN
    ASM_REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `io:B->complex`; `y:mgd_lq`]
      LAURENT_COEFFMAP_RATIONAL_COMPLEX) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `io:B->complex`;
                   `diamond_aut M d (y:mgd_lq)`]
      LAURENT_COEFFMAP_RATIONAL_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`f:complex->complex`; `g:complex->complex`; `pf:(1->num)->int`;
      `pg:(1->num)->int`] LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `is_diamond_aut M d (diamond_aut M d)` THEN
    REWRITE_TAC[is_diamond_aut] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`w:num`; `f:complex->complex`; `g:complex->complex`;
      `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[slash_qexp_c] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
           [`congruence_subgroup_1 M`; `w:num`; `gm:mat2`;
            `g:complex->complex`]
      FORM_SLASH_QCOEFF_NONZERO) THEN
    ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD] THEN
      EXPAND_TAC "gens" THEN REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      USE_THEN "img" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_UNIQUE THEN
    ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; LAURENT_EMBED_QCOEFF_IN;
                 LAURENT_EMBED_QCOEFF_EQ_0; LAURENT_COEFFMAP;
                 FIELD_RATIONAL_FIELD;
                 RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_field (k:B ring)`; `gens:mgd_lb->bool`]
    SUBFIELD_SUBFIELD_GENERATED) THEN
  ASM_SIMP_TAC[LAURENT_FIELD] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[subfield_of; subring_of; SUBSET]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[subfield_of; subring_of; SUBSET] o check (fun th ->
      can (find_term (fun t ->
        try fst(dest_const t) = "subfield_of" with Failure _ -> false))
      (concl th))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(subfield_generated (laurent_field (k:B ring)) gens)
        ==> ring_inv (laurent_field k) x IN
            ring_carrier(subfield_generated (laurent_field k) gens)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV_SUBFIELD_GENERATED_GEN; LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN (s:mgd_lc->bool)
        ==> ring_inv (laurent_field complex_ring) x IN s`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_SUBFIELD_INV]; ALL_TAC] THEN
  MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  ABBREV_TAC
   `cc = ring_carrier(subfield_generated (laurent_field (k:B ring)) gens)`
  THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN TRY STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An identity between products of q-expansion series of forms is an         *)
(* identity between the forms, and can be slashed by a matrix g of           *)
(* Gamma_0(M): the factors of level one are invariant, and the slash by g    *)
(* undoes the slash by the adjugate of g.                                    *)
(* ------------------------------------------------------------------------- *)

let FORM_QEXP_IDENTITY_SLASH_ADJ = prove
 (`!M kk wd (f:complex->complex) G H D R g.
     modular_form 2 (congruence_subgroup_1 M) f /\
     modular_form kk (congruence_subgroup_1 M) G /\
         modular_form kk (congruence_subgroup_1 M) H /\
     modular_form wd (group_carrier modular_group) D /\
         modular_form (wd + 2) (group_carrier modular_group) R /\
     g IN congruence_subgroup_0 M /\
     ring_mul (laurent_field complex_ring)
      (ring_mul (laurent_field complex_ring)
        (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)))
        (laurent_embed complex_ring
          (\m:1->num. qcoefficient (&1) (modular_slash (&kk) (mat2_adj g) H)
           (m one))))
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) D (m one))) =
     ring_mul (laurent_field complex_ring)
      (laurent_embed complex_ring
        (\m:1->num. qcoefficient (&1) (modular_slash (&kk) (mat2_adj g) G)
         (m one)))
      (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) R (m one)))
     ==> ring_mul (laurent_field complex_ring)
          (ring_mul (laurent_field complex_ring)
            (laurent_embed complex_ring
              (\m:1->num. qcoefficient (&1) (modular_slash (&2) g f) (m one)))
            (laurent_embed complex_ring
             (\m:1->num. qcoefficient (&1) H (m one))))
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) D (m one)))
              =
         ring_mul (laurent_field complex_ring)
          (laurent_embed complex_ring (\m:1->num. qcoefficient (&1) G (m one)))
          (laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) R (m one)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:mat2) IN group_carrier modular_group /\
       mat2_adj g IN congruence_subgroup_0 M /\
           mat2_adj g IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GAMMA0_SUBSET_SL2Z; SUBSET; GAMMA0_ADJ]; ALL_TAC] THEN
  ABBREV_TAC `G' = modular_slash (&kk) (mat2_adj g) (G:complex->complex)` THEN
  ABBREV_TAC `H' = modular_slash (&kk) (mat2_adj g) (H:complex->complex)` THEN
  ABBREV_TAC `f' = modular_slash (&2) g (f:complex->complex)` THEN
  SUBGOAL_THEN
   `modular_form kk (congruence_subgroup_1 M) (G':complex->complex) /\
    modular_form kk (congruence_subgroup_1 M) (H':complex->complex) /\
    modular_form 2 (congruence_subgroup_1 M) (f':complex->complex)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["G'"; "H'"; "f'"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_SLASH_GAMMA0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qexp1 f /\ qexp1 G /\ qexp1 H /\ qexp1 G' /\ qexp1 H' /\ qexp1 f' /\
    qexp1 D /\ qexp1 R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[QEXP1_GAMMA1; QEXP1_LEVEL_ONE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z:complex. ((f:complex->complex) z * H' z) * D z`;
    `\z:complex. (G':complex->complex) z * R z`]
   LAURENT_EMBED_QCOEFF_EQ_IMP) THEN
  ASM_SIMP_TAC[QEXP1_MUL_QEXP1; QEXP1_LAURENT_SERIES_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> modular_slash (&kk) g (H':complex->complex) z = H z /\
            modular_slash (&kk) g (G':complex->complex) z = G z /\
            modular_slash (&wd) g (D:complex->complex) z = D z /\
            modular_slash (&(wd + 2)) g (R:complex->complex) z = R z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`kk:num`; `mat2_adj g`; `H:complex->complex`; `z:complex`]
      SLASH_SLASH_ADJ) THEN
    MP_TAC(ISPECL [`kk:num`; `mat2_adj g`; `G:complex->complex`; `z:complex`]
      SLASH_SLASH_ADJ) THEN
    ASM_REWRITE_TAC[MAT2_ADJ_ADJ] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULAR_FORM_SLASH_INVARIANT THEN
    EXISTS_TAC `group_carrier modular_group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
       ==> ((f':complex->complex) z * H z) * D z = G z * R z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(2 + kk) + wd`; `g:mat2`;
      `\z:complex. ((f:complex->complex) z * H' z) * D z`;
      `\z:complex. (G':complex->complex) z * R z`; `z:complex`]
     SLASH_UHP_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SL2Z_DET_POS]; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ONCE_DEPTH_CONV)
     [ARITH_RULE `(2 + kk) + wd = kk + (wd + 2)`] THEN
    REWRITE_TAC[SLASH_PRODUCT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&1:real`; `\z:complex. ((f':complex->complex) z * H z) * D z`;
    `\z:complex. (G:complex->complex) z * R z`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `\c:num->complex. laurent_embed complex_ring (\m:1->num. c (m one))`) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[QEXP1_MUL_QEXP1; QEXP1_LAURENT_SERIES_MUL]);;

(* Two identities of fractions for the last step.                            *)

let FIELD_RATIO_TRANSFER_LEMMA = prove
 (`!(r:A ring) t ef eg eh ed er.
        field r /\ t IN ring_carrier r /\ ef IN ring_carrier r /\
        eg IN ring_carrier r /\ eh IN ring_carrier r /\
        ed IN ring_carrier r /\ er IN ring_carrier r /\
        ~(eh = ring_0 r) /\
        ring_mul r (ring_div r eg eh) t = ef /\ ring_mul r t ed = er
        ==> ring_mul r (ring_mul r ef eh) ed = ring_mul r eg er`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_RATIO_CANCEL_LEMMA = prove
 (`!(r:A ring) t ef eg eh ed er.
        field r /\ t IN ring_carrier r /\ ef IN ring_carrier r /\
        eg IN ring_carrier r /\ eh IN ring_carrier r /\
        ed IN ring_carrier r /\ er IN ring_carrier r /\
        ~(eh = ring_0 r) /\ ~(ed = ring_0 r) /\
        ring_mul r t ed = er /\
        ring_mul r (ring_mul r ef eh) ed = ring_mul r eg er
        ==> ring_mul r (ring_div r eg eh) t = ef`,
  REPEAT STRIP_TAC THEN FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The diamond correspondence of X_1(M) on q-expansions of differentials.    *)
(* ------------------------------------------------------------------------- *)

let COEFFMAP_DIFF_QEXP_CORRESPONDENCE_DIAMOND_AUT_BAR = prove
 (`!(k:B ring) (h:real->B) M d (io:B->complex) om (f:complex->complex).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     (?s. s IN group_carrier
                (galois_group (rational_field,x1_function_field M)
                              (laurent_const rational_field)) /\
          is_diamond_aut M d s) /\
     (?s'. s' IN group_carrier
                  (galois_group (k,x1_function_field_bar k h M)
                                (laurent_const k)) /\
           is_base_change_aut_of k h (x1_function_field M)
             (diamond_aut M d) s') /\
     ring_homomorphism (k,complex_ring) io /\
     om IN group_carrier
            (FST(kahler_module (k,x1_function_field_bar k h M)
                               (laurent_const k))) /\
     cusp_form 2 (congruence_subgroup_1 M) f /\
     laurent_coeffmap (k,complex_ring) io
       (modular_diff_qexp k (x1_function_field_bar k h M) om) =
     laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one))
     ==> laurent_coeffmap (k,complex_ring) io
           (modular_diff_qexp k (x1_function_field_bar k h M)
              (curve_differential_correspondence
                 (k,x1_function_field_bar k h M,x1_function_field_bar k h M)
                 (laurent_const k) (laurent_const k)
                 (diamond_aut_bar k h M d) I om)) =
         laurent_embed complex_ring
           (\m:1->num. qcoefficient (&1) (diamond M 2 (&d) f) (m one))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `is_diamond_aut M d (diamond_aut M d)` ASSUME_TAC THENL
   [REWRITE_TAC[diamond_aut] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `s:mgd_lq->mgd_lq` o
        GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [is_diamond_aut]) THEN
  ABBREV_TAC `g' = gamma0d M (&d)` THEN
  SUBGOAL_THEN `(g':mat2) IN congruence_subgroup_0 M /\
      (g'$2$2 == &d) (mod &M)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN MATCH_MP_TAC GAMMA0D THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mat2_adj g' IN congruence_subgroup_0 M /\
       ((mat2_adj g')$1$1 == &d) (mod &M) /\
    mat2_adj g' IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GAMMA0_ADJ];
      UNDISCH_TAC `((g':mat2)$2$2 == &d) (mod &M)` THEN
      SPEC_TAC(`g':mat2`,`A:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; mat2_adj; RING_MAT2_COMPONENT];
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] GAMMA0_SUBSET_SL2Z) THEN
      EXISTS_TAC `M:num` THEN ASM_SIMP_TAC[GAMMA0_ADJ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`congruence_subgroup_1 M`; `mat2_adj g'`]
         FORM_RATIO_SLASH_PULL_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULAR_FORM_SLASH_GAMMA0 THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `p:mgd_lc->mgd_lc` (LABEL_TAC "pp"))] THEN
  ABBREV_TAC
   `rs = {x | ?w f g. modular_form w (congruence_subgroup_1 M) f /\
                      modular_form w (congruence_subgroup_1 M) g /\
                      ~(!n. qcoefficient (&1) g n = Cx(&0)) /\
                      x = ring_div (laurent_field complex_ring)
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) f (m one)))
                           (laurent_embed complex_ring
                             (\m:1->num. qcoefficient (&1) g (m one)))}` THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `d:num`; `io:B->complex`;
    `mat2_adj g'`; `p:mgd_lc->mgd_lc`; `rs:mgd_lc->bool`]
   DIAMOND_AUT_BAR_COEFFMAP_SLASH_PULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dict")] THEN
  X_CHOOSE_THEN `wd:num` (X_CHOOSE_THEN `D:complex->complex`
    (X_CHOOSE_THEN `R:complex->complex` STRIP_ASSUME_TAC))
    LAURENT_THETA_JQ_LEVEL_ONE THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_IN_GALOIS_GROUP) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `sg = diamond_aut_bar (k:B ring) h M d` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    X1_FUNCTION_FIELD_BAR_DIFF_QEXP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    SUBST_ALL_TAC(CONJUNCT1 th) THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:B ring`; `congruence_subgroup_1 M`]
         QEXP_FIELD_LAURENT_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1;
               SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[modular_diff_qexp]) THEN
  ABBREV_TAC `l0 =
      qexp_function_field_c (k:B ring) (congruence_subgroup_1 M)` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (l0:mgd_lb ring)
        ==> x IN ring_carrier(laurent_field (k:B ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "l0" THEN REWRITE_TAC[QEXP_FIELD_CARRIER_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `l0:mgd_lb ring`; `laurent_const (k:B ring)`;
    `modular_jq (k:B ring)`] CURVE_KAHLER_COEFF_SEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `om:(mgd_lb->mgd_lb)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w0 = curve_kahler_coeff (k:B ring,l0) (laurent_const k)
           (modular_jq k) om` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `inverse (sg:mgd_lb->mgd_lb) w0 IN ring_carrier (l0:mgd_lb ring) /\
    sg (inverse sg w0) = w0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:mgd_lb->mgd_lb) IN
      group_carrier(galois_group (k:B ring,l0) (laurent_const k))` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `(w0:mgd_lb) IN ring_carrier (l0:mgd_lb ring)` THEN
    MESON_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE; PERMUTES_INVERSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_diff_qexp (k:B ring) l0
      (curve_differential_correspondence (k,l0,l0)
         (laurent_const k) (laurent_const k) (sg:mgd_lb->mgd_lb) I om) =
    ring_mul (laurent_field k) (inverse sg w0)
      (laurent_theta k (modular_jq k))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `l0:mgd_lb ring`; `laurent_const (k:B ring)`;
      `modular_jq (k:B ring)`; `sg:mgd_lb->mgd_lb`;
      `om:(mgd_lb->mgd_lb)->bool`]
     CURVE_DIFFERENTIAL_CORRESPONDENCE_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULAR_DIFF_QEXP_SMUL_D THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (l0:mgd_lb ring)
        ==> laurent_coeffmap (k,complex_ring) io
              (ring_mul (laurent_field k) a
                 (laurent_theta k (modular_jq k))) =
            ring_mul (laurent_field complex_ring)
              (laurent_coeffmap (k,complex_ring) io a)
              (laurent_theta complex_ring (modular_jq complex_ring))`
  (LABEL_TAC "cmul") THENL
   [X_GEN_TAC `a:mgd_lb` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `complex_ring`; `io:B->complex`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`a:mgd_lb`; `laurent_theta (k:B ring) (modular_jq k)`] o
     MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[LAURENT_THETA; MODULAR_JQ; LAURENT_COEFFMAP_LAURENT_THETA;
                 MODULAR_JQ_COEFFMAP; FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  REMOVE_THEN "dict" (MP_TAC o SPEC `inverse (sg:mgd_lb->mgd_lb) w0`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  EXPAND_TAC "rs" THEN REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`kk:num`; `G:complex->complex`; `H:complex->complex`] THEN
  STRIP_TAC THEN
  USE_THEN "pp" (MP_TAC o SPECL
   [`kk:num`; `G:complex->complex`; `H:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
         [`congruence_subgroup_1 M`; `kk:num`; `mat2_adj g'`;
          `H:complex->complex`]
    FORM_SLASH_QCOEFF_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION] THEN
    MATCH_MP_TAC MODULAR_FORM_SLASH_GAMMA0 THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && free_in `f:complex->complex` (concl th))) THEN
  USE_THEN "cmul" (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[diamond] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC FIELD_RATIO_CANCEL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (D:complex->complex) (m one))`;
    `laurent_embed complex_ring
       (\m:1->num. qcoefficient (&1) (R:complex->complex) (m one))`] THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; LAURENT_EMBED_QCOEFF_IN;
               LAURENT_EMBED_QCOEFF_EQ_0; LAURENT_THETA; MODULAR_JQ] THEN
  MATCH_MP_TAC FORM_QEXP_IDENTITY_SLASH_ADJ THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `kk:num`; `wd:num`] THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
  MATCH_MP_TAC FIELD_RATIO_TRANSFER_LEMMA THEN
  EXISTS_TAC `laurent_theta complex_ring (modular_jq complex_ring)` THEN
  ASM_SIMP_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; LAURENT_EMBED_QCOEFF_IN;
               LAURENT_EMBED_QCOEFF_EQ_0; LAURENT_THETA; MODULAR_JQ]);;

remove_type_abbrev "mgd_la";;
remove_type_abbrev "mgd_lb";;
remove_type_abbrev "mgd_lq";;
remove_type_abbrev "mgd_lc";;
the_interface := mg_diff_diamond_saved_interface;;
type_invention_error := mg_diff_diamond_saved_tie;;
