(* ========================================================================= *)
(* The first q-coefficient is cyclic for the Hecke operators on the regular  *)
(* differentials of X_1(M) over the complex numbers.                         *)
(*                                                                           *)
(* Let b_0, .., b_(n-1) be a basis of the regular differentials and let the  *)
(* matrices Sm t, t in hecke_alg_one, represent the algebra on them:         *)
(* integers go to multiples of the identity, sums and products to sums and   *)
(* products of matrices, column j of the matrix of the generator at a prime  *)
(* l holds the coordinates of the Hecke correspondence at l applied to b_j,  *)
(* and the same for the diamond generators and the diamond correspondences.  *)
(* If a column c satisfies  a_1(b) (Sm t) c = 0  for every t, with a_1(b)    *)
(* the row of the first q-coefficients of the basis, then c = 0              *)
(* (REGULAR_DIFFERENTIALS_X1_FIRST_COEFFICIENT_CYCLIC).                      *)
(*                                                                           *)
(* Proof. Put cf m t = a_m(b) (Sm t) c. The formulas for the q-coefficients  *)
(* of a Hecke correspondence (COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_  *)
(* OF_DVD_ALGCLOSED, _OF_NOT_DVD_ALGCLOSED) give, with X_l and Y_l the       *)
(* generators at a prime l,                                                  *)
(*   cf m (X_l t) = cf (m l) t                                   (l | M),    *)
(*   cf m (X_l t) = cf (m l) t + l cf (m/l) (Y_l t)              (l not | M) *)
(* (the last term only for l | m), so cf m t = 0 for all m >= 1 by induction *)
(* on m (HECKE_COEFFICIENT_INDUCTION). At t = 1: the differential            *)
(* sum_j c_j b_j has a_m = 0 for m >= 1; it is regular, so a_m = 0 for       *)
(* m <= 0 (REGULAR_DIFFERENTIALS_X1_QEXP_COEFF_NONPOS); the q-expansion is   *)
(* injective, so the differential is 0, and c = 0 since b is independent.    *)
(*                                                                           *)
(*   VSUM_WEIGHTED_SWAP                             sums                     *)
(*   MODULE_INDEPENDENT_INDEXED                     indexed families         *)
(*   LAURENT_COEFF_MODULAR_DIFF_QEXP_GROUP_SUM_SMUL coefficients of a        *)
(*                                                  combination              *)
(*   MODULAR_DIFF_QEXP_COEFF_OPERATOR_MATRIX        an operator in a basis   *)
(*   HECKE_COEFFICIENT_INDUCTION                    the induction            *)
(*   REGULAR_DIFFERENTIALS_X1_FIRST_COEFFICIENT_CYCLIC                       *)
(* ========================================================================= *)

let mg_lat_diff_cyclic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_diff_coeff.ml";;
type_invention_error := true;;

let mg_lat_diff_cyclic_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgld_la",`:((1->num)->A)#((1->num)->A)->bool`);;
new_type_abbrev("mgld_lc",
 `:((1->num)->complex)#((1->num)->complex)->bool`);;
new_type_abbrev("mgld_dc",`:(mgld_lc->mgld_lc)->bool`);;
new_type_abbrev("mgld_km",
 `:(mgld_dc group)#(mgld_lc->mgld_dc->mgld_dc)`);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of complex numbers: a row u times a matrix w times a column   *)
(* x, bracketed in the two ways.                                             *)
(* ------------------------------------------------------------------------- *)

let VSUM_WEIGHTED_SWAP = prove
 (`!(s:A->bool) (t:B->bool) (u:A->complex) (w:A->B->complex) x.
        FINITE s /\ FINITE t
        ==> vsum s (\a. u a * vsum t (\j. w a j * x j)) =
            vsum t (\j. vsum s (\a. u a * w a j) * x j)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Modules: an independent family indexed without repetition by the          *)
(* numbers below n has only the trivial relation.                            *)
(* ------------------------------------------------------------------------- *)

let MODULE_INDEPENDENT_INDEXED = prove
 (`!r (G:B group) (e:A->B->B) n (b:num->B).
        abelian_group G /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_independent r (G,e) (IMAGE b {i | i < n})
        ==> !c. (!i. i < n ==> c i IN ring_carrier r) /\
                group_sum G {i | i < n} (\i. e (c i) (b i)) = group_id G
                ==> !i. i < n ==> c i = ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[module_independent] THEN STRIP_TAC THEN
  X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k < n ==> (@k'. k' < n /\ (b:num->B) k' = b k) = k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `k':num` THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`IMAGE (b:num->B) {i | i < n}`;
    `\x:B. (c:num->A) (@k. k < n /\ b k = x)`]) THEN
  REWRITE_TAC[SUBSET_REFL; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum G {i | i < n} (\i. (e:A->B->B) (c i) ((b:num->B) i))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The q-coefficients of a combination of differentials with                 *)
(* constant coefficients.                                                    *)
(* ------------------------------------------------------------------------- *)

let LAURENT_COEFF_MODULAR_DIFF_QEXP_GROUP_SUM_SMUL = prove
 (`!(k:A ring) l n a om m.
        field_extension (k,l) (laurent_const k) /\
        ring_homomorphism (l,laurent_field k) I /\
        transcendental_over (k,l) (laurent_const k) (modular_jq k) /\
        separable_extension
         (subfield_generated l
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
          l) I /\
        (!i. i < n
             ==> a i IN ring_carrier k /\
                 om i IN
                 group_carrier(FST(kahler_module (k,l) (laurent_const k))))
        ==> laurent_coeff k m
             (modular_diff_qexp k l
               (group_sum (FST(kahler_module (k,l) (laurent_const k)))
                  {i | i < n}
                  (\i. SND(kahler_module (k,l) (laurent_const k))
                         (laurent_const k (a i)) (om i)))) =
            ring_sum k {i | i < n}
              (\i. ring_mul k (a i)
                     (laurent_coeff k m (modular_diff_qexp k l (om i))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:mgld_la ring`; `n:num`; `a:num->A`;
    `om:num->(mgld_la->mgld_la)->bool`]
   MODULAR_DIFF_QEXP_GROUP_SUM_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> laurent_const k ((a:num->A) i) IN
            ring_carrier(laurent_field k) /\
            modular_diff_qexp k (l:mgld_la ring) (om i) IN
            ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[LAURENT_CONST];
      MATCH_MP_TAC MODULAR_DIFF_QEXP_IN_CARRIER THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:int`;
    `\i:num. ring_mul (laurent_field k) (laurent_const k ((a:num->A) i))
               (modular_diff_qexp k (l:mgld_la ring) (om i))`;
    `{i:num | i < n}`] LAURENT_COEFF_SUM_FINITE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LAURENT_COEFF_CONST_MUL_FIELD THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An operator in a family of differentials, on q-coefficients. Let l be a   *)
(* subfield of the complex Laurent series in which j is separating, b a      *)
(* family of n differentials and dg a map with                               *)
(*   dg (b_j) = sum_k s k j . b_k   for j < n                                *)
(* (column j of the matrix s holds coordinates of dg (b_j)). Then the row of *)
(* the m-th q-coefficients of b times the matrix s is the row of the m-th    *)
(* q-coefficients of dg (b): for every column x                              *)
(*   sum_a a_m(b_a) (s x)_a = sum_j a_m(dg (b_j)) x_j.                       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DIFF_QEXP_COEFF_OPERATOR_MATRIX = prove
 (`!(l:mgld_lc ring) n (b:num->mgld_dc) (s:num->num->complex)
    (dg:mgld_dc->mgld_dc) x m.
        field_extension (complex_ring,l) (laurent_const complex_ring) /\
        ring_homomorphism (l,laurent_field complex_ring) I /\
        transcendental_over (complex_ring,l) (laurent_const complex_ring)
          (modular_jq complex_ring) /\
        separable_extension
         (subfield_generated l
            (modular_jq complex_ring INSERT
             IMAGE (laurent_const complex_ring) (ring_carrier complex_ring)),
          l) I /\
        (!k. k < n
             ==> b k IN group_carrier
                         (FST(kahler_module (complex_ring,l)
                                            (laurent_const complex_ring)))) /\
        (!j. j < n
             ==> dg (b j) =
                 group_sum
                  (FST(kahler_module (complex_ring,l)
                                     (laurent_const complex_ring)))
                  {k | k < n}
                  (\k. SND(kahler_module (complex_ring,l)
                                         (laurent_const complex_ring))
                         (laurent_const complex_ring (s k j)) (b k)))
        ==> vsum {a | a < n}
             (\a. laurent_coeff complex_ring m
                   (modular_diff_qexp complex_ring l (b a)) *
                  vsum {j | j < n} (\j. s a j * x j)) =
            vsum {j | j < n}
             (\j. laurent_coeff complex_ring m
                   (modular_diff_qexp complex_ring l (dg (b j))) * x j)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[VSUM_WEIGHTED_SWAP; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `l:mgld_lc ring`; `n:num`;
    `\k:num. (s:num->num->complex) k j`; `b:num->mgld_dc`; `m:int`]
   LAURENT_COEFF_MODULAR_DIFF_QEXP_GROUP_SUM_SMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The induction behind "the first coefficient of T_m is the m-th            *)
(* coefficient". Let hs be a set with an operation mm, with elements xg l    *)
(* and yg l for the primes l, and let cf m t be complex numbers (m an        *)
(* integer, t in hs) with cf 1 t = 0 and                                     *)
(*   cf m (xg l t) = cf (m l) t                                 (l | M),     *)
(*   cf m (xg l t) = cf (m l) t + l cf (m/l) (yg l t)           (l not | M)  *)
(* (the last term only for l | m). Then cf m t = 0 for all m >= 1: for       *)
(* m > 1 write m = l d with l prime and use the relation at d.               *)
(* ------------------------------------------------------------------------- *)

let HECKE_COEFFICIENT_INDUCTION = prove
 (`!(hs:A->bool) (mm:A->A->A) (xg:num->A) (yg:num->A)
    (cf:int->A->complex) M.
        (!l t. prime l /\ t IN hs
               ==> mm (xg l) t IN hs /\ mm (yg l) t IN hs) /\
        (!t. t IN hs ==> cf (&1) t = Cx(&0)) /\
        (!l m t. prime l /\ l divides M /\ t IN hs
                 ==> cf m (mm (xg l) t) = cf (m * &l) t) /\
        (!l m t. prime l /\ ~(l divides M) /\ t IN hs
                 ==> cf m (mm (xg l) t) =
                     cf (m * &l) t +
                     Cx(&l) * (if &l divides m
                               then cf (m div &l) (mm (yg l) t)
                               else Cx(&0)))
        ==> !m t. 1 <= m /\ t IN hs ==> cf (&m) t = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    let hcl = el 0 cl and h1 = el 1 cl and hdv = el 2 cl
    and hnd = el 3 cl in
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `m:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN X_GEN_TAC `t:A` THEN STRIP_TAC THEN
    ASM_CASES_TAC `m = 1` THENL [ASM_SIMP_TAC[h1]; ALL_TAC] THEN
    MP_TAC(SPEC `m:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `1 <= l * 0` THEN REWRITE_TAC[MULT_CLAUSES; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `!e. ~(e = 0) ==> e < l * e` (LABEL_TAC "lt") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN
      EXISTS_TAC `2 * e` THEN ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&(l * d):int = &d * &l` SUBST1_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ; MULT_SYM]; ALL_TAC] THEN
    MP_TAC(SPECL [`l:num`; `t:A`] hcl) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(cf:int->A->complex) (&d) ((mm:A->A->A) (xg (l:num)) t) = Cx(&0)`
    ASSUME_TAC THENL
     [USE_THEN "ih" (MP_TAC o SPEC `d:num`) THEN
      ANTS_TAC THENL
       [USE_THEN "lt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[LE_1];
      ALL_TAC] THEN
    ASM_CASES_TAC `(l:num) divides M` THENL
     [MP_TAC(SPECL [`l:num`; `&d:int`; `t:A`] hdv) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`l:num`; `&d:int`; `t:A`] hnd) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(if (&l:int) divides &d
       then (cf:int->A->complex) (&d div &l)
                                 ((mm:A->A->A) (yg (l:num)) t)
       else Cx(&0)) = Cx(&0)`
    SUBST1_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM num_divides]) THEN
      REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `d':num` SUBST_ALL_TAC) THEN
      SUBGOAL_THEN `&(l * d'):int div &l = &d'` SUBST1_TAC THENL
       [REWRITE_TAC[INT_OF_NUM_DIV; INT_OF_NUM_EQ] THEN
        MATCH_MP_TAC DIV_MULT THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `~(d' = 0)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(l * 0 = 0)` THEN REWRITE_TAC[MULT_CLAUSES];
        ALL_TAC] THEN
      USE_THEN "ih" (MP_TAC o SPEC `d':num`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `l * d'` THEN
        USE_THEN "lt" (fun th -> ASM_SIMP_TAC[th]);
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[LE_1];
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN MESON_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The Hecke correspondence of X_1(M) at a prime l in coordinates. Let b be  *)
(* a family of n differentials over the complex numbers, sx a matrix whose   *)
(* column j holds coordinates of the Hecke correspondence at l applied to    *)
(* b_j, and sy the same for the diamond correspondence at l. Then for every  *)
(* column y, with a_m(b) the row of the m-th q-coefficients,                 *)
(*   a_m(b) sx y = a_(m l)(b) y                                (l | M),      *)
(*   a_m(b) sx y = a_(m l)(b) y + l a_(m/l)(b) sy y            (l not | M),  *)
(* the last term only for l | m.                                             *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_HECKE_COEFF_COORDINATES = prove
 (`!M n (b:num->mgld_dc) (sx:num->num->complex) (sy:num->num->complex) l.
        ~(M = 0) /\ prime l /\
        (!k. k < n
             ==> b k IN group_carrier
                  (FST(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)))) /\
        (!j. j < n
             ==> curve_differential_correspondence
                  (complex_ring,x1_function_field_bar complex_ring Cx M,
                   laurent_base_change (rational_field,complex_ring) Cx
                    (x1x0_function_field_c rational_field M (M * l)))
                  (laurent_const complex_ring) (laurent_const complex_ring)
                  (hecke_beta_one_bar complex_ring M l)
                  (hecke_alpha_one_bar complex_ring M l) (b j) =
                 group_sum
                  (FST(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)))
                  {k | k < n}
                  (\k. SND(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring))
                          (laurent_const complex_ring (sx k j)) (b k))) /\
        (!j. j < n
             ==> curve_differential_correspondence
                  (complex_ring,x1_function_field_bar complex_ring Cx M,
                   x1_function_field_bar complex_ring Cx M)
                  (laurent_const complex_ring) (laurent_const complex_ring)
                  (diamond_aut_bar complex_ring Cx M l) I (b j) =
                 group_sum
                  (FST(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)))
                  {k | k < n}
                  (\k. SND(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring))
                          (laurent_const complex_ring (sy k j)) (b k)))
        ==> !m y.
              vsum {a | a < n}
               (\a. laurent_coeff complex_ring m
                     (modular_diff_qexp complex_ring
                       (x1_function_field_bar complex_ring Cx M) (b a)) *
                    vsum {k | k < n} (\k. sx a k * y k)) =
              vsum {a | a < n}
               (\a. laurent_coeff complex_ring (m * &l)
                     (modular_diff_qexp complex_ring
                       (x1_function_field_bar complex_ring Cx M) (b a)) *
                    y a) +
              (if l divides M then Cx(&0)
               else Cx(&l) *
                    (if &l divides m
                     then vsum {a | a < n}
                           (\a. laurent_coeff complex_ring (m div &l)
                                 (modular_diff_qexp complex_ring
                                   (x1_function_field_bar complex_ring Cx M)
                                   (b a)) *
                                vsum {k | k < n} (\k. sy a k * y k))
                     else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  MP_TAC(SPEC `M:num` X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`x1_function_field_bar complex_ring Cx M`; `n:num`; `b:num->mgld_dc`;
    `sx:num->num->complex`;
    `curve_differential_correspondence
      (complex_ring,x1_function_field_bar complex_ring Cx M,
       laurent_base_change (rational_field,complex_ring) Cx
        (x1x0_function_field_c rational_field M (M * l)))
      (laurent_const complex_ring) (laurent_const complex_ring)
      (hecke_beta_one_bar complex_ring M l)
      (hecke_alpha_one_bar complex_ring M l)`;
    `y:num->complex`; `m:int`] MODULAR_DIFF_QEXP_COEFF_OPERATOR_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `(l:num) divides M` THEN
  ASM_REWRITE_TAC[COMPLEX_ADD_RID] THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC
      COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_DVD_ALGCLOSED THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                 RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`x1_function_field_bar complex_ring Cx M`; `n:num`; `b:num->mgld_dc`;
    `sy:num->num->complex`;
    `curve_differential_correspondence
      (complex_ring,x1_function_field_bar complex_ring Cx M,
       x1_function_field_bar complex_ring Cx M)
      (laurent_const complex_ring) (laurent_const complex_ring)
      (diamond_aut_bar complex_ring Cx M l) (I:mgld_lc->mgld_lc)`;
    `y:num->complex`; `m div &l`] MODULAR_DIFF_QEXP_COEFF_OPERATOR_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `(&l:int) divides m` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `Cx`; `M:num`; `l:num`; `(b:num->mgld_dc) j`; `m:int`]
   COEFF_DIFF_QEXP_CORRESPONDENCE_HECKE_ONE_BAR_OF_NOT_DVD_ALGCLOSED) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
               RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX; COMPLEX_RING_CLAUSES;
               COMPLEX_RING_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A basis of the regular differentials of X_1(M) over the complex numbers,  *)
(* indexed without repetition by the numbers below n (the form of the        *)
(* period theorems of FLT/curveperiods.ml): its members are regular          *)
(* differentials and it has only the trivial relation.                       *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COMPLEX_BASIS_INDEPENDENT = prove
 (`!M n (b:num->mgld_dc).
        ~(M = 0) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                 (complex_ring,x1_function_field_bar complex_ring Cx M)
                 (laurent_const complex_ring)),
            \c y. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                     (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n})
        ==> (!i. i < n
                 ==> b i IN curve_regular_differentials
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) /\
                     b i IN group_carrier
                      (FST(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring)))) /\
            (!c. group_sum
                  (FST(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)))
                  {i | i < n}
                  (\i. SND(kahler_module
                            (complex_ring,
                             x1_function_field_bar complex_ring Cx M)
                            (laurent_const complex_ring))
                          (laurent_const complex_ring (c i)) (b i)) =
                 group_id
                  (FST(kahler_module
                        (complex_ring,x1_function_field_bar complex_ring Cx M)
                        (laurent_const complex_ring)))
                 ==> !i. i < n ==> c i = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPEC `M:num` REGULAR_DIFFERENTIALS_X1_COMPLEX_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `FC = x1_function_field_bar complex_ring Cx M` THEN
  ABBREV_TAC
   `KM = kahler_module (complex_ring,FC:mgld_lc ring)
                       (laurent_const complex_ring)` THEN
  ABBREV_TAC
   `Om = curve_regular_differentials (complex_ring,FC:mgld_lc ring)
                                     (laurent_const complex_ring)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MODULE_BASIS_SUBMODULE] THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`complex_ring`; `FST(KM:mgld_km)`;
        `\c y. SND(KM:mgld_km) (laurent_const complex_ring c) y`;
        `Om:mgld_dc->bool`] SUBMODULE_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`complex_ring`; `FST(KM:mgld_km)`;
      `\c y. SND(KM:mgld_km) (laurent_const complex_ring c) y`;
      `n:num`; `b:num->mgld_dc`] MODULE_INDEPENDENT_INDEXED) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion principle for a basis b of the regular differentials of   *)
(* X_1(M) over the complex numbers: if the differential sum_j c_j b_j has    *)
(* a_m = 0 for all m >= 1 then c = 0. (It is regular, so a_m = 0 for         *)
(* m <= 0; its q-expansion is 0; the q-expansion is injective; b is          *)
(* independent.)                                                             *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_COMPLEX_COEFF_ZERO = prove
 (`!M n (b:num->mgld_dc) c.
        ~(M = 0) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                 (complex_ring,x1_function_field_bar complex_ring Cx M)
                 (laurent_const complex_ring)),
            \c y. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                     (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n}) /\
        (!m. 1 <= m
             ==> vsum {a | a < n}
                  (\a. laurent_coeff complex_ring (&m)
                        (modular_diff_qexp complex_ring
                          (x1_function_field_bar complex_ring Cx M) (b a)) *
                       c a) = Cx(&0))
        ==> !j. j < n ==> c j = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pos")))) THEN
  MP_TAC(SPECL [`M:num`; `n:num`; `b:num->mgld_dc`]
    REGULAR_DIFFERENTIALS_X1_COMPLEX_BASIS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "reg") MATCH_MP_TAC) THEN
  MP_TAC(SPEC `M:num` X1_FUNCTION_FIELD_BAR_COMPLEX_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_DIFF_QEXP_RULES) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING;
                  RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MATCH_MP_TAC(el 4 cl) THEN
    REWRITE_TAC[GROUP_SUM; GROUP_ID; el 3 cl] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
    REWRITE_TAC[FIELD_COMPLEX_RING; RING_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(el 0 cl) THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC]) THEN
  X_GEN_TAC `m:int` THEN
  SIMP_TAC[LRF_COEFF_0; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `x1_function_field_bar complex_ring Cx M`; `n:num`;
    `c:num->complex`; `b:num->mgld_dc`; `m:int`]
   LAURENT_COEFF_MODULAR_DIFF_QEXP_GROUP_SUM_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    USE_THEN "reg" (fun th -> SIMP_TAC[th]);
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES] THEN
  ASM_CASES_TAC `m <= (&0:int)` THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `Cx`; `M:num`; `(b:num->mgld_dc) k`; `m:int`]
     REGULAR_DIFFERENTIALS_X1_QEXP_COEFF_NONPOS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FIELD_COMPLEX_RING;
                      RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
      USE_THEN "reg" (fun th -> ASM_SIMP_TAC[th]);
      SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?p. (m:int) = &p /\ 1 <= p`
   (X_CHOOSE_THEN `p:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))
  THENL
   [EXISTS_TAC `num_of_int m` THEN
    SUBGOAL_THEN `&(num_of_int m):int = m` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      UNDISCH_TAC `~(m <= (&0:int))` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN FIRST_X_ASSUM SUBST1_TAC THEN
      UNDISCH_TAC `~(m <= (&0:int))` THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "pos" (MP_TAC o SPEC `p:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The generators and the constants of hecke_alg_one lie in its carrier.     *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALG_ONE_GENERATORS = prove
 (`(!l. prime l ==> hecke_gen_one l IN ring_carrier hecke_alg_one) /\
   (!d. diamond_gen d IN ring_carrier hecke_alg_one) /\
   (!a. poly_const integer_ring a IN ring_carrier hecke_alg_one)`,
  REWRITE_TAC[hecke_gen_one; diamond_gen; hecke_alg_one; POLY_VAR;
              IN_UNION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
  REWRITE_TAC[POLY_RING; IN_ELIM_THM; RING_POLYNOMIAL_CONST;
              POLY_VARS_CONST; EMPTY_SUBSET; INTEGER_RING; IN_UNIV] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The first q-coefficient is cyclic: for a basis b of the regular           *)
(* differentials of X_1(M) over the complex numbers and matrices Sm t that   *)
(* represent hecke_alg_one on them, a column c with a_1(b) (Sm t) c = 0 for  *)
(* every t is 0.                                                             *)
(* ------------------------------------------------------------------------- *)

let REGULAR_DIFFERENTIALS_X1_FIRST_COEFFICIENT_CYCLIC = prove
 (`!M n (b:num->((((1->num)->complex)#((1->num)->complex)->bool)->
                 (((1->num)->complex)#((1->num)->complex)->bool))->bool)
     (Sm:(((num+num)->num)->int)->num->num->complex).
        ~(M = 0) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring)),
            \c y. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n}) /\
        (!a i j. i < n /\ j < n
                 ==> Sm (poly_const integer_ring a) i j =
                     if i = j then Cx(real_of_int a) else Cx(&0)) /\
        (!t t' i j.
            t IN ring_carrier hecke_alg_one /\
            t' IN ring_carrier hecke_alg_one /\ i < n /\ j < n
            ==> Sm (ring_add hecke_alg_one t t') i j = Sm t i j + Sm t' i j) /\
        (!t t' i j.
            t IN ring_carrier hecke_alg_one /\
            t' IN ring_carrier hecke_alg_one /\ i < n /\ j < n
            ==> Sm (ring_mul hecke_alg_one t t') i j =
                vsum {k | k < n} (\k. Sm t i k * Sm t' k j)) /\
        (!l j. prime l /\ j < n
               ==> curve_differential_correspondence
                    (complex_ring,x1_function_field_bar complex_ring Cx M,
                     laurent_base_change (rational_field,complex_ring) Cx
                 (x1x0_function_field_c rational_field M (M * l)))
                    (laurent_const complex_ring) (laurent_const complex_ring)
                    (hecke_beta_one_bar complex_ring M l)
                    (hecke_alpha_one_bar complex_ring M l) (b j) =
                   group_sum (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) {k | k < n}
                  (\k. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
                         (laurent_const complex_ring
                           (Sm (hecke_gen_one l) k j))
                         (b k))) /\
        (!d j. j < n
               ==> curve_differential_correspondence
                    (complex_ring,x1_function_field_bar complex_ring Cx M,
                     x1_function_field_bar complex_ring Cx M)
                    (laurent_const complex_ring) (laurent_const complex_ring)
                    (diamond_aut_bar complex_ring Cx M d) I (b j) =
                   group_sum (FST(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))) {k | k < n}
                  (\k. SND(kahler_module
                (complex_ring,x1_function_field_bar complex_ring Cx M)
                (laurent_const complex_ring))
                         (laurent_const complex_ring
                           (Sm (diamond_gen d) k j))
                         (b k)))
        ==> !c:num->complex.
              (!t. t IN ring_carrier hecke_alg_one
                   ==> vsum {j | j < n}
                        (\j. vsum {a | a < n}
                              (\a. laurent_coeff complex_ring (&1)
                                    (modular_diff_qexp complex_ring
                (x1_function_field_bar complex_ring Cx M) (b a)) *
                                   Sm t a j) * c j) = Cx(&0))
              ==> !j. j < n ==> c j = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    let hM = el 0 cl and hinj = el 1 cl and hbas = el 2 cl
    and r0 = el 3 cl and rmul = el 5 cl and r1 = el 6 cl
    and r2 = el 7 cl in
    X_GEN_TAC `c:num->complex` THEN DISCH_THEN(LABEL_TAC "hyp") THEN
    MATCH_MP_TAC REGULAR_DIFFERENTIALS_X1_COMPLEX_COEFF_ZERO THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `b:num->mgld_dc`] THEN
    REWRITE_TAC[hM; hinj; hbas] THEN
    MP_TAC(SPECL [`M:num`; `n:num`; `b:num->mgld_dc`]
      REGULAR_DIFFERENTIALS_X1_COMPLEX_BASIS_INDEPENDENT) THEN
    REWRITE_TAC[hM; hinj; hbas] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `!u t (m:int).
          u IN ring_carrier hecke_alg_one /\ t IN ring_carrier hecke_alg_one
          ==> vsum {a | a < n}
               (\a. laurent_coeff complex_ring m
                     (modular_diff_qexp complex_ring
                       (x1_function_field_bar complex_ring Cx M)
                       ((b:num->mgld_dc) a)) *
                    vsum {j | j < n}
                     (\j. (Sm:(((num+num)->num)->int)->num->num->complex)
                           (ring_mul hecke_alg_one u t) a j * c j)) =
              vsum {a | a < n}
               (\a. laurent_coeff complex_ring m
                     (modular_diff_qexp complex_ring
                       (x1_function_field_bar complex_ring Cx M) (b a)) *
                    vsum {k | k < n}
                     (\k. Sm u a k * vsum {j | j < n} (\j. Sm t k j * c j)))`
    (LABEL_TAC "cfm") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
      AP_TERM_TAC THEN SIMP_TAC[VSUM_WEIGHTED_SWAP; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[rmul];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_carrier hecke_alg_one`; `ring_mul hecke_alg_one`;
      `hecke_gen_one`; `diamond_gen`;
      `\(m:int) (t:((num+num)->num)->int).
          vsum {a | a < n}
           (\a. laurent_coeff complex_ring m
                 (modular_diff_qexp complex_ring
                   (x1_function_field_bar complex_ring Cx M)
                   ((b:num->mgld_dc) a)) *
                vsum {j | j < n}
                 (\j. (Sm:(((num+num)->num)->int)->num->num->complex)
                       t a j * c j))`;
      `M:num`] HECKE_COEFFICIENT_INDUCTION) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[HECKE_ALG_ONE_GENERATORS];
        X_GEN_TAC `t:((num+num)->num)->int` THEN DISCH_TAC THEN
        SIMP_TAC[VSUM_WEIGHTED_SWAP; FINITE_NUMSEG_LT] THEN
        USE_THEN "hyp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC
       [`l:num`; `m:int`; `t:((num+num)->num)->int`] THEN
      STRIP_TAC THEN
      USE_THEN "cfm" (fun th ->
        ASM_SIMP_TAC[th; HECKE_ALG_ONE_GENERATORS]) THEN
      MP_TAC(ISPECL
       [`M:num`; `n:num`; `b:num->mgld_dc`;
        `(Sm:(((num+num)->num)->int)->num->num->complex) (hecke_gen_one l)`;
        `(Sm:(((num+num)->num)->int)->num->num->complex) (diamond_gen l)`;
        `l:num`] X1_COMPLEX_HECKE_COEFF_COORDINATES) THEN
      (ANTS_TAC THENL [ASM_SIMP_TAC[hM; r1; r2]; ALL_TAC]) THEN
      DISCH_THEN(MP_TAC o SPECL
       [`m:int`;
        `\k:num. vsum {j | j < n}
                  (\j. (Sm:(((num+num)->num)->int)->num->num->complex)
                        t k j * (c:num->complex) j)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_ADD_RID];
      DISCH_THEN(LABEL_TAC "van")] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "van" (MP_TAC o SPECL
     [`m:num`; `poly_const integer_ring (&1):((num+num)->num)->int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[HECKE_ALG_ONE_GENERATORS]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {j | j < n} (\j. if j = a then (c:num->complex) a else vec 0)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[r0] THEN
    ASM_CASES_TAC `a:num = j` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LID];
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]]));;

remove_type_abbrev "mgld_la";;
remove_type_abbrev "mgld_lc";;
remove_type_abbrev "mgld_dc";;
remove_type_abbrev "mgld_km";;
the_interface := mg_lat_diff_cyclic_saved_interface;;
type_invention_error := mg_lat_diff_cyclic_saved_tie;;
