(* ========================================================================= *)
(* Regular functions: supports, vanishing of the non-elliptic terms of the   *)
(* kernel, compactness.                                                      *)
(*                                                                           *)
(* The Langlands-Tunnell theorem: cyclic base change for GL2 by a cuspidal   *)
(* simple trace formula.                                                     *)
(*                                                                           *)
(* For a number field k and a nonzero prime u of its integers, the regular   *)
(* Iwahori function cbd_regular_iwahori k u n is the indicator of the double *)
(* coset of diag(p^n,1) for the Iwahori group cbd_iwahori k u of GL2 of the  *)
(* completion at u. The file proves                                          *)
(*                                                                           *)
(*   HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN, HECKE_CONVOLUTION_HAAR_INTEGRAL    *)
(*       for a Haar measure m of a group and a compact open subgroup u, the  *)
(*       integral of f1(y) f2(y^-1 x) is m(u) times the Hecke convolution;   *)
(*   REG_PLACE_IWAHORI    the Iwahori group is a compact open subgroup and   *)
(*       the regular Iwahori functions are Hecke functions for it;           *)
(*   REG_REGULAR_LOCAL    on the support of the regular Iwahori function of  *)
(*       exponent n >= 1 the trace is a unit and the determinant has         *)
(*       valuation n;                                                        *)
(*   REG_IWAHORI_CONV     the convolution of two regular Iwahori functions;  *)
(*   REG_SUPPORT, REG_PRODUCT, REG_SUPPORT_ABOVE, REG_PRODUCT_ABOVE          *)
(*       pure tensors with regular Iwahori components, and their             *)
(*       convolutions, are regular;                                          *)
(*   REG_SUPPORT_OFF, REG_SUPPORT_CONV   the supports away from a set of     *)
(*       primes lie in compact sets that depend on the other components;     *)
(*   REG_TRACE_DET_PROPER, REG_VANISH, REG_VANISH_ABOVE   for a large        *)
(*       exponent the central, unipotent and hyperbolic terms of the kernel  *)
(*       (twisted: the terms whose norm class is not elliptic) vanish;       *)
(*   REG_COMPACT, REG_COMPACT_ABOVE   the elliptic terms vanish high in the  *)
(*       cusp.                                                               *)
(*                                                                           *)
(* Method. Vanishing: for g = x^-1 q (z x) with q in GL2(k) of eigenvalues   *)
(* a, b in k the quotient trace^2 / det of g is the element r + 1/r + 2 of   *)
(* k, r = a / b; where g is regular of exponent n the valuation of r is n    *)
(* or -n, elsewhere r + 1/r is a component of an adele in a compact set, so  *)
(* the valuations of r are bounded there and the product formula bounds n    *)
(* (CBDREG2_RATIO_BOUND). Compactness: the theorem of FLT/siegelsets.ml      *)
(* that high in the cusp only upper triangular rational elements meet a      *)
(* compact set; above, sg keeps the integral elements and the archimedean    *)
(* height, and an upper triangular element of GL2(l) is not in the twisted   *)
(* elliptic set. The twisted statements go through the norm                  *)
(* g sg(g) .. sg^(n-1)(g) and the norm classes of                            *)
(* FLT/cbd_orb_normclass.ml.                                                 *)
(*                                                                           *)
(* The twisted vanishing uses PRIME_FIBRE_GALOIS_CYCLE                       *)
(* (FLT/splitfibre.ml) and LS_TRANSPORT_LOCAL_GROUP,                         *)
(* LS_TRANSPORT_REGULAR_IWAHORI (FLT/cbd_split_transport.ml). Four           *)
(* lemmas on the action of the Galois group on the integral elements         *)
(* (CBDREG2_LEVEL_ZERO_MATRIX_MAP, CBDREG2_SIGMA_GROUP_HOM,                  *)
(* CBDREG2_TRANSPORT_LEVEL_ZERO, CBDREG2_SIGMA_LEVEL_ZERO) have twins in     *)
(* FLT/cbd_descent_levels.ml, which this file does not load.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 105 of 110 theorems of this file are kept.    *)

let cbd_reg_vanish_saved_tie = !type_invention_error;;
(* The definitions of cyclic base change for GL2 (FLT/cbd_defs.ml,           *)
(* through FLT/cbd_ann_defs.ml), the Iwahori Hecke algebra of                *)
(* FLT/localgl2iwahori.ml, the local Haar measure, the norm classes of       *)
(* FLT/cbd_orb_normclass.ml, the model of the vanishing statements.          *)
type_invention_error := false;;
needs "FLT/cbd_ann_defs.ml";;
type_invention_error := false;;
needs "FLT/localgl2iwahori.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_orb_normclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishingnorm.ml";;
(* PRIME_FIBRE_GALOIS_CYCLE (the primes above a prime in cyclic order), then *)
(* LS_TRANSPORT_LOCAL_GROUP and LS_TRANSPORT_REGULAR_IWAHORI (the action of  *)
(* the Galois group on the local groups and on the regular Iwahori           *)
(* functions).                                                               *)
type_invention_error := false;;
needs "FLT/splitfibre.ml";;
type_invention_error := false;;
needs "FLT/cbd_split_transport.ml";;
(* INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER (the integral finite adeles   *)
(* lie in the ball of the unit ideal).                                       *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := true;;

let cbd_reg_vanish_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Expand an abbreviation "t = x" (made by ABBREV_TAC) in the goal and drop  *)
(* it from the assumptions.                                                  *)

let CBDREG2_UNABBREV_TAC (s:string) =
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    fst(dest_var(rand(concl th))) = s));;

(* Types of the adeles of k:A ring and l:B ring, of the finite adeles and of *)
(* the completions at a prime (parsing only; removed at the end of the       *)
(* file).                                                                    *)

new_type_abbrev("reg2_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("reg2_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("reg2_lf",`:(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("reg2_ia",`:(A->complex)->complex`);;
new_type_abbrev("reg2_bd",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;
new_type_abbrev("reg2_bf",
 `:(B->bool)->(num->B->bool)#(num->B->bool)->bool`);;
new_type_abbrev("reg2_bl",`:(num->B->bool)#(num->B->bool)->bool`);;
new_type_abbrev("reg2_ib",`:(B->complex)->complex`);;

(* ========================================================================= *)
(* Convolution for a Haar                                                    *)
(* measure against a function that is left invariant under a compact open   *)
(* subgroup u is the measure of u times the Hecke convolution: the integrand *)
(* y |-> f1 y * f2(y^-1 x) is constant on the left cosets of u and vanishes  *)
(* off the finitely many cosets that meet the support of f1.                 *)
(* ========================================================================= *)

let HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN = prove
 (`!(G:A group) top m u (f1:A->complex) (f2:A->complex) x.
     haar_measure G top m /\ u subgroup_of G /\
     open_in top u /\ compact_in top u /\
     f1 IN hecke_functions G u complex_ring /\
     (!y z. y IN u /\ z IN group_carrier G ==> f2(group_mul G y z) = f2 z) /\
     x IN group_carrier G
     ==> measure_integral m
           (\y. f1 y * f2(group_mul G (group_inv G y) x)) =
         Cx(measure_value m u) * hecke_convolution G u complex_ring f1 f2 x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[hecke_convolution; COMPLEX_RING_CLAUSES] THEN
  ABBREV_TAC
   `fc = \c:A->bool. (f1:A->complex)(@y. y IN c) *
                     f2(group_mul G (group_inv G (@y. y IN c)) x)` THEN
  ABBREV_TAC
   `cs = {left_coset G y u | y |
          y IN group_carrier G /\ ~((f1:A->complex) y = Cx(&0))}` THEN
  (* The value of fc at the coset of y. *)
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> (fc:(A->bool)->complex)(left_coset G y u) =
              f1 y * f2(group_mul G (group_inv G y) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN EXPAND_TAC "fc" THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN left_coset G y u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `y:A` THEN
      MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`@z:A. z IN left_coset G y u`,`z0:A`) THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G (group_mul G y v)) x:A =
      group_mul G (group_inv G v) (group_mul G (group_inv G y) x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
      ALL_TAC] THEN
    BINOP_TAC THENL
     [ASM_SMT_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[IN_SUBGROUP_INV; GROUP_MUL; GROUP_INV]];
    ALL_TAC] THEN
  (* fc vanishes on the cosets outside cs. *)
  SUBGOAL_THEN
   `!c:A->bool. c IN {left_coset G y u | y | y IN group_carrier G} /\
                ~(c IN cs)
                ==> fc c = Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f1:A->complex) y = Cx(&0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cs:(A->bool)->bool) SUBSET
    {left_coset G y u | y | y IN group_carrier G}`
  ASSUME_TAC THENL [EXPAND_TAC "cs" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum complex_ring {left_coset G y u | y | y IN group_carrier G}
      (fc:(A->bool)->complex) = vsum cs fc`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `ring_sum complex_ring cs (fc:(A->bool)->complex)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_SUPERSET THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
      MATCH_MP_TAC COMPLEX_RING_SUM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The cosets of cs have the measure of u. *)
  SUBGOAL_THEN
   `!c:A->bool. c IN cs
                ==> c IN measure_finite m /\
                    measure_value m c = measure_value m u`
  ASSUME_TAC THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `w:A`; `u:A->bool`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[haar_measure; radon_measure];
    ALL_TAC] THEN
  (* The integrand as a finite sum of indicators of cosets. *)
  TRANS_TAC EQ_TRANS
   `measure_integral m
      (\y:A. vsum cs
              (\c. if y IN c then (fc:(A->bool)->complex) c else vec 0))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`m:A measure_space`;
      `\y:A. (f1:A->complex) y * f2(group_mul G (group_inv G y) x)`;
      `\y:A. vsum cs
              (\c. if y IN c then (fc:(A->bool)->complex) c else vec 0)`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!c:A->bool. c IN cs ==> (y IN c <=> c = left_coset G y u)`
    ASSUME_TAC THENL
     [EXPAND_TAC "cs" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `w:A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `w:A`; `y:A`]
        LEFT_COSETS_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y:A`]
        IN_LEFT_COSET_SELF) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum cs (\c:A->bool. if c = left_coset G y u
                           then (fc:(A->bool)->complex)(left_coset G y u)
                           else vec 0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[VSUM_DELTA] THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      SUBGOAL_THEN `(f1:A->complex) y = Cx(&0)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO]) THEN
      UNDISCH_TAC `~(left_coset G (y:A) u IN cs)` THEN
      EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\(c:A->bool) (y:A). if y IN c then (fc:(A->bool)->complex) c else vec 0`;
    `cs:(A->bool)->bool`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`; `c:A->bool`; `(fc:(A->bool)->complex) c`]
     MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  TRANS_TAC EQ_TRANS
   `vsum cs (\c:A->bool. Cx(measure_value m (u:A->bool)) *
                         (fc:(A->bool)->complex) c)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`; `c:A->bool`; `(fc:(A->bool)->complex) c`]
     MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_SIMP_TAC[COMPLEX_CMUL];
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; ETA_AX]]);;

(* ========================================================================= *)
(* In a discrete valuation ring with field of fractions k through h and      *)
(* an irreducible p: the image of a unit has valuation 0, and the image      *)
(* of p^n times a unit has valuation n.                                      *)
(* ========================================================================= *)

let cbdreg2_has (c:string) (t:term) =
  can (find_term (fun s -> is_const s && fst(dest_const s) = c)) t;;

(* Use the first assumption that contains the constant c.                    *)

let CBDREG2_ASM (c:string) (ttac:thm_tactic) : tactic =
  FIRST_ASSUM(ttac o check (fun th -> cbdreg2_has c (concl th)));;

let FIELD_OF_FRACTIONS_IRREDUCIBLE_IMAGE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) p.
        field_of_fractions (r,k) h /\ ring_irreducible r p
        ==> h p IN ring_carrier k /\ ~(h p = ring_0 k)`,
  REWRITE_TAC[field_of_fractions; ring_irreducible] THEN
  MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
            RING_HOMOMORPHISM_IN_CARRIER]);;

let FIELD_OF_FRACTIONS_UNIT_IMAGE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) w.
        field_of_fractions (r,k) h /\ ring_unit r w
        ==> h w IN ring_carrier k /\ ~(h w = ring_0 k)`,
  REWRITE_TAC[field_of_fractions] THEN
  SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
            FIELD_UNIT]);;

let DVR_VALUATION_UNIT_IMAGE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) p w.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        ring_unit r w
        ==> ~(h w = ring_0 k) /\
            dedekind_valuation (r,k) h (ideal_generated r {p}) (h w) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `w:A`]
    FIELD_OF_FRACTIONS_UNIT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(h:A->B) w` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    SIMP_TAC[]]);;

let DVR_VALUATION_POW_MUL_UNIT = prove
 (`!(r:A ring) (k:B ring) (h:A->B) p w n.
        DVR r /\ field_of_fractions (r,k) h /\ ring_irreducible r p /\
        ring_unit r w
        ==> dedekind_valuation (r,k) h (ideal_generated r {p})
              (ring_mul k (ring_pow k (h p) n) (h w)) = &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `w:A`]
    DVR_VALUATION_UNIT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `w:A`]
    FIELD_OF_FRACTIONS_UNIT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    FIELD_OF_FRACTIONS_IRREDUCIBLE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> ASSUME_TAC(el i (CONJUNCTS th))) [0;2;3;4]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_pow k ((h:A->B) p) n IN ring_carrier k /\
    ~(ring_pow k (h p) n = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`; `n:num`] RING_UNIT_POW) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL; DEDEKIND_VALUATION_POW] THEN
  INT_ARITH_TAC);;

(* ========================================================================= *)
(* The completion at a nonzero prime u of the integers of a number field k   *)
(* as a datum of the local theory (after ANN_PLACE_DATUM): a discrete        *)
(* valuation ring with its field of fractions, the chosen irreducible,       *)
(* which generates the maximal ideal (the ideal generated by the image of    *)
(* u), a finite residue field, the local Haar measure.                       *)
(* ========================================================================= *)

let CBDREG2_PLACE = prove
 (`!(k:A ring) (u:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k})
     ==> dedekind_domain(ring_of_integers k) /\
         ~(u = {ring_0(ring_of_integers k)}) /\
         DVR (adic_completion_ring (ring_of_integers k) u) /\
         field_of_fractions ((adic_completion_ring (ring_of_integers k)
           u),(fraction_ring(adic_completion_ring (ring_of_integers k) u)))
           (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a
           | ring_regular (adic_completion_ring (ring_of_integers k) u) a}) /\
         ring_irreducible (adic_completion_ring (ring_of_integers k) u) (@wq.
           ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq)
           /\
         ideal_generated (adic_completion_ring (ring_of_integers k) u) {(@wq.
           ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq)}
           = (ideal_generated (adic_completion_ring (ring_of_integers k) u)
           (IMAGE (adic_completion_ring_map (ring_of_integers k) u) u)) /\
         FINITE(ring_carrier(quotient_ring (adic_completion_ring
           (ring_of_integers k) u)
                  (ideal_generated (adic_completion_ring (ring_of_integers k)
                    u) {(@wq. ring_irreducible (adic_completion_ring
                    (ring_of_integers k) u) wq)}))) /\
         haar_measure (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
           (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers k) u)) (adic_completion_field_topology
           (ring_of_integers k) u)) (local_haar k u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers(k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(u = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `u:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_irreducible (adic_completion_ring (ring_of_integers (k:A
    ring)) u) (@wq. ring_irreducible (adic_completion_ring (ring_of_integers
    k) u) wq)` ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN MATCH_MP_TAC DVR_EXISTS_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ideal_generated (adic_completion_ring (ring_of_integers (k:A
    ring)) u) {(@wq. ring_irreducible (adic_completion_ring (ring_of_integers
    k) u) wq)} = (ideal_generated (adic_completion_ring (ring_of_integers k)
    u) (IMAGE (adic_completion_ring_map (ring_of_integers k) u) u))`
  ASSUME_TAC THENL
   [CBDREG2_ASM "maximal_ideal" MP_TAC THEN
    CBDREG2_ASM "ring_irreducible" MP_TAC THEN
    CBDREG2_ASM "DVR" MP_TAC THEN
    REWRITE_TAC[DVR; local_ring; EXISTS_UNIQUE_THM] THEN
    MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DEDEKIND_ADIC_COMPLETION_RESIDUE_FINITE THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]);;

(* The Iwahori group written out: the integral matrices whose lower left     *)
(* entry lies in the maximal ideal (after D2_IWAHORI_EXPLICIT).              *)

let CBDREG2_IWAHORI_EXPLICIT = prove
 (`!(k:A ring) (u:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k})
     ==> cbd_iwahori k u =
         {m | m IN local_integral_set k u /\
              m$2$1 IN IMAGE (ring_fractionate (adic_completion_ring
                (ring_of_integers k) u) {a | ring_regular
                (adic_completion_ring (ring_of_integers k) u) a})
                (ideal_generated (adic_completion_ring (ring_of_integers k) u)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) u) u))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG2_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  ASM_SIMP_TAC[cbd_iwahori; local_congruence_subgroup_0; RING_POW_1;
               LOCAL_INTEGRAL_SET_EQ_IMAGE] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `m:reg2_lf^2^2` THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:(num->A->bool)^2^2` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `y:(num->A->bool)^2^2` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `(y:(num->A->bool)^2^2)$2$1` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `y:(num->A->bool)^2^2` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `z:num->A->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `y:(num->A->bool)^2^2` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:(num->A->bool)^2^2)$2$1 = z`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPEC `(adic_completion_ring (ring_of_integers (k:A ring)) u)`
    RING_MONOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ARITH_TAC;
    MATCH_MP_TAC(SET_RULE
     `!s t (x:num->A->bool). s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC `(ideal_generated (adic_completion_ring (ring_of_integers (k:A
      ring)) u) (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring))
      u) u))` THEN
    ASM_REWRITE_TAC[IDEAL_GENERATED_SUBSET];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && free_in `z:num->A->bool` (rand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH]]);;

(* ========================================================================= *)
(* The Iwahori group at a place: a compact open subgroup; the regular        *)
(* Iwahori functions are Hecke functions for it; on their supports the trace *)
(* is a unit and the determinant has valuation n; their convolution.         *)
(* (The openness after CBD_IWAHORI_OPEN_SUBGROUP.)                           *)
(* ========================================================================= *)

let REG_PLACE_IWAHORI = prove
 (`!(k:A ring) (u:A->bool) n.
     number_field k /\ prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k})
     ==> cbd_iwahori k u subgroup_of (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) /\
         open_in (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers k) u)) (adic_completion_field_topology
           (ring_of_integers k) u)) (cbd_iwahori k u) /\
         compact_in (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) u))
           (adic_completion_field_topology (ring_of_integers k) u))
           (cbd_iwahori k u) /\
         cbd_regular_iwahori k u n IN
         hecke_functions (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
           (cbd_iwahori k u) complex_ring`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG2_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cbd_iwahori (k:A ring) u subgroup_of (general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers k) u)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[cbd_iwahori] THEN
    MATCH_MP_TAC LOCAL_CONGRUENCE_SUBGROUP_0 THEN
    REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open_in (general_linear_topology
    (fraction_ring(adic_completion_ring (ring_of_integers k) u))
    (adic_completion_field_topology (ring_of_integers k) u)) (cbd_iwahori (k:A
    ring) u)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG2_IWAHORI_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `u:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `topspace (adic_completion_field_topology (ring_of_integers (k:A ring))
       u) = ring_carrier (fraction_ring(adic_completion_ring (ring_of_integers
       k) u))`
    ASSUME_TAC THENL [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{m:reg2_lf^2^2 | m IN local_integral_set (k:A ring) u /\
                       m$2$1 IN IMAGE (ring_fractionate (adic_completion_ring
                         (ring_of_integers k) u) {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) u) a})
                         (ideal_generated (adic_completion_ring
                         (ring_of_integers k) u) (IMAGE
                         (adic_completion_ring_map (ring_of_integers k) u)
                         u))} =
      local_integral_set k u INTER
      {m | m IN topspace (general_linear_topology
        (fraction_ring(adic_completion_ring (ring_of_integers k) u))
        (adic_completion_field_topology (ring_of_integers k) u)) /\
           (\y:reg2_lf^2^2. y$2$1) m IN IMAGE (ring_fractionate
             (adic_completion_ring (ring_of_integers k) u) {a | ring_regular
             (adic_completion_ring (ring_of_integers k) u) a})
             (ideal_generated (adic_completion_ring (ring_of_integers k) u)
             (IMAGE (adic_completion_ring_map (ring_of_integers k) u) u))}`
    SUBST1_TAC THENL
     [CBDREG2_ASM "compact_in"
        (MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; SUBSET] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_INTER THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `(adic_completion_field_topology (ring_of_integers (k:A ring))
      u)` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         u))`; `(adic_completion_field_topology (ring_of_integers (k:A ring))
         u)`; `2`; `1`]
       (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
      ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN SIMP_TAC[];
      MATCH_MP_TAC OPEN_IN_ADIC_COMPLETION_FIELD_IDEAL THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `local_integral_set (k:A ring) u` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[cbd_iwahori; LOCAL_INTEGRAL_SET_EQ_IMAGE;
                  LOCAL_CONGRUENCE_SUBGROUPS_SUBSET];
      MATCH_MP_TAC CLOSED_IN_OPEN_SUBGROUP THEN
      EXISTS_TAC `(general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) u))):(reg2_lf^2^2)group` THEN
        ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[haar_measure]];
    REWRITE_TAC[cbd_regular_iwahori; cbd_iwahori] THEN
    MATCH_MP_TAC GL2_IWAHORI_HECKE_INDICATOR_DIAG THEN ASM_REWRITE_TAC[]]);;

let REG_REGULAR_LOCAL = prove
 (`!(k:A ring) (u:A->bool) n gx.
     number_field k /\ (prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0
       k})) /\ 1 <= n /\
     ~(cbd_regular_iwahori k u n gx = Cx(&0))
     ==> gx IN group_carrier(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) /\
         ~(ring_matrix_trace (fraction_ring(adic_completion_ring
           (ring_of_integers k) u)) gx = ring_0
           (fraction_ring(adic_completion_ring (ring_of_integers k) u))) /\
         dedekind_valuation ((adic_completion_ring (ring_of_integers k)
           u),(fraction_ring(adic_completion_ring (ring_of_integers k) u)))
           (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a
           | ring_regular (adic_completion_ring (ring_of_integers k) u) a})
           (ideal_generated (adic_completion_ring (ring_of_integers k) u)
           (IMAGE (adic_completion_ring_map (ring_of_integers k) u) u))
           (ring_matrix_trace (fraction_ring(adic_completion_ring
           (ring_of_integers k) u)) gx) = &0 /\
         dedekind_valuation ((adic_completion_ring (ring_of_integers k)
           u),(fraction_ring(adic_completion_ring (ring_of_integers k) u)))
           (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a
           | ring_regular (adic_completion_ring (ring_of_integers k) u) a})
           (ideal_generated (adic_completion_ring (ring_of_integers k) u)
           (IMAGE (adic_completion_ring_map (ring_of_integers k) u) u))
           (ring_matrix_det (fraction_ring(adic_completion_ring
           (ring_of_integers k) u)) gx) = &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG2_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && cbdreg2_has "ideal_generated" (concl th))) THEN
  SUBGOAL_THEN `(gx:reg2_lf^2^2) IN (group_setmul (general_linear_group
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u)))
    (right_coset (general_linear_group (fraction_ring(adic_completion_ring
    (ring_of_integers (k:A ring)) u))) (local_congruence_subgroup_0
    (adic_completion_ring (ring_of_integers (k:A ring)) u) (ring_fractionate
    (adic_completion_ring (ring_of_integers (k:A ring)) u) {a | ring_regular
    (adic_completion_ring (ring_of_integers (k:A ring)) u) a}) (@wq.
    ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring)) u)
    wq) 1) (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
    (ring_of_integers (k:A ring)) u)) ((ring_fractionate (adic_completion_ring
    (ring_of_integers (k:A ring)) u) {a | ring_regular (adic_completion_ring
    (ring_of_integers (k:A ring)) u) a}) (@wq. ring_irreducible
    (adic_completion_ring (ring_of_integers (k:A ring)) u) wq)) n) (ring_0
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u)))
    (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
    u))) (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) u))))) (local_congruence_subgroup_0 (adic_completion_ring
    (ring_of_integers (k:A ring)) u) (ring_fractionate (adic_completion_ring
    (ring_of_integers (k:A ring)) u) {a | ring_regular (adic_completion_ring
    (ring_of_integers (k:A ring)) u) a}) (@wq. ring_irreducible
    (adic_completion_ring (ring_of_integers (k:A ring)) u) wq) 1))` ASSUME_TAC
    THENL
   [UNDISCH_TAC `~(cbd_regular_iwahori (k:A ring) u n gx = Cx(&0))` THEN
    REWRITE_TAC[cbd_regular_iwahori; cbd_iwahori; hecke_indicator;
                COMPLEX_RING_CLAUSES] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) u)`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))`;
     `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) u)
     {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) u)
     a})`;
    `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
      ring)) u) wq)`; `n:num`; `gx:reg2_lf^2^2`]
   GL2_IWAHORI_DOUBLE_COSET_DIAG_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `v:num->A->bool` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `w:num->A->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) u)`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))`;
     `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) u)
     {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) u)
     a})`;
    `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
      ring)) u) wq)`; `v:num->A->bool`] DVR_VALUATION_UNIT_IMAGE) THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) u)`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))`;
     `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) u)
     {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) u)
     a})`;
    `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
      ring)) u) wq)`; `w:num->A->bool`; `n:num`]
   DVR_VALUATION_POW_MUL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) u)`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))`;
     `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) u)
     {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) u)
     a})`;
    `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
      ring)) u) wq)`] GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o SPEC `n:num` o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) u))):(reg2_lf^2^2)group`;
     `(local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers
     (k:A ring)) u) (ring_fractionate (adic_completion_ring (ring_of_integers
     (k:A ring)) u) {a | ring_regular (adic_completion_ring (ring_of_integers
     (k:A ring)) u) a}) (@wq. ring_irreducible (adic_completion_ring
     (ring_of_integers (k:A ring)) u) wq) 1)`;
    `(ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) u)) ((ring_fractionate
      (adic_completion_ring (ring_of_integers (k:A ring)) u) {a | ring_regular
      (adic_completion_ring (ring_of_integers (k:A ring)) u) a}) (@wq.
      ring_irreducible (adic_completion_ring (ring_of_integers (k:A ring)) u)
      wq)) n) (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) u))) (ring_0 (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) u))) (ring_1
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))))`]
   DOUBLE_COSET_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `gx:reg2_lf^2^2`) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Components of adelic matrices. The component at a nonzero prime p,        *)
(* x |-> SND x p, is a ring homomorphism from the adeles to the completion   *)
(* at p, and local_at k p is the map of matrices that it induces: it keeps   *)
(* GL2, products, inverses, traces and determinants. At an index that is not *)
(* a nonzero prime every component is ARB.                                   *)
(* ========================================================================= *)

let CBDREG2_EVAL_HOM = prove
 (`!(k:A ring) p.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> ring_homomorphism (adele_ring k,(fraction_ring(adic_completion_ring
       (ring_of_integers k) p))) (\x. SND x p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[adele_ring] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`]
   RING_HOMOMORPHISM_SND) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF]);;

let CBDREG2_LOCAL_AT_MAP = prove
 (`!(k:A ring) p (x:reg2_ad^2^2).
     local_at k p x = ring_matrix_map (\y. SND y p) x`,
  REWRITE_TAC[local_at; ring_matrix_map]);;

let CBDREG2_LOCAL_AT_GL = prove
 (`!(k:A ring) p x.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ x IN
       group_carrier(general_linear_group(adele_ring k))
     ==> local_at k p x IN group_carrier(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
         ring_matrix_trace (fraction_ring(adic_completion_ring
           (ring_of_integers k) p)) (local_at k p x) =
         SND(ring_matrix_trace (adele_ring k) x) p /\
         ring_matrix_det (fraction_ring(adic_completion_ring (ring_of_integers
           k) p)) (local_at k p x) =
         SND(ring_matrix_det (adele_ring k) x) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDREG2_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[CBDREG2_LOCAL_AT_MAP] THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k) (x:reg2_ad^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:reg2_ad^2^2) IN
     group_carrier(general_linear_group(adele_ring k))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) p))`;
      `\y:reg2_ad. SND y (p:A->bool)`; `x:reg2_ad^2^2`]
     RING_MATRIX_TRACE_MAP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) p))`;
      `\y:reg2_ad. SND y (p:A->bool)`; `x:reg2_ad^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[]]);;

let CBDREG2_LOCAL_AT_MUL = prove
 (`!(k:A ring) p x y.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ x IN
       group_carrier(general_linear_group(adele_ring k)) /\ y IN
       group_carrier(general_linear_group(adele_ring k))
     ==> local_at k p (ring_matrix_mul (adele_ring k) x y) =
         ring_matrix_mul (fraction_ring(adic_completion_ring (ring_of_integers
           k) p)) (local_at k p x) (local_at k p y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[CBDREG2_LOCAL_AT_MAP] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDREG2_EVAL_HOM THEN ASM_REWRITE_TAC[]);;

let CBDREG2_LOCAL_AT_INV = prove
 (`!(k:A ring) p x.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ x IN
       group_carrier(general_linear_group(adele_ring k))
     ==> local_at k p (group_inv (general_linear_group(adele_ring k)) x) =
       group_inv (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) p))) (local_at k p x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CBDREG2_LOCAL_AT_MAP; GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_INV THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDREG2_EVAL_HOM THEN ASM_REWRITE_TAC[]);;

let CBDREG2_ADELE_SND_NONPRIME = prove
 (`!(k:A ring) (a:reg2_ad) p.
     a IN ring_carrier(adele_ring k) /\ ~(prime_ideal (ring_of_integers k) p
       /\ ~(p = {ring_0 k}))
     ==> SND a p = ARB`,
  REWRITE_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let CBDREG2_LOCAL_AT_NONPRIME = prove
 (`!(k:A ring) p (x:reg2_ad^2^2) x'.
     ~(prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\ x IN
       group_carrier(general_linear_group(adele_ring k)) /\ x' IN
       group_carrier(general_linear_group(adele_ring k))
     ==> local_at k p x = local_at k p x'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix; DIMINDEX_2] THEN
  STRIP_TAC THEN REWRITE_TAC[local_at] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(x:reg2_ad^2^2)$i$j`; `p:A->bool`]
    CBDREG2_ADELE_SND_NONPRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `(x':reg2_ad^2^2)$i$j`; `p:A->bool`]
    CBDREG2_ADELE_SND_NONPRIME) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Pure tensors. A nonzero value of a function with a unit factorization     *)
(* over a finite set s of primes forces a nonzero value of the archimedean   *)
(* factor, integral components at the primes outside s and nonzero values of *)
(* the components at the primes of s.                                        *)
(* ========================================================================= *)

let CBDREG2_UNIT_FACT_NONZERO = prove
 (`!(k:A ring) s f fa fb fs x.
     FINITE s /\ is_unit_factorization k s f fa fb fs /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ ~(f x = Cx(&0))
     ==> ~(fa(lambda i j. FST(x$i$j)) = Cx(&0)) /\
         (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
           IN s)
              ==> local_at k p x IN local_integral_set k p) /\
         (!p. p IN s ==> ~(fs p (local_at k p x) = Cx(&0)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN STRIP_TAC THEN
  ABBREV_TAC `y:reg2_fa^2^2 = lambda i j. SND((x:reg2_ad^2^2)$i$j)` THEN
  SUBGOAL_THEN `(y:reg2_fa^2^2) IN
    group_carrier(general_linear_group(finite_adele_ring(ring_of_integers (k:A
    ring))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`] ADELICGL2_SND_GL) THEN
    ASM_REWRITE_TAC[ring_matrix_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:A->bool. (lambda i j. ((y:reg2_fa^2^2)$i$j) p) =
                local_at (k:A ring) p x`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "y" THEN REWRITE_TAC[local_at] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((fa:reg2_ia^2^2->complex)
        (lambda i j. FST((x:reg2_ad^2^2)$i$j)) = Cx(&0)) /\
    ~((fb:reg2_fa^2^2->complex) y = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:reg2_ad^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `~((f:reg2_ad^2^2->complex) x = Cx(&0))` THEN
      REWRITE_TAC[th; COMPLEX_ENTIRE; DE_MORGAN_THM]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p:A->bool. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
     IN s)
                ==> local_at k p (x:reg2_ad^2^2) IN local_integral_set k p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:reg2_fa^2^2` o check (fun th ->
      is_forall(concl th) &&
      cbdreg2_has "local_integral_set" (concl th) &&
      not(cbdreg2_has "cproduct" (concl th)))) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:reg2_fa^2^2` o check (fun th ->
    cbdreg2_has "cproduct" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    UNDISCH_TAC `~((fb:reg2_fa^2^2->complex) y = Cx(&0))` THEN
    REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN ASM_SMT_TAC[]);;

(* Where the regular Iwahori function of exponent n >= 1 does not vanish at  *)
(* the component at u of an adelic matrix, the matrix satisfies the three    *)
(* clauses of cbd_regular_at.                                                *)

let CBDREG2_REGULAR_AT_LOCAL = prove
 (`!(k:A ring) u n gx.
     number_field k /\ prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k})
       /\ 1 <= n /\ gx IN group_carrier(general_linear_group(adele_ring k)) /\
     ~(cbd_regular_iwahori k u n (local_at k u gx) = Cx(&0))
     ==> ~(SND(ring_matrix_trace (adele_ring k) gx) u = ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) /\
         finite_adele_valuation (ring_of_integers k) u
           (SND(ring_matrix_trace (adele_ring k) gx)) = &0 /\
         finite_adele_valuation (ring_of_integers k) u
           (SND(ring_matrix_det (adele_ring k) gx)) = &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `n:num`; `local_at (k:A ring) u gx`]
   REG_REGULAR_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `gx:reg2_ad^2^2`]
    CBDREG2_LOCAL_AT_GL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[finite_adele_valuation] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Convolutions. The chosen Haar measure of GL2 of the adeles; a nonzero     *)
(* value of a convolution at x comes from a point y with f1 y and            *)
(* f2(y^-1 x) not zero; the support of the regular Iwahori function is its   *)
(* double coset; the product of two pure tensors with regular components.    *)
(* ========================================================================= *)

let CBDREG2_GA_GROUP = prove
 (`!(k:A ring) (x:reg2_ad^2^2) y.
     x IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
       group_carrier(general_linear_group(adele_ring k))
     ==> (ring_matrix_mul (adele_ring k) x y) IN
       group_carrier(general_linear_group(adele_ring k)) /\ (group_inv
       (general_linear_group(adele_ring k)) x) IN
       group_carrier(general_linear_group(adele_ring k)) /\
         (ring_matrix_mul (adele_ring k) (group_inv
           (general_linear_group(adele_ring k)) y) x) IN
           group_carrier(general_linear_group(adele_ring k)) /\
         (ring_matrix_mul (adele_ring k) y (ring_matrix_mul (adele_ring k)
           (group_inv (general_linear_group(adele_ring k)) y) x)) = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_RINV;
           GROUP_MUL_LID]);;

let CBDREG2_CONVOLUTION_NONZERO = prove
 (`!(k:A ring) f1 f2 (x:reg2_ad^2^2).
     number_field k /\ ~(cbd_convolution k f1 f2 x = Cx(&0))
     ==> x IN group_carrier(general_linear_group(adele_ring k)) /\
         ?y. y IN group_carrier(general_linear_group(adele_ring k)) /\ ~(f1 y
           = Cx(&0)) /\
             ~(f2 (ring_matrix_mul (adele_ring k) (group_inv
               (general_linear_group(adele_ring k)) y) x) = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_convolution] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b /\ ~c) <=> a ==> b \/ c`]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` STF_HAAR_ADELE_GL2) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `measure_integral ((@m. haar_measure (general_linear_group(adele_ring k))
     (general_linear_topology (adele_ring k) (adele_topology k))
     m):(reg2_ad^2^2)measure_space) (\y:reg2_ad^2^2. (vec 0:complex))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`((@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k))
       m):(reg2_ad^2^2)measure_space)`;
      `\y:reg2_ad^2^2. (f1:reg2_ad^2^2->complex) y *
                       f2 (ring_matrix_mul (adele_ring (k:A ring)) (group_inv
                         (general_linear_group(adele_ring k)) y)
                         (x:reg2_ad^2^2))`;
      `\y:reg2_ad^2^2. (vec 0:complex)`] MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:reg2_ad^2^2` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_ENTIRE] THEN ASM_MESON_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    REWRITE_TAC[MEASURE_INTEGRAL_0] THEN REWRITE_TAC[COMPLEX_VEC_0]]);;

let CBDREG2_REGULAR_IWAHORI_NONZERO = prove
 (`!(k:A ring) u n x.
     ~(cbd_regular_iwahori k u n x = Cx(&0)) <=> x IN (group_setmul
       (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) u))) (right_coset (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers k)
       u) (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers k) u)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers k) u) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) u) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers k) u) wq)) n) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers k)
       u) (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_regular_iwahori; cbd_iwahori; hecke_indicator;
              COMPLEX_RING_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH]);;

let CBDREG2_UNIT_FACT_REGULAR = prove
 (`!(k:A ring) u n s f fa fb fs x.
     FINITE s /\ u IN s /\ is_unit_factorization k s f fa fb fs /\
     (?c. ~(c = Cx(&0)) /\ fs u = (\x. c * cbd_regular_iwahori k u n x)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\ ~(f x = Cx(&0))
     ==> local_at k u x IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
       (right_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) u))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers k) u) (ring_fractionate
       (adic_completion_ring (ring_of_integers k) u) {a | ring_regular
       (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers k) u)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers k) u) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) u) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers k) u) wq)) n) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers k)
       u) (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `f:reg2_ad^2^2->complex`;
    `fa:reg2_ia^2^2->complex`; `fb:reg2_fa^2^2->complex`;
    `fs:(A->bool)->reg2_lf^2^2->complex`; `x:reg2_ad^2^2`]
   CBDREG2_UNIT_FACT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:A->bool` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM;
                  CBDREG2_REGULAR_IWAHORI_NONZERO]);;

let REG_PRODUCT = prove
 (`!(k:A ring) u n1 n2 s f1 fa1 fb1 fs1 f2 fa2 fb2 fs2.
       number_field k /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\ FINITE s /\ u IN s /\ 1 <= n1 + n2 /\
       is_unit_factorization k s f1 fa1 fb1 fs1 /\
       (?c. ~(c = Cx(&0)) /\
            fs1 u = (\x. c * cbd_regular_iwahori k u n1 x)) /\
       is_unit_factorization k s f2 fa2 fb2 fs2 /\
       (?c. ~(c = Cx(&0)) /\
            fs2 u = (\x. c * cbd_regular_iwahori k u n2 x))
       ==> cbd_regular_at k u (n1 + n2) (cbd_convolution k f1 f2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[cbd_regular_at] THEN
  X_GEN_TAC `gx:reg2_ad^2^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f1:reg2_ad^2^2->complex`; `f2:reg2_ad^2^2->complex`;
    `gx:reg2_ad^2^2`] CBDREG2_CONVOLUTION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:reg2_ad^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:reg2_ad^2^2`; `y:reg2_ad^2^2`]
    CBDREG2_GA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `n1:num`; `s:(A->bool)->bool`;
    `f1:reg2_ad^2^2->complex`; `fa1:reg2_ia^2^2->complex`;
    `fb1:reg2_fa^2^2->complex`; `fs1:(A->bool)->reg2_lf^2^2->complex`;
    `y:reg2_ad^2^2`] CBDREG2_UNIT_FACT_REGULAR) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `u:A->bool`; `n2:num`; `s:(A->bool)->bool`;
    `f2:reg2_ad^2^2->complex`; `fa2:reg2_ia^2^2->complex`;
    `fb2:reg2_fa^2^2->complex`; `fs2:(A->bool)->reg2_lf^2^2->complex`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (group_inv
      (general_linear_group(adele_ring k)) y) (gx:reg2_ad^2^2))`]
   CBDREG2_UNIT_FACT_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC CBDREG2_REGULAR_AT_LOCAL THEN
  ASM_REWRITE_TAC[CBDREG2_REGULAR_IWAHORI_NONZERO] THEN
  SUBGOAL_THEN
   `local_at (k:A ring) u (gx:reg2_ad^2^2) =
    ring_matrix_mul (fraction_ring(adic_completion_ring (ring_of_integers k)
      u)) (local_at k u y)
      (local_at k u (ring_matrix_mul (adele_ring k) (group_inv
        (general_linear_group(adele_ring k)) y) gx))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `u:A->bool`; `y:reg2_ad^2^2`;
      `(ring_matrix_mul (adele_ring (k:A ring)) (group_inv
        (general_linear_group(adele_ring k)) y) (gx:reg2_ad^2^2))`]
     CBDREG2_LOCAL_AT_MUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG2_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) u)`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))`;
     `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) u)
     {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) u)
     a})`;
    `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
      ring)) u) wq)`; `n1:num`; `n2:num`]
   GL2_IWAHORI_DOUBLE_COSET_DIAG_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [IN_GROUP_SETMUL] THEN
  MAP_EVERY EXISTS_TAC
   [`local_at (k:A ring) u (y:reg2_ad^2^2)`;
    `local_at (k:A ring) u (ring_matrix_mul (adele_ring k) (group_inv
      (general_linear_group(adele_ring k)) y) (gx:reg2_ad^2^2))`] THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

(* ========================================================================= *)
(* Pure tensors over the extension. The primes above a finite set of nonzero *)
(* primes; the regular Iwahori function of exponent 0 is the indicator of    *)
(* the Iwahori group; the components at the primes above u of a point where  *)
(* a pure tensor with regular components does not vanish.                    *)
(* (REG_SUPPORT_ABOVE and REG_PRODUCT_ABOVE have the hypothesis that the     *)
(* members of s are nonzero primes; without it the set of the primes above s *)
(* need not be finite.)                                                      *)
(* ========================================================================= *)

let CBDREG2_PRIMES_ABOVE = prove
 (`!(k:A ring) (l:B ring) h s.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s /\
     (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
     ==> FINITE(cbd_primes_above (k,l) h s) /\
         (!p w. p IN s /\ w IN prime_fibre (k,l) h p
                ==> w IN cbd_primes_above (k,l) h s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_primes_above; SIMPLE_IMAGE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN MESON_TAC[]]);;

let CBDREG2_REGULAR_IWAHORI_ZERO = prove
 (`!(k:A ring) u x.
     number_field k /\ prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k})
     ==> (~(cbd_regular_iwahori k u 0 x = Cx(&0)) <=> x IN cbd_iwahori k u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CBDREG2_REGULAR_IWAHORI_NONZERO] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG2_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) u))`; `(ring_fractionate (adic_completion_ring (ring_of_integers
    (k:A ring)) u) {a | ring_regular (adic_completion_ring (ring_of_integers
    (k:A ring)) u) a}) (@wq. ring_irreducible (adic_completion_ring
    (ring_of_integers k) u) wq)`]
    GL2_IWAHORI_DIAG_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IRREDUCIBLE_IMAGE];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`(general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) u))):(reg2_lf^2^2)group`;
     `(local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers
     (k:A ring)) u) (ring_fractionate (adic_completion_ring (ring_of_integers
     (k:A ring)) u) {a | ring_regular (adic_completion_ring (ring_of_integers
     (k:A ring)) u) a}) (@wq. ring_irreducible (adic_completion_ring
     (ring_of_integers (k:A ring)) u) wq) 1)`]
    DOUBLE_COSET_ID) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LOCAL_CONGRUENCE_SUBGROUP_0 THEN
    REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cbd_iwahori]);;

let CBDREG2_ABOVE_COMPONENTS = prove
 (`!(k:A ring) (l:B ring) h u w0 n s ph pa pf ps gx.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
     FINITE s /\
     (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
       /\
     u IN s /\ w0 IN prime_fibre (k,l) h u /\
     is_unit_factorization l (cbd_primes_above (k,l) h s) ph pa pf ps /\
     (?c. ~(c = Cx(&0)) /\
          ps w0 = (\x. c * cbd_regular_iwahori l w0 n x)) /\
     (!Q. Q IN prime_fibre (k,l) h u /\ ~(Q = w0)
          ==> ?c. ~(c = Cx(&0)) /\
                  ps Q = (\x. c * cbd_regular_iwahori l Q 0 x)) /\
     gx IN group_carrier(general_linear_group(adele_ring l)) /\ ~(ph gx =
       Cx(&0))
     ==> local_at l w0 gx IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers l) w0)))
       (right_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers l) w0))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers l) w0) (ring_fractionate
       (adic_completion_ring (ring_of_integers l) w0) {a | ring_regular
       (adic_completion_ring (ring_of_integers l) w0) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers l) w0) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers l) w0)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers l) w0) {a | ring_regular (adic_completion_ring
       (ring_of_integers l) w0) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers l) w0) wq)) n) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers l) w0))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers l) w0))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers l) w0)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers l)
       w0) (ring_fractionate (adic_completion_ring (ring_of_integers l) w0) {a
       | ring_regular (adic_completion_ring (ring_of_integers l) w0) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers l) w0) wq) 1))
       /\
         (!w. w IN prime_fibre (k,l) h u /\ ~(w = w0)
              ==> local_at l w gx IN cbd_iwahori l w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:(A->bool)->bool`]
    CBDREG2_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_primes_above (k:A ring,l:B ring) h s`;
    `ph:reg2_bd^2^2->complex`; `pa:reg2_ib^2^2->complex`;
    `pf:reg2_bf^2^2->complex`; `ps:(B->bool)->reg2_bl^2^2->complex`;
    `gx:reg2_bd^2^2`] CBDREG2_UNIT_FACT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!w:B->bool.
      w IN prime_fibre (k:A ring,l:B ring) h u
      ==> ~(ps w (local_at l w (gx:reg2_bd^2^2)) = Cx(&0)) /\
          prime_ideal (ring_of_integers l) w /\ ~(w = {ring_0 l})`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`; `w:B->bool`]
       PRIME_FIBRE_NONZERO) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w0:B->bool`) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM;
                    CBDREG2_REGULAR_IWAHORI_NONZERO] THEN
    SIMP_TAC[];
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) &&
      cbdreg2_has "cbd_regular_iwahori" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && cbdreg2_has "local_at" (concl th))) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `w:B->bool`; `local_at (l:B ring) w (gx:reg2_bd^2^2)`]
     CBDREG2_REGULAR_IWAHORI_ZERO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let REG_PRODUCT_ABOVE = prove
 (`!(k:A ring) (l:B ring) h sg u w0 n1 n2 s
     ph1 pa1 pf1 ps1 ph2 pa2 pf2 ps2.
       cbd_cyclic_extension (k,l) h sg /\
       prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
       prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
       FINITE s /\ u IN s /\
       (!p. p IN s
            ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
       w0 IN prime_fibre (k,l) h u /\
       is_unit_factorization l (cbd_primes_above (k,l) h s) ph1 pa1 pf1 ps1 /\
       (?c. ~(c = Cx(&0)) /\
            ps1 w0 = (\x. c * cbd_regular_iwahori l w0 n1 x)) /\
       (!Q. Q IN prime_fibre (k,l) h u /\ ~(Q = w0)
            ==> ?c. ~(c = Cx(&0)) /\
                    ps1 Q = (\x. c * cbd_regular_iwahori l Q 0 x)) /\
       is_unit_factorization l (cbd_primes_above (k,l) h s) ph2 pa2 pf2 ps2 /\
       (?c. ~(c = Cx(&0)) /\
            ps2 w0 = (\x. c * cbd_regular_iwahori l w0 n2 x)) /\
       (!Q. Q IN prime_fibre (k,l) h u /\ ~(Q = w0)
            ==> ?c. ~(c = Cx(&0)) /\
                    ps2 Q = (\x. c * cbd_regular_iwahori l Q 0 x))
       ==> cbd_regular_above (k,l) h u w0 (n1 + n2)
             (cbd_convolution l ph1 ph2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  ASM_REWRITE_TAC[cbd_regular_above; CBDREG2_REGULAR_IWAHORI_NONZERO] THEN
  X_GEN_TAC `gx:reg2_bd^2^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ph1:reg2_bd^2^2->complex`; `ph2:reg2_bd^2^2->complex`;
    `gx:reg2_bd^2^2`] CBDREG2_CONVOLUTION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:reg2_bd^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `gx:reg2_bd^2^2`; `y:reg2_bd^2^2`]
    CBDREG2_GA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`; `w0:B->bool`; `n1:num`;
    `s:(A->bool)->bool`; `ph1:reg2_bd^2^2->complex`;
    `pa1:reg2_ib^2^2->complex`; `pf1:reg2_bf^2^2->complex`;
    `ps1:(B->bool)->reg2_bl^2^2->complex`; `y:reg2_bd^2^2`]
   CBDREG2_ABOVE_COMPONENTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`; `w0:B->bool`; `n2:num`;
    `s:(A->bool)->bool`; `ph2:reg2_bd^2^2->complex`;
    `pa2:reg2_ib^2^2->complex`; `pf2:reg2_bf^2^2->complex`;
    `ps2:(B->bool)->reg2_bl^2^2->complex`;
    `(ring_matrix_mul (adele_ring (l:B ring)) (group_inv
      (general_linear_group(adele_ring l)) y) (gx:reg2_bd^2^2))`]
   CBDREG2_ABOVE_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w:B->bool.
      w IN prime_fibre (k:A ring,l:B ring) h u
      ==> prime_ideal (ring_of_integers l) w /\ ~(w = {ring_0 l})`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`; `w:B->bool`]
     PRIME_FIBRE_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B->bool.
      w IN prime_fibre (k:A ring,l:B ring) h u
      ==> local_at l w (gx:reg2_bd^2^2) =
          ring_matrix_mul (fraction_ring(adic_completion_ring
            (ring_of_integers l) w)) (local_at l w y)
            (local_at l w (ring_matrix_mul (adele_ring l) (group_inv
              (general_linear_group(adele_ring l)) y) gx))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `w:B->bool`; `y:reg2_bd^2^2`;
      `(ring_matrix_mul (adele_ring (l:B ring)) (group_inv
        (general_linear_group(adele_ring l)) y) (gx:reg2_bd^2^2))`]
     CBDREG2_LOCAL_AT_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `w0:B->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `w0:B->bool`] CBDREG2_PLACE) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(adic_completion_ring (ring_of_integers (l:B ring)) w0)`;
       `(fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
       w0))`; `(ring_fractionate (adic_completion_ring (ring_of_integers (l:B
       ring)) w0) {a | ring_regular (adic_completion_ring (ring_of_integers
       (l:B ring)) w0) a})`;
      `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (l:B
        ring)) w0) wq)`; `n1:num`; `n2:num`]
     GL2_IWAHORI_DOUBLE_COSET_DIAG_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC I [IN_GROUP_SETMUL] THEN
    MAP_EVERY EXISTS_TAC
     [`local_at (l:B ring) w0 (y:reg2_bd^2^2)`;
      `local_at (l:B ring) w0 (ring_matrix_mul (adele_ring l) (group_inv
        (general_linear_group(adele_ring l)) y) (gx:reg2_bd^2^2))`] THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `w:B->bool` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `cbd_iwahori (l:B ring) w subgroup_of (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers l) w)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[cbd_iwahori] THEN
      MATCH_MP_TAC LOCAL_CONGRUENCE_SUBGROUP_0 THEN
      REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers (l:B ring)) w))):(reg2_bl^2^2)group`; `cbd_iwahori
       (l:B ring) w`;
      `local_at (l:B ring) w (y:reg2_bd^2^2)`;
      `local_at (l:B ring) w (ring_matrix_mul (adele_ring l) (group_inv
        (general_linear_group(adele_ring l)) y) (gx:reg2_bd^2^2))`]
     IN_SUBGROUP_MUL) THEN
    ASM_SIMP_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)]]);;

(* ========================================================================= *)
(* If x + 1/x is zero or has valuation at least -e at a prime, then the      *)
(* valuation of x has absolute value at most e.                              *)
(* ========================================================================= *)

let DEDEKIND_VALUATION_ADD_INV_BOUND = prove
 (`!(r:A ring) (k:B ring) (h:A->B) P x e.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ &0 <= e /\
        (ring_add k x (ring_inv k x) = ring_0 k \/
         --e <= dedekind_valuation (r,k) h P (ring_add k x (ring_inv k x)))
        ==> abs(dedekind_valuation (r,k) h P x) <= e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_inv k (x:B) IN ring_carrier k /\ ~(ring_inv k x = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `x:B`] RING_UNIT_INV) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`; `x:B`]
    DEDEKIND_VALUATION_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `a = dedekind_valuation (r,k) (h:A->B) P x` THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MP_TAC(ISPECL [`k:B ring`; `x:B`; `ring_inv k (x:B)`] RING_ADD_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`; `x:B`]
      DEDEKIND_VALUATION_NEG) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `(a:int) < --a` THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`; `x:B`;
      `ring_inv k (x:B)`] DEDEKIND_VALUATION_ADD_STRICT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `--(a:int) < a` THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`; `ring_inv k (x:B)`;
      `x:B`] DEDEKIND_VALUATION_ADD_STRICT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_add k (ring_inv k x) x:B = ring_add k x (ring_inv k x)`
    SUBST1_TAC THENL [ASM_MESON_TAC[RING_ADD_SYM]; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

(* ========================================================================= *)
(* A compact set of adeles: the archimedean components are bounded, and one  *)
(* nonzero integer d of k bounds the valuations from below: if the component *)
(* at a nonzero prime p of a member is the component of a nonzero element x  *)
(* of k, then the valuation of x at p is at least minus that of d.           *)
(* ========================================================================= *)

let CBDREG2_NORM_ADD_INV = prove
 (`!z:complex. norm z <= norm(z + inv z) + &1`,
  GEN_TAC THEN ASM_CASES_TAC `norm(z:complex) <= &1` THENL
   [MP_TAC(ISPEC `z + inv z:complex` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`z + inv z:complex`; `--(inv z):complex`] NORM_TRIANGLE) THEN
  REWRITE_TAC[VECTOR_ARITH `((z:real^N) + w) + --w = z`; NORM_NEG;
              COMPLEX_NORM_INV] THEN
  SUBGOAL_THEN `inv(norm(z:complex)) <= &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let CBDREG2_ARCH_BOUND = prove
 (`!(k:A ring) (c1:reg2_ad->bool).
     number_field k /\ compact_in (adele_topology k) c1
     ==> ?bd. !e. e IN complex_embeddings k
                  ==> !y. y IN c1 ==> norm(FST y e) <= bd e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adele_topology (k:A ring)`; `euclidean:complex topology`;
    `\y:reg2_ad. FST y (e:A->complex)`; `c1:reg2_ad->bool`]
   IMAGE_COMPACT_IN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_topology] THEN
    MP_TAC(ISPECL
     [`prod_topology (infinite_adele_topology (k:A ring))
                     (finite_adele_topology (ring_of_integers k))`;
      `k:A ring`; `FST:reg2_ad->reg2_ia`; `e:A->complex`]
     CONTINUOUS_MAP_INFINITE_ADELE_COMPONENT) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FST];
    ALL_TAC] THEN
  REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[bounded; FORALL_IN_IMAGE] THEN MESON_TAC[]);;

let CBDREG2_FIN_BOUND = prove
 (`!(k:A ring) (c1:reg2_ad->bool).
     number_field k /\ compact_in (adele_topology k) c1
     ==> ?d. d IN ring_carrier(ring_of_integers k) /\ d IN ring_carrier k /\
             ~(d = ring_0 k) /\
             !y x p. y IN c1 /\ x IN ring_carrier k /\ ~(x = ring_0 k) /\
                     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                     SND y p = finite_adele_map (ring_of_integers k,k) I x p
                     ==> --(dedekind_valuation (ring_of_integers k,k) I p d)
                         <= dedekind_valuation (ring_of_integers k,k) I p x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
    `IMAGE SND (c1:reg2_ad->bool)`] FINITE_ADELE_COMPACT_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; I_THM; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER; I_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`y:reg2_ad`; `x:A`; `p:A->bool`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
   RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul k (d:A) x IN ring_carrier k /\ ~(ring_mul k d x = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `d:A`; `x:A`] RING_UNIT_MUL) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC
   `z:reg2_fa =
    ring_mul (finite_adele_ring(ring_of_integers k))
      (finite_adele_map (ring_of_integers k,k) I (d:A)) (SND(y:reg2_ad))` THEN
  SUBGOAL_THEN
   `(z:reg2_fa) IN integral_finite_adeles (ring_of_integers (k:A ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:reg2_fa) p =
    finite_adele_map (ring_of_integers k,k) I (ring_mul k (d:A) x) p`
  ASSUME_TAC THENL
   [CBDREG2_UNABBREV_TAC "z" THEN
    FIRST_ASSUM(MP_TAC o SPECL [`d:A`; `x:A`] o
      MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= dedekind_valuation (ring_of_integers k,k) I p (ring_mul k (d:A) x)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
      `ring_mul k (d:A) x`] FINITE_ADELE_VALUATION_MAP) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `p:A->bool`;
      `finite_adele_map (ring_of_integers k,k) I (ring_mul k (d:A) x)`]
     FINITE_ADELE_VALUATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `p:A->bool`;
      `finite_adele_map (ring_of_integers k,k) I (ring_mul k (d:A) x)`]
     FINITE_ADELE_UNIT_COMPONENT_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `(z:reg2_fa) p =
      finite_adele_map (ring_of_integers k,k) I (ring_mul k (d:A) x) p` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `(z:reg2_fa) IN integral_finite_adeles (ring_of_integers (k:A ring))` THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `p:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `d:A`; `x:A`] DEDEKIND_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  INT_ARITH_TAC);;

(* ========================================================================= *)
(* The product formula as an inequality. Let r be a nonzero element of a     *)
(* number field k with valuation m at every prime of a finite set su, with   *)
(* valuations bounded by e p in absolute value at the other primes p (e      *)
(* vanishing off a finite set sd) and with absolute values bounded by a at   *)
(* the complex embeddings. Then the product over su of N(p)^m is at most the *)
(* product over sd of N(p)^(e p) times the product of the bounds a.          *)
(* ========================================================================= *)

let CBDREG2_PRODUCT_FORMULA_BOUND = prove
 (`!(k:A ring) r su m sd e a.
     number_field k /\ r IN ring_carrier k /\ ~(r = ring_0 k) /\
     FINITE su /\ (!p. p IN su ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0 k})) /\
     (!p. p IN su ==> (dedekind_valuation (ring_of_integers k,k) I p r) = m) /\
     FINITE sd /\ (!p. p IN sd ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0 k})) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) ==> &0 <= e
       p) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN
       su) ==> abs((dedekind_valuation (ring_of_integers k,k) I p r)) <= e p)
       /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN
       su) /\ ~(p IN sd) ==> e p = &0) /\
     (!em. em IN complex_embeddings k ==> norm(em r) <= a em)
     ==> product su (\p. &(ideal_norm (ring_of_integers k) p) zpow m)
         <= product sd (\p. &(ideal_norm (ring_of_integers k) p) zpow (e p)) *
            product (complex_embeddings k) a`,
  let lemma = prove
   (`!x e q d a.
        x * e = &1 /\ x <= inv q * d /\ &0 <= e /\ e <= a /\
        &0 < q /\ &0 <= d
        ==> q <= d * a`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= (inv q * d) * a` MP_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(inv q * d) * e` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`q:real`; `&1`; `(inv q * d) * a`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ;
                 REAL_MUL_LID]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:A`] NUMBER_FIELD_PRODUCT_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `sr = {p | prime_ideal (ring_of_integers (k:A ring)) p /\
              ~(p = {ring_0 k}) /\ ~((dedekind_valuation (ring_of_integers
                k,k) I p r) = &0)}` THEN
  ABBREV_TAC
   `ee = product (complex_embeddings (k:A ring)) (\em. norm(em (r:A)))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
     ring)})
        ==> &1 <= &(ideal_norm (ring_of_integers k) p) /\ &0 < &(ideal_norm
          (ring_of_integers k) p) /\ &0 <= &(ideal_norm (ring_of_integers k)
          p)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE ((su:(A->bool)->bool) UNION sd) /\
    (!p. p IN su UNION sd ==> prime_ideal (ring_of_integers (k:A ring)) p /\
      ~(p = {ring_0 (k:A ring)}))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION; IN_UNION] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* The factors are bounded pointwise on the union of su and sd. *)
  SUBGOAL_THEN
   `product (su UNION sd) (\p. &(ideal_norm (ring_of_integers (k:A ring)) p)
     zpow --((dedekind_valuation (ring_of_integers k,k) I p r))) <=
    product (su UNION sd)
     (\p. (if p IN su then &(ideal_norm (ring_of_integers k) p) zpow --m else
       &1) *
          (if p IN sd then &(ideal_norm (ring_of_integers k) p) zpow (e p)
            else &1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
      (k:A ring)})` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= &(ideal_norm (ring_of_integers (k:A ring)) p) /\ &0 <
      &(ideal_norm (ring_of_integers k) p) /\ &0 <= &(ideal_norm
      (ring_of_integers k) p)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_ZPOW_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(p:A->bool) IN su` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `(dedekind_valuation (ring_of_integers (k:A ring),(k:A
       ring)) I p r) = m` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_ZPOW_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
      MP_TAC(ISPECL
       [`&(ideal_norm (ring_of_integers (k:A ring)) p)`; `&0:int`;
         `(e:(A->bool)->int) p`]
       REAL_ZPOW_MONO) THEN
      ASM_SIMP_TAC[REAL_ZPOW_0];
      SUBGOAL_THEN `(p:A->bool) IN sd` ASSUME_TAC THENL
       [UNDISCH_TAC `(p:A->bool) IN su UNION sd` THEN
        ASM_REWRITE_TAC[IN_UNION];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_ZPOW_MONO THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `abs((dedekind_valuation (ring_of_integers (k:A ring),(k:A
        ring)) I p r)) <= (e:(A->bool)->int) p`
      MP_TAC THENL [ASM_SMT_TAC[]; INT_ARITH_TAC]];
    ALL_TAC] THEN
  (* The bounding product splits. *)
  SUBGOAL_THEN
   `product (su UNION sd)
     (\p. (if p IN su then &(ideal_norm (ring_of_integers (k:A ring)) p) zpow
       --m else &1) *
          (if p IN sd then &(ideal_norm (ring_of_integers k) p) zpow (e p)
            else &1)) =
    inv(product su (\p. &(ideal_norm (ring_of_integers k) p) zpow m)) *
    product sd (\p. &(ideal_norm (ring_of_integers k) p) zpow (e p))`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_MUL] THEN BINOP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `product su
         (\p:A->bool. if p IN su then &(ideal_norm (ring_of_integers (k:A
           ring)) p) zpow --m else &1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_SUPERSET THEN SIMP_TAC[SUBSET_UNION];
        ASM_SIMP_TAC[GSYM PRODUCT_INV] THEN MATCH_MP_TAC PRODUCT_EQ THEN
        SIMP_TAC[REAL_ZPOW_NEG]];
      TRANS_TAC EQ_TRANS
       `product sd
         (\p:A->bool. if p IN sd then &(ideal_norm (ring_of_integers (k:A
           ring)) p) zpow (e p)
                      else &1)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_SUPERSET THEN SIMP_TAC[SUBSET_UNION];
        MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[]]];
    ALL_TAC] THEN
  (* The product over the union is the product of the product formula. *)
  SUBGOAL_THEN
   `product (su UNION sd) (\p. &(ideal_norm (ring_of_integers (k:A ring)) p)
     zpow --((dedekind_valuation (ring_of_integers k,k) I p r))) =
    product sr (\p. &(ideal_norm (ring_of_integers k) p) zpow
      --((dedekind_valuation (ring_of_integers k,k) I p r)))`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC PRODUCT_SUPERSET THEN CONJ_TAC THENL
     [EXPAND_TAC "sr" THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `(p:A->bool) IN su` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(p:A->bool) IN sd` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~((dedekind_valuation (ring_of_integers (k:A ring),(k:A
        ring)) I p r) = &0)` THEN
      SUBGOAL_THEN
       `(e:(A->bool)->int) p = &0 /\ abs((dedekind_valuation (ring_of_integers
         (k:A ring),(k:A ring)) I p r)) <= e p`
      MP_TAC THENL [ASM_SMT_TAC[]; INT_ARITH_TAC];
      X_GEN_TAC `p:A->bool` THEN EXPAND_TAC "sr" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(dedekind_valuation (ring_of_integers (k:A ring),(k:A
        ring)) I p r) = &0` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; REWRITE_TAC[INT_NEG_0; REAL_ZPOW_0]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= ee /\ ee <= product (complex_embeddings (k:A ring)) a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ee" THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LE THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; NORM_POS_LE];
      MATCH_MP_TAC PRODUCT_LE THEN
      ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; NORM_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < product su (\p:A->bool. &(ideal_norm (ring_of_integers
    (k:A ring)) p) zpow m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_LT THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= product sd (\p:A->bool. &(ideal_norm (ring_of_integers (k:A ring))
     p) zpow (e p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ZPOW_LE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`product sr (\p. &(ideal_norm (ring_of_integers (k:A ring)) p) zpow
     --((dedekind_valuation (ring_of_integers k,k) I p r)))`; `ee:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The bound for ratios. For a compact set c1 of adeles there is a bound b:  *)
(* if r is a nonzero element of k, r + 1/r agrees with a member of c1 at the *)
(* infinite places and at the primes outside a finite nonempty set su of     *)
(* primes, and r has the same valuation m at all primes of su, then the      *)
(* absolute value of m is at most b.                                         *)
(* ========================================================================= *)

let CBDREG2_RATIO_UPPER = prove
 (`!(k:A ring) (c1:reg2_ad->bool).
     number_field k /\ compact_in (adele_topology k) c1
     ==> ?b. !su r m y.
           FINITE su /\ ~(su = {}) /\ (!p. p IN su ==> prime_ideal
             (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
           r IN ring_carrier k /\ ~(r = ring_0 k) /\ y IN c1 /\
           FST y = infinite_adele_map k (ring_add k r (ring_inv k r)) /\
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
             IN su)
                ==> SND y p =
                    finite_adele_map (ring_of_integers k,k) I
                      (ring_add k r (ring_inv k r)) p) /\
           (!p. p IN su ==> (dedekind_valuation (ring_of_integers k,k) I p r)
             = m)
           ==> real_of_int m <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:reg2_ad->bool`] CBDREG2_ARCH_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `bd:(A->complex)->real`) THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:reg2_ad->bool`] CBDREG2_FIN_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `sd = {p | prime_ideal (ring_of_integers (k:A ring)) p /\
              ~(p = {ring_0 k}) /\ ~((dedekind_valuation (ring_of_integers
                k,k) I p d) = &0)}` THEN
  SUBGOAL_THEN `FINITE (sd:(A->bool)->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `d:A`] NUMBER_FIELD_PRODUCT_FORMULA) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
    {ring_0 (k:A ring)}) ==> &0 <= (dedekind_valuation (ring_of_integers k,k)
    I p d)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `d:A`]
     DEDEKIND_VALUATION_INTEGRAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_IMAGE; I_THM] THEN ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `product (sd:(A->bool)->bool) (\p. &(ideal_norm (ring_of_integers (k:A
     ring)) p) zpow (dedekind_valuation (ring_of_integers k,k) I p d)) *
    product (complex_embeddings k)
      (\em. abs((bd:(A->complex)->real) em) + &1)` THEN
  MAP_EVERY X_GEN_TAC
   [`su:(A->bool)->bool`; `r:A`; `m:int`; `y:reg2_ad`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= product (sd:(A->bool)->bool)
            (\p. &(ideal_norm (ring_of_integers (k:A ring)) p) zpow
              (dedekind_valuation (ring_of_integers k,k) I p d)) *
          product (complex_embeddings k)
            (\em. abs((bd:(A->complex)->real) em) + &1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_ZPOW_LE THEN REWRITE_TAC[REAL_POS];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `(m:int) <= &0` THENL
   [TRANS_TAC REAL_LE_TRANS `&0` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(m:int) <= &0` THEN REWRITE_TAC[int_le; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. (m:int) = &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN
    UNDISCH_TAC `~((m:int) <= &0)` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
     ring)}) /\ ~(p IN su) ==> abs((dedekind_valuation (ring_of_integers k,k)
     I p r)) <= (dedekind_valuation (ring_of_integers k,k) I p d)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC DEDEKIND_VALUATION_ADD_INV_BOUND THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
    ASM_CASES_TAC `ring_add k r (ring_inv k r):A = ring_0 k` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && free_in `c1:reg2_ad->bool` (concl th) &&
      cbdreg2_has "finite_adele_map" (concl th))) THEN
    EXISTS_TAC `y:reg2_ad` THEN ASM_SIMP_TAC[RING_ADD; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!em. em IN complex_embeddings (k:A ring)
         ==> norm(em (r:A)) <= abs((bd:(A->complex)->real) em) + &1`
  ASSUME_TAC THENL
   [X_GEN_TAC `em:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (k,complex_ring) (em:A->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(em:A->complex) IN complex_embeddings k` THEN
      SIMP_TAC[complex_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(em:A->complex)(ring_add k r (ring_inv k r)) = em r + inv(em r)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> MP_TAC(SPECL [`r:A`; `ring_inv k (r:A)`]
        (MATCH_MP RING_HOMOMORPHISM_ADD th))) THEN
      ASM_SIMP_TAC[RING_INV; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPEC `r:A`
        (MATCH_MP RING_HOMOMORPHISM_INV th))) THEN
      ASM_SIMP_TAC[FIELD_UNIT; COMPLEX_RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `norm(FST (y:reg2_ad) (em:A->complex)) <= bd em`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[infinite_adele_map; RESTRICTION] THEN
    MP_TAC(SPEC `(em:A->complex) r` CBDREG2_NORM_ADD_INV) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `r:A`; `su:(A->bool)->bool`; `&n:int`;
    `sd:(A->bool)->bool`; `\p:A->bool. (dedekind_valuation (ring_of_integers
      (k:A ring),(k:A ring)) I p d)`;
    `\em:A->complex. abs((bd:(A->complex)->real) em) + &1`]
   CBDREG2_PRODUCT_FORMULA_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "sd" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `m <= q ==> q <= b ==> m <= b`) THEN
  REWRITE_TAC[int_of_num_th] THEN
  UNDISCH_TAC `~(su:(A->bool)->bool = {})` THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `p0:A->bool`) THEN
  TRANS_TAC REAL_LE_TRANS
   `product (su:(A->bool)->bool) (\p. if p = p0 then &2 pow n else &1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[PRODUCT_DELTA] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[LT_POW2_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ZPOW_NUM] THEN COND_CASES_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC]]);;

let CBDREG2_RATIO_BOUND = prove
 (`!(k:A ring) (c1:reg2_ad->bool).
     number_field k /\ compact_in (adele_topology k) c1
     ==> ?n0. !su r m y.
           FINITE su /\ ~(su = {}) /\ (!p. p IN su ==> prime_ideal
             (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
           r IN ring_carrier k /\ ~(r = ring_0 k) /\ y IN c1 /\
           FST y = infinite_adele_map k (ring_add k r (ring_inv k r)) /\
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
             IN su)
                ==> SND y p =
                    finite_adele_map (ring_of_integers k,k) I
                      (ring_add k r (ring_inv k r)) p) /\
           (!p. p IN su ==> (dedekind_valuation (ring_of_integers k,k) I p r)
             = m)
           ==> abs m <= &n0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c1:reg2_ad->bool`] CBDREG2_RATIO_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(SPEC `b:real` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n0:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`su:(A->bool)->bool`; `r:A`; `m:int`; `y:reg2_ad`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_unit k (r:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (r:A) IN ring_carrier k /\ ~(ring_inv k r = ring_0 k) /\
    ring_inv k (ring_inv k r) = r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_INV];
      MP_TAC(ISPECL [`k:A ring`; `r:A`] RING_UNIT_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      MATCH_MP_TAC RING_INV_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (ring_inv k r) r:A = ring_add k r (ring_inv k r)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_ADD_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN su ==> (dedekind_valuation (ring_of_integers (k:A
    ring),(k:A ring)) I p (ring_inv k r)) = --m`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
      `r:A`] DEDEKIND_VALUATION_INV) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && cbdreg2_has "real_of_int" (concl th)
    then MP_TAC(SPECL [`su:(A->bool)->bool`; `r:A`; `m:int`; `y:reg2_ad`] th)
         THEN
         MP_TAC(SPECL [`su:(A->bool)->bool`; `ring_inv k (r:A)`; `--m:int`;
                       `y:reg2_ad`] th)
    else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `b <= &n0` THEN
  REWRITE_TAC[int_le; int_abs_th; int_of_num_th; int_neg_th] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* The invariant trace^2 / det - 2 of a matrix of GL2, written               *)
(* trace^2 * det(inverse) - (1 + 1). It commutes with ring homomorphisms; on *)
(* GL2 of the adeles it is continuous, and it agrees for two matrices where  *)
(* their components agree.                                                   *)
(* ========================================================================= *)

let CBDREG2_XMAP_HOM = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (m:A^2^2).
     ring_homomorphism (r,r') f /\ m IN group_carrier(general_linear_group r)
     ==> f (ring_sub r (ring_mul r (ring_mul r (ring_matrix_trace r m)
       (ring_matrix_trace r m)) (ring_matrix_det r (ring_matrix_inv r m)))
       (ring_add r (ring_1 r) (ring_1 r))) = (ring_sub r' (ring_mul r'
       (ring_mul r' (ring_matrix_trace r' (ring_matrix_map f m))
       (ring_matrix_trace r' (ring_matrix_map f m))) (ring_matrix_det r'
       (ring_matrix_inv r' (ring_matrix_map f m)))) (ring_add r' (ring_1 r')
       (ring_1 r')))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `m:A^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`; `m:A^2^2`]
    RING_MATRIX_MAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `f:A->B`; `ring_matrix_inv r (m:A^2^2)`]
   RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[RING_MATRIX_INV] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
             MATCH_MP RING_HOMOMORPHISM_MUL th;
             MATCH_MP RING_HOMOMORPHISM_ADD th;
             MATCH_MP RING_HOMOMORPHISM_1 th;
             RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET; RING_MUL;
             RING_ADD; RING_1]));;

let CBDREG2_XMAP_CONTINUOUS = prove
 (`!(k:A ring).
     number_field k
     ==> continuous_map ((general_linear_topology (adele_ring k)
       (adele_topology k)),adele_topology k)
           (\gx:reg2_ad^2^2. (ring_sub (adele_ring k) (ring_mul (adele_ring k)
             (ring_mul (adele_ring k) (ring_matrix_trace (adele_ring k) gx)
             (ring_matrix_trace (adele_ring k) gx)) (ring_matrix_det
             (adele_ring k) (ring_matrix_inv (adele_ring k) gx))) (ring_add
             (adele_ring k) (ring_1 (adele_ring k)) (ring_1 (adele_ring
             k)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
  SUBGOAL_THEN
   `topspace (adele_topology k) = ring_carrier (adele_ring (k:A ring))`
  ASSUME_TAC THENL [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\gx:reg2_ad^2^2.
      ring_sub (adele_ring k)
       (ring_mul (adele_ring k)
         (ring_mul (adele_ring k)
           (ring_add (adele_ring k) (gx$1$1) (gx$2$2))
           (ring_add (adele_ring k) (gx$1$1) (gx$2$2)))
         (ring_sub (adele_ring k)
           (ring_mul (adele_ring k)
             ((ring_matrix_inv (adele_ring k) gx)$1$1)
             ((ring_matrix_inv (adele_ring k) gx)$2$2))
           (ring_mul (adele_ring k)
             ((ring_matrix_inv (adele_ring k) gx)$1$2)
             ((ring_matrix_inv (adele_ring k) gx)$2$1))))
       (ring_add (adele_ring k) (ring_1 (adele_ring k))
                                (ring_1 (adele_ring (k:A ring))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    X_GEN_TAC `gx:reg2_ad^2^2` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_INV];
    ALL_TAC] THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`; i; j]
      (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)))
    [(`1`,`1`); (`1`,`2`); (`2`,`1`); (`2`,`2`)] THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_1]]);;

let CBDREG2_FST_ENTRIES = prove
 (`!(x:(A#B)^2^2) (x':(A#B)^2^2).
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> FST(x$i$j) = FST(x'$i$j)) <=>
     ring_matrix_map FST x = ring_matrix_map FST x'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2] THEN MESON_TAC[]);;

let CBDREG2_XMAP_AGREE = prove
 (`!(k:A ring) su (x:reg2_ad^2^2) x'.
     x IN group_carrier(general_linear_group(adele_ring k)) /\ x' IN
       group_carrier(general_linear_group(adele_ring k)) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> FST(x$i$j) = FST(x'$i$j)) /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN
       su) ==> local_at k p x = local_at k p x')
     ==> FST (ring_sub (adele_ring k) (ring_mul (adele_ring k) (ring_mul
       (adele_ring k) (ring_matrix_trace (adele_ring k) x) (ring_matrix_trace
       (adele_ring k) x)) (ring_matrix_det (adele_ring k) (ring_matrix_inv
       (adele_ring k) x))) (ring_add (adele_ring k) (ring_1 (adele_ring k))
       (ring_1 (adele_ring k)))) = FST (ring_sub (adele_ring k) (ring_mul
       (adele_ring k) (ring_mul (adele_ring k) (ring_matrix_trace (adele_ring
       k) x') (ring_matrix_trace (adele_ring k) x')) (ring_matrix_det
       (adele_ring k) (ring_matrix_inv (adele_ring k) x'))) (ring_add
       (adele_ring k) (ring_1 (adele_ring k)) (ring_1 (adele_ring k)))) /\
         (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
           IN su)
              ==> SND (ring_sub (adele_ring k) (ring_mul (adele_ring k)
                (ring_mul (adele_ring k) (ring_matrix_trace (adele_ring k) x)
                (ring_matrix_trace (adele_ring k) x)) (ring_matrix_det
                (adele_ring k) (ring_matrix_inv (adele_ring k) x))) (ring_add
                (adele_ring k) (ring_1 (adele_ring k)) (ring_1 (adele_ring
                k)))) p =
                  SND (ring_sub (adele_ring k) (ring_mul (adele_ring k)
                    (ring_mul (adele_ring k) (ring_matrix_trace (adele_ring k)
                    x') (ring_matrix_trace (adele_ring k) x'))
                    (ring_matrix_det (adele_ring k) (ring_matrix_inv
                    (adele_ring k) x'))) (ring_add (adele_ring k) (ring_1
                    (adele_ring k)) (ring_1 (adele_ring k)))) p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDREG2_FST_ENTRIES] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism (adele_ring (k:A ring),infinite_adele_ring k) FST`
    ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
      `FST:reg2_ad->reg2_ia`; `x:reg2_ad^2^2`] CBDREG2_XMAP_HOM) THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
      `FST:reg2_ad->reg2_ia`; `x':reg2_ad^2^2`] CBDREG2_XMAP_HOM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDREG2_EVAL_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (\y:reg2_ad. SND y (p:A->bool)) (x:reg2_ad^2^2) =
    ring_matrix_map (\y:reg2_ad. SND y p) (x':reg2_ad^2^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `x:reg2_ad^2^2`]
      CBDREG2_LOCAL_AT_MAP) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`; `x':reg2_ad^2^2`]
      CBDREG2_LOCAL_AT_MAP) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `(fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) p))`;
    `\y:reg2_ad. SND y (p:A->bool)`; `x:reg2_ad^2^2`] CBDREG2_XMAP_HOM) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `(fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) p))`;
    `\y:reg2_ad. SND y (p:A->bool)`; `x':reg2_ad^2^2`] CBDREG2_XMAP_HOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ========================================================================= *)
(* The trace and the invariant of x^-1 q (z x) for q in GL2(k) with          *)
(* eigenvalues a, b in k: the trace is z times that of q, and the invariant  *)
(* is the image of r + 1/r, r = a / b.                                       *)
(* ========================================================================= *)

let CBDREG2_CONJ_SCALAR_TRACE = prove
 (`!(k:A ring) (x:reg2_ad^2^2) (c:A^2^2) z.
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
       /\
     c IN group_carrier(general_linear_group k) /\
     ring_unit (adele_ring k) z
     ==> ring_matrix_trace (adele_ring k)
           (ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring k)) x)
             (ring_matrix_map (adele_map k) c)) (ring_matrix_mul (adele_ring
             k) (ring_matrix_scalar (adele_ring k) z) x)) =
         ring_mul (adele_ring k) z (adele_map k (ring_matrix_trace k c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_map (adele_map (k:A ring)) c):reg2_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_scalar (adele_ring (k:A ring)) z):reg2_ad^2^2)
    IN group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (group_inv
      (general_linear_group(adele_ring k)) (x:reg2_ad^2^2)) (ring_matrix_map
      (adele_map k) (c:A^2^2)))`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar (adele_ring
      k) z) (x:reg2_ad^2^2))`]
   RING_MATRIX_TRACE_MUL_SYM_2) THEN
  REWRITE_TAC[RING_MATRIX_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `(ring_matrix_scalar (adele_ring (k:A ring))
     z):reg2_ad^2^2`;
    `x:reg2_ad^2^2`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (group_inv
      (general_linear_group(adele_ring k)) (x:reg2_ad^2^2)) (ring_matrix_map
      (adele_map k) (c:A^2^2)))`]
   RING_MATRIX_MUL_ASSOC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(ring_matrix_map (adele_map (k:A ring)) c):reg2_ad^2^2`;
     `x:reg2_ad^2^2`]
   CBDREG2_GA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `z:reg2_ad`; `(ring_matrix_map (adele_map (k:A
     ring)) c):reg2_ad^2^2`]
   RING_MATRIX_TRACE_SCALAR_MUL) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_TRACE_MAP THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]);;

let CBDREG2_XMAP_CONJ = prove
 (`!(k:A ring) (x:reg2_ad^2^2) (q:A^2^2) z a b.
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
       /\
     q IN group_carrier(general_linear_group k) /\
     ring_unit (adele_ring k) z /\
     a IN ring_carrier k /\ b IN ring_carrier k /\
     ring_matrix_trace k q = ring_add k a b /\
     ring_matrix_det k q = ring_mul k a b
     ==> (ring_sub (adele_ring k) (ring_mul (adele_ring k) (ring_mul
       (adele_ring k) (ring_matrix_trace (adele_ring k) (ring_matrix_mul
       (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
       (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k)
       q)) (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
       z) x))) (ring_matrix_trace (adele_ring k) (ring_matrix_mul (adele_ring
       k) (ring_matrix_mul (adele_ring k) (group_inv
       (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k)
       q)) (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
       z) x)))) (ring_matrix_det (adele_ring k) (ring_matrix_inv (adele_ring
       k) (ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
       (group_inv (general_linear_group(adele_ring k)) x) (ring_matrix_map
       (adele_map k) q)) (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
       (adele_ring k) z) x))))) (ring_add (adele_ring k) (ring_1 (adele_ring
       k)) (ring_1 (adele_ring k)))) =
         adele_map k
           (ring_add k (ring_mul k a (ring_inv k b))
                       (ring_inv k (ring_mul k a (ring_inv k b))))`,
  let lemma = RING_RULE
   `!r (z:A) zi a ai b bi.
        z IN ring_carrier r /\ zi IN ring_carrier r /\
        a IN ring_carrier r /\ ai IN ring_carrier r /\
        b IN ring_carrier r /\ bi IN ring_carrier r /\
        ring_mul r z zi = ring_1 r /\ ring_mul r a ai = ring_1 r /\
        ring_mul r b bi = ring_1 r
        ==> ring_sub r
             (ring_mul r
               (ring_mul r (ring_mul r z (ring_add r a b))
                           (ring_mul r z (ring_add r a b)))
               (ring_mul r (ring_mul r ai bi) (ring_mul r zi zi)))
             (ring_add r (ring_1 r) (ring_1 r)) =
            ring_add r (ring_mul r a bi) (ring_mul r ai b)` in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (a:A) /\ ring_unit k (b:A)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(q:A^2^2) IN group_carrier(general_linear_group k)` THEN
    ASM_SIMP_TAC[CONJUNCT1 GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                 RING_UNIT_MUL_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (adele_map k (a:A)) /\
    ring_unit (adele_ring k) (adele_map k (b:A))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`; `q:A^2^2`; `z:reg2_ad`]
    CBDREG2_CONJ_SCALAR_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`; `q:A^2^2`; `z:reg2_ad`]
    ADELE_GL_CONJ_SCALAR_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul (adele_ring k)
      (group_inv (general_linear_group(adele_ring k)) (x:reg2_ad^2^2))
      (ring_matrix_map (adele_map k) (q:A^2^2))) (ring_matrix_mul (adele_ring
      k) (ring_matrix_scalar (adele_ring k) z) x))`]
   RING_MATRIX_DET_INV) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL; RING_UNIT_HOMOMORPHIC_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (b:A) IN ring_carrier k /\ ring_unit k (ring_inv k b)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (a:A) (ring_inv k b) IN ring_carrier k /\
    ring_unit k (ring_mul k a (ring_inv k b))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (ring_mul k (a:A) (ring_inv k b)) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_INV th;
                 RING_INV; RING_MUL; RING_UNIT_MUL; RING_UNIT_INV]) THEN
  SUBGOAL_THEN
   `ring_inv (adele_ring k)
     (ring_mul (adele_ring k)
       (ring_mul (adele_ring k) (adele_map k (a:A)) (adele_map k b))
       (ring_mul (adele_ring k) z z)) =
    ring_mul (adele_ring k)
     (ring_mul (adele_ring k) (ring_inv (adele_ring k) (adele_map k a))
                              (ring_inv (adele_ring k) (adele_map k b)))
     (ring_mul (adele_ring k) (ring_inv (adele_ring k) z)
                              (ring_inv (adele_ring k) z))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_INV_MUL; RING_MUL; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (adele_ring k)
     (ring_mul (adele_ring k) (adele_map k (a:A))
       (ring_inv (adele_ring k) (adele_map k b))) =
    ring_mul (adele_ring k) (ring_inv (adele_ring k) (adele_map k a))
                            (adele_map k b)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_INV_MUL; RING_INV; RING_INV_INV; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN
  ASM_SIMP_TAC[RING_MUL_RINV; RING_INV; RING_UNIT_IN_CARRIER]);;

(* ========================================================================= *)
(* The valuation of a / b at a prime where z (a + b) has valuation 0 and     *)
(* a b z^2 has valuation n (z a unit finite adele): it is n or -n, unless    *)
(* n = 0.                                                                    *)
(* ========================================================================= *)

let CBDREG2_REGULAR_RATIO_VALUATION = prove
 (`!(k:A ring) p a b zf n.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
       /\
     a IN ring_carrier k /\ b IN ring_carrier k /\
     ~(a = ring_0 k) /\ ~(b = ring_0 k) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) zf /\
     ~((ring_mul (finite_adele_ring(ring_of_integers k)) zf (finite_adele_map
       (ring_of_integers k,k) I (ring_add k a b))) p =
       ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
     finite_adele_valuation (ring_of_integers k) p (ring_mul
       (finite_adele_ring(ring_of_integers k)) zf (finite_adele_map
       (ring_of_integers k,k) I (ring_add k a b))) = &0 /\
     finite_adele_valuation (ring_of_integers k) p (ring_mul
       (finite_adele_ring(ring_of_integers k)) (finite_adele_map
       (ring_of_integers k,k) I (ring_mul k a b))
                (ring_mul (finite_adele_ring(ring_of_integers k)) zf zf)) = &n
     ==> abs((dedekind_valuation (ring_of_integers k,k) I p (ring_mul k a
       (ring_inv k b)))) = &n \/
         &n <= (&0:int)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
   RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = {ring_0 (ring_of_integers (k:A ring))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add k (a:A) b = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && cbdreg2_has "finite_adele_map" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_UNIT_IN_CARRIER] THEN
    REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit k (a:A) /\ ring_unit k (b:A) /\ ring_unit k (ring_add k a b)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_mul k (a:A) b = ring_0 k) /\ ring_inv k b IN ring_carrier k /\
    ~(ring_inv k (b:A) = ring_0 k) /\ ring_add k b a = ring_add k a b`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`] RING_UNIT_MUL) THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MUL];
      ASM_SIMP_TAC[RING_INV];
      MP_TAC(ISPECL [`k:A ring`; `b:A`] RING_UNIT_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_INV];
      ASM_MESON_TAC[RING_ADD_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers k)) (finite_adele_map
     (ring_of_integers k,k) I (ring_add k (a:A) b)) /\
    ring_unit (finite_adele_ring(ring_of_integers k)) (finite_adele_map
      (ring_of_integers k,k) I (ring_mul k (a:A) b)) /\
    ring_unit (finite_adele_ring(ring_of_integers k)) (ring_mul
      (finite_adele_ring(ring_of_integers k)) (zf:reg2_fa) zf)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_UNIT_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `&n:int`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `&0:int`)) THEN
  ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MUL_UNIT] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `ring_add k (a:A) b`] FINITE_ADELE_VALUATION_MAP) THEN
  ASM_SIMP_TAC[RING_ADD] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `ring_mul k (a:A) b`] FINITE_ADELE_VALUATION_MAP) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `a:A`; `b:A`] DEDEKIND_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `a:A`; `ring_inv k (b:A)`] DEDEKIND_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `b:A`] DEDEKIND_VALUATION_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `a:A`; `b:A`] DEDEKIND_VALUATION_ADD) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `a:A`; `b:A`] DEDEKIND_VALUATION_ADD_STRICT) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`; `p:A->bool`;
    `b:A`; `a:A`] DEDEKIND_VALUATION_ADD_STRICT) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* The conjugates x^-1 q (z x) of rational matrices with eigenvalues in k    *)
(* are not regular of large exponent with support in a compact set away from *)
(* the primes where they are regular.                                        *)
(* ========================================================================= *)

let CBDREG2_CONJ_IN_GA = prove
 (`!(k:A ring) (x:reg2_ad^2^2) (q:A^2^2) z.
     number_field k /\ x IN group_carrier(general_linear_group(adele_ring k))
       /\
     q IN group_carrier(general_linear_group k) /\
     ring_unit (adele_ring k) z
     ==> (ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
       (group_inv (general_linear_group(adele_ring k)) x) (ring_matrix_map
       (adele_map k) q)) (ring_matrix_mul (adele_ring k) (ring_matrix_scalar
       (adele_ring k) z) x)) IN group_carrier(general_linear_group(adele_ring
       k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_map (adele_map (k:A ring)) q):reg2_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_scalar (adele_ring (k:A ring)) z):reg2_ad^2^2)
    IN group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let CBDREG2_SPLIT_PROPER_GEN = prove
 (`!(k:A ring) c.
     number_field k /\ compact_in (general_linear_topology (adele_ring k)
       (adele_topology k)) c
     ==> ?n0. !su n q a b (x:reg2_ad^2^2) z g'.
           n0 < n /\ FINITE su /\ ~(su = {}) /\
           (!p. p IN su ==> prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0 k})) /\
           x IN group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
             (adele_ring k) z /\
           q IN group_carrier(general_linear_group k) /\
           a IN ring_carrier k /\ b IN ring_carrier k /\
           ring_matrix_trace k q = ring_add k a b /\
           ring_matrix_det k q = ring_mul k a b /\
           g' IN c /\
           (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> FST((ring_matrix_mul (adele_ring k) (ring_matrix_mul
                    (adele_ring k) (group_inv (general_linear_group(adele_ring
                    k)) x) (ring_matrix_map (adele_map k) q)) (ring_matrix_mul
                    (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                    x))$i$j) = FST(g'$i$j)) /\
           (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p
             IN su)
                ==> local_at k p (ring_matrix_mul (adele_ring k)
                  (ring_matrix_mul (adele_ring k) (group_inv
                  (general_linear_group(adele_ring k)) x) (ring_matrix_map
                  (adele_map k) q)) (ring_matrix_mul (adele_ring k)
                  (ring_matrix_scalar (adele_ring k) z) x)) = local_at k p g')
                  /\
           (!p. p IN su
                ==> ~(SND(ring_matrix_trace (adele_ring k) (ring_matrix_mul
                  (adele_ring k) (ring_matrix_mul (adele_ring k) (group_inv
                  (general_linear_group(adele_ring k)) x) (ring_matrix_map
                  (adele_map k) q)) (ring_matrix_mul (adele_ring k)
                  (ring_matrix_scalar (adele_ring k) z) x))) p =
                      ring_0 (fraction_ring(adic_completion_ring
                        (ring_of_integers k) p))) /\
                    finite_adele_valuation (ring_of_integers k) p
                      (SND(ring_matrix_trace (adele_ring k)
                                   (ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k) (group_inv
                              (general_linear_group(adele_ring k)) x)
                              (ring_matrix_map (adele_map k) q))
                              (ring_matrix_mul (adele_ring k)
                              (ring_matrix_scalar (adele_ring k) z) x)))) = &0
                              /\
                    finite_adele_valuation (ring_of_integers k) p
                      (SND(ring_matrix_det (adele_ring k)
                                   (ring_matrix_mul (adele_ring k)
                              (ring_matrix_mul (adele_ring k) (group_inv
                              (general_linear_group(adele_ring k)) x)
                              (ring_matrix_map (adele_map k) q))
                              (ring_matrix_mul (adele_ring k)
                              (ring_matrix_scalar (adele_ring k) z) x)))) =
                              &n) /\
           (!p p'. p IN su /\ p' IN su
                   ==> (dedekind_valuation (ring_of_integers k,k) I p
                     (ring_mul k a (ring_inv k b))) =
                       (dedekind_valuation (ring_of_integers k,k) I p'
                         (ring_mul k a (ring_inv k b))))
           ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `IMAGE (\gx:reg2_ad^2^2. (ring_sub (adele_ring (k:A ring)) (ring_mul
      (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A ring))
      (ring_matrix_trace (adele_ring (k:A ring)) gx) (ring_matrix_trace
      (adele_ring (k:A ring)) gx)) (ring_matrix_det (adele_ring (k:A ring))
      (ring_matrix_inv (adele_ring (k:A ring)) gx))) (ring_add (adele_ring
      (k:A ring)) (ring_1 (adele_ring (k:A ring))) (ring_1 (adele_ring (k:A
      ring)))))) c`]
   CBDREG2_RATIO_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (k:A ring))
      (adele_topology (k:A ring))):(reg2_ad^2^2)topology` THEN
    ASM_SIMP_TAC[CBDREG2_XMAP_CONTINUOUS];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g':reg2_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`; `q:A^2^2`; `z:reg2_ad`]
    CBDREG2_CONJ_IN_GA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:reg2_ad^2^2`; `q:A^2^2`; `z:reg2_ad`; `a:A`; `b:A`]
   CBDREG2_XMAP_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `su:(A->bool)->bool`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul (adele_ring
      (k:A ring)) (group_inv (general_linear_group(adele_ring (k:A ring)))
      (x:reg2_ad^2^2)) (ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)))
      (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar (adele_ring
      (k:A ring)) z) (x:reg2_ad^2^2)))`; `g':reg2_ad^2^2`]
   CBDREG2_XMAP_AGREE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[adele_map] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_unit k (a:A) /\ ring_unit k (b:A)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(q:A^2^2) IN group_carrier(general_linear_group k)` THEN
    ASM_SIMP_TAC[CONJUNCT1 GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                 RING_UNIT_MUL_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(a = ring_0 k) /\ ~(b:A = ring_0 k)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (a:A)` THEN UNDISCH_TAC `ring_unit k (b:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (a:A) (ring_inv k b) IN ring_carrier k /\
    ~(ring_mul k a (ring_inv k b) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_unit k (ring_mul k (a:A) (ring_inv k b))` MP_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN su
        ==> abs((dedekind_valuation (ring_of_integers (k:A ring),(k:A ring)) I
          p (ring_mul k a (ring_inv k b)))) = &n \/
            &n <= (&0:int)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CBDREG2_REGULAR_RATIO_VALUATION THEN
    EXISTS_TAC `SND (z:reg2_ad)` THEN
    ASM_SIMP_TAC[ADELE_RING_UNIT_SND] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      cbdreg2_has "finite_adele_valuation" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`; `q:A^2^2`; `z:reg2_ad`]
      CBDREG2_CONJ_SCALAR_TRACE) THEN
    MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`; `q:A^2^2`; `z:reg2_ad`]
      ADELE_GL_CONJ_SCALAR_DET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADELE_RING_MUL_SND; adele_map] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `r = ring_mul k (a:A) (ring_inv k b)` THEN
  SUBGOAL_THEN `?p0:A->bool. p0 IN su` (X_CHOOSE_TAC `p0:A->bool`) THENL
   [ASM_SMT_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_sub (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A ring))
     (ring_mul (adele_ring (k:A ring)) (ring_matrix_trace (adele_ring (k:A
     ring)) (g':reg2_ad^2^2)) (ring_matrix_trace (adele_ring (k:A ring))
     (g':reg2_ad^2^2))) (ring_matrix_det (adele_ring (k:A ring))
     (ring_matrix_inv (adele_ring (k:A ring)) (g':reg2_ad^2^2)))) (ring_add
     (adele_ring (k:A ring)) (ring_1 (adele_ring (k:A ring))) (ring_1
     (adele_ring (k:A ring))))) IN
    IMAGE (\gx:reg2_ad^2^2. (ring_sub (adele_ring (k:A ring)) (ring_mul
      (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A ring))
      (ring_matrix_trace (adele_ring (k:A ring)) gx) (ring_matrix_trace
      (adele_ring (k:A ring)) gx)) (ring_matrix_det (adele_ring (k:A ring))
      (ring_matrix_inv (adele_ring (k:A ring)) gx))) (ring_add (adele_ring
      (k:A ring)) (ring_1 (adele_ring (k:A ring))) (ring_1 (adele_ring (k:A
      ring)))))) c`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g':reg2_ad^2^2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
     ring)}) /\ ~(p IN su)
        ==> SND (ring_sub (adele_ring k) (ring_mul (adele_ring k) (ring_mul
          (adele_ring k) (ring_matrix_trace (adele_ring k) (g':reg2_ad^2^2))
          (ring_matrix_trace (adele_ring k) (g':reg2_ad^2^2)))
          (ring_matrix_det (adele_ring k) (ring_matrix_inv (adele_ring k)
          (g':reg2_ad^2^2)))) (ring_add (adele_ring k) (ring_1 (adele_ring k))
          (ring_1 (adele_ring k)))) p =
            (finite_adele_map (ring_of_integers k,k) I (ring_add k r (ring_inv
              k r))) p`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN su ==> (dedekind_valuation (ring_of_integers (k:A
    ring),(k:A ring)) I p r) = (dedekind_valuation (ring_of_integers k,k) I p0
    r)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`su:(A->bool)->bool`; `r:A`; `(dedekind_valuation (ring_of_integers (k:A
     ring),(k:A ring)) I p0 r)`;
    `(ring_sub (adele_ring (k:A ring)) (ring_mul (adele_ring (k:A ring))
      (ring_mul (adele_ring (k:A ring)) (ring_matrix_trace (adele_ring (k:A
      ring)) (g':reg2_ad^2^2)) (ring_matrix_trace (adele_ring (k:A ring))
      (g':reg2_ad^2^2))) (ring_matrix_det (adele_ring (k:A ring))
      (ring_matrix_inv (adele_ring (k:A ring)) (g':reg2_ad^2^2)))) (ring_add
      (adele_ring (k:A ring)) (ring_1 (adele_ring (k:A ring))) (ring_1
      (adele_ring (k:A ring)))))`] o check (fun th ->
      is_forall(concl th) && free_in `n0:num` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p0:A->bool` o check (fun th ->
    is_forall(concl th) && cbdreg2_has "int_abs" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(n0:num) < n` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  MP_TAC(SPEC `n0:num` INT_POS) THEN INT_ARITH_TAC);;

let CBDREG2_SPLIT_PROPER = prove
 (`!(k:A ring) (u:A->bool) c.
     number_field k /\ prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k})
       /\ compact_in (general_linear_topology (adele_ring k) (adele_topology
       k)) c
     ==> ?n0. !n gx q a b.
            n0 < n /\ q IN group_carrier(general_linear_group k) /\
            a IN ring_carrier k /\ b IN ring_carrier k /\
            ring_matrix_trace k q = ring_add k a b /\
            ring_matrix_det k q = ring_mul k a b /\
            (?g'. g' IN c /\
                  (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                         ==> FST(gx$i$j) = FST(g'$i$j)) /\
                  (!p. ~(p = u) ==> local_at k p gx = local_at k p g')) /\
            ~(SND(ring_matrix_trace (adele_ring k) gx) u = ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers k) u))) /\
            finite_adele_valuation (ring_of_integers k) u
              (SND(ring_matrix_trace (adele_ring k) gx)) = &0 /\
            finite_adele_valuation (ring_of_integers k) u
              (SND(ring_matrix_det (adele_ring k) gx)) = &n
            ==> !x z. x IN group_carrier(general_linear_group(adele_ring k))
              /\ ring_unit (adele_ring k) z
                      ==> ~(gx = (ring_matrix_mul (adele_ring k)
                        (ring_matrix_mul (adele_ring k) (group_inv
                        (general_linear_group(adele_ring k)) x)
                        (ring_matrix_map (adele_map k) q)) (ring_matrix_mul
                        (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
                        x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `c:reg2_ad^2^2->bool`]
    CBDREG2_SPLIT_PROPER_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`{u:A->bool}`; `n:num`; `q:A^2^2`; `a:A`; `b:A`; `x:reg2_ad^2^2`;
    `z:reg2_ad`; `g':reg2_ad^2^2`] o check (fun th ->
      is_forall(concl th) && free_in `n0:num` (concl th))) THEN
  ASM_REWRITE_TAC[FINITE_SING; NOT_INSERT_EMPTY; IN_SING;
                  FORALL_UNWIND_THM2] THEN
  ASM_SMT_TAC[]);;

(* The elements of the central, unipotent and hyperbolic cells have their    *)
(* eigenvalues in k.                                                         *)

let CBDREG2_NONELLIPTIC_SPLIT = prove
 (`!(k:A ring) (m:A^2^2).
     m IN gl2_central_cell k \/ m IN gl2_unipotent_cell k \/
     m IN gl2_hyperbolic_cell k
     ==> m IN group_carrier(general_linear_group k) /\
         ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
               ring_matrix_trace k m = ring_add k a b /\
               ring_matrix_det k m = ring_mul k a b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[gl2_central_cell; gl2_unipotent_cell; gl2_hyperbolic_cell;
              IN_ELIM_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (DISJ_CASES_THEN2 MP_TAC MP_TAC)) THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`c:A`; `c:A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `ring_matrix_scalar k (c:A):A^2^2`]
        RING_MATRIX_TRACE_DET_2) THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN DISCH_THEN(K ALL_TAC) THEN
      SIMP_TAC[ring_matrix_scalar; LAMBDA_BETA; DIMINDEX_2; ARITH];
      ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`a:A`; `a:A`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN
    ASM_REWRITE_TAC[]]);;

let REG_VANISH = prove
 (`!(k:A ring) u c.
       number_field k /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\
       compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c
       ==> ?n0. !n f. n0 < n /\ cbd_regular_at k u n f /\
                      cbd_support_off k {u} c f
                      ==> cbd_elliptic_only k f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`; `c:reg2_ad^2^2->bool`]
    CBDREG2_SPLIT_PROPER) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `f:reg2_ad^2^2->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(x:reg2_ad^2^2) z (q:A^2^2) a b.
      x IN group_carrier(general_linear_group(adele_ring k)) /\ ring_unit
        (adele_ring k) z /\
      q IN group_carrier(general_linear_group k) /\
      a IN ring_carrier k /\ b IN ring_carrier k /\
      ring_matrix_trace k q = ring_add k a b /\
      ring_matrix_det k q = ring_mul k a b
      ==> (f:reg2_ad^2^2->complex) (ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring k) (group_inv
        (general_linear_group(adele_ring k)) x) (ring_matrix_map (adele_map k)
        q)) (ring_matrix_mul (adele_ring k) (ring_matrix_scalar (adele_ring k)
        z) x)) = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`; `q:A^2^2`; `z:reg2_ad`]
      CBDREG2_CONJ_IN_GA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `cbd_regular_at (k:A ring) u n f` THEN
    REWRITE_TAC[cbd_regular_at] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul (adele_ring
       (k:A ring)) (group_inv (general_linear_group(adele_ring (k:A ring)))
       (x:reg2_ad^2^2)) (ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)))
       (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
       (adele_ring (k:A ring)) z) (x:reg2_ad^2^2)))`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `cbd_support_off (k:A ring) {u} c f` THEN
    REWRITE_TAC[cbd_support_off; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC
     `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul (adele_ring
       (k:A ring)) (group_inv (general_linear_group(adele_ring (k:A ring)))
       (x:reg2_ad^2^2)) (ring_matrix_map (adele_map (k:A ring)) (q:A^2^2)))
       (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
       (adele_ring (k:A ring)) z) (x:reg2_ad^2^2)))`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`n:num`; `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul
       (adele_ring (k:A ring)) (group_inv (general_linear_group(adele_ring
       (k:A ring))) (x:reg2_ad^2^2)) (ring_matrix_map (adele_map (k:A ring))
       (q:A^2^2))) (ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_scalar (adele_ring (k:A ring)) z) (x:reg2_ad^2^2)))`;
       `q:A^2^2`;
      `a:A`; `b:A`] o check (fun th ->
        is_forall(concl th) && free_in `n0:num` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:reg2_ad^2^2`; `z:reg2_ad`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_elliptic_only] THEN
  MAP_EVERY X_GEN_TAC [`x:reg2_ad^2^2`; `z:reg2_ad`] THEN STRIP_TAC THEN
  REWRITE_TAC[adelic_kernel_central_part; adelic_kernel_unipotent_part;
              adelic_kernel_hyperbolic_part; adelic_kernel_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  REPEAT CONJ_TAC THEN
  MATCH_MP_TAC(SMT[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]
   `!s (t:A^2^2->complex). s = {}
      ==> (if FINITE s then vsum s t else Cx(&0)) = Cx(&0)`) THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  X_GEN_TAC `m:A^2^2` THEN
  REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`] CBDREG2_NONELLIPTIC_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Conjugation by x t^-1 followed by a factor s that commutes with x and     *)
(* with t^-1.                                                                *)
(* ========================================================================= *)

let GROUP_CONJUGATE_MUL_COMMUTING = prove
 (`!(G:A group) x t m s.
      x IN group_carrier G /\ t IN group_carrier G /\
      m IN group_carrier G /\ s IN group_carrier G /\
      group_mul G s x = group_mul G x s /\
      group_mul G s (group_inv G t) = group_mul G (group_inv G t) s
      ==> group_mul G
            (group_mul G
              (group_mul G (group_inv G (group_mul G x (group_inv G t))) m)
              (group_mul G x (group_inv G t))) s =
          group_mul G
            (group_mul G t
              (group_mul G (group_mul G (group_inv G x) m)
                           (group_mul G s x)))
            (group_inv G t)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `group_mul G
      (group_mul G t (group_mul G (group_mul G (group_inv G x) m) (x:A)))
      (group_mul G (group_inv G t) s)` THEN
  CONJ_TAC THENL
   [GROUP_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && free_in `t:A` (concl th))) THEN
    GROUP_TAC]);;

(* ========================================================================= *)
(* The elliptic part of the kernel on the diagonal vanishes high in the      *)
(* cusp: the theorem of FLT/siegelsets.ml that above some height only        *)
(* upper triangular rational elements meet a compact set, for the compact    *)
(* set t0 c t0^-1; an upper triangular matrix is not elliptic.               *)
(* The inner antecedent begins with the conjunct that x is in GL2 of the     *)
(* adeles.                                                                   *)
(* ========================================================================= *)

let REG_COMPACT = prove
 (`!(k:A ring) f t0.
       number_field k /\
       continuous_map ((general_linear_topology (adele_ring k) (adele_topology
         k)),euclidean) f /\
       (?c. compact_in (general_linear_topology (adele_ring k) (adele_topology
         k)) c /\ !gx. ~(gx IN c) ==> f gx = Cx(&0)) /\
       t0 IN group_carrier(general_linear_group(adele_ring k))
       ==> ?t. !x z.
                 x IN group_carrier(general_linear_group(adele_ring k)) /\
                 (ring_matrix_mul (adele_ring k) x (group_inv
                   (general_linear_group(adele_ring k)) t0)) IN
                 adelic_level_zero k (ring_carrier(ring_of_integers k)) /\
                 t < arch_height k (ring_matrix_map FST (ring_matrix_mul
                   (adele_ring k) x (group_inv
                   (general_linear_group(adele_ring k)) t0))) /\
                 ring_unit (adele_ring k) z
                 ==> adelic_kernel_elliptic_part k f x (ring_matrix_mul
                   (adele_ring k) (ring_matrix_scalar (adele_ring k) z) x) =
                     Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` STF_HAAR_ADELE_GL2) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group(adele_ring k))
     ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
     ring))):(reg2_ad^2^2)topology)`
  ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  ABBREV_TAC
   `w = group_setmul (general_linear_group(adele_ring (k:A ring)))
          (group_setmul (general_linear_group(adele_ring k)) {t0:reg2_ad^2^2}
            c) {(group_inv (general_linear_group(adele_ring k)) t0)}` THEN
  SUBGOAL_THEN `compact_in (general_linear_topology (adele_ring (k:A ring))
    (adele_topology (k:A ring))) (w:reg2_ad^2^2->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
      ASM_REWRITE_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ASM_SIMP_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                   GROUP_INV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:reg2_ad^2^2->bool`]
    GLOBAL_POINTS_COMPACT_ARCH_HEIGHT_UPPER_TRIANGULAR_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:reg2_ad^2^2`; `z:reg2_ad`] THEN STRIP_TAC THEN
  REWRITE_TAC[adelic_kernel_elliptic_part; adelic_kernel_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC(SMT[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]
   `!s (t:A^2^2->complex). s = {}
      ==> (if FINITE s then vsum s t else Cx(&0)) = Cx(&0)`) THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A^2^2` THEN
  REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_mul
    (adele_ring (k:A ring)) (group_inv (general_linear_group(adele_ring (k:A
    ring))) (x:reg2_ad^2^2)) (ring_matrix_map (adele_map (k:A ring))
    (q:A^2^2))) (ring_matrix_mul (adele_ring (k:A ring)) (ring_matrix_scalar
    (adele_ring (k:A ring)) z) (x:reg2_ad^2^2))) IN c`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map (k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_map (adele_map (k:A ring)) q):reg2_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_scalar (adele_ring (k:A ring)) z):reg2_ad^2^2)
    IN group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring)))
     (ring_matrix_scalar (adele_ring k) z) (x:reg2_ad^2^2) =
    group_mul (general_linear_group(adele_ring k)) x (ring_matrix_scalar
      (adele_ring k) z) /\
    group_mul (general_linear_group(adele_ring k)) (ring_matrix_scalar
      (adele_ring k) z) (group_inv (general_linear_group(adele_ring k))
      (t0:reg2_ad^2^2)) =
    group_mul (general_linear_group(adele_ring k)) (group_inv
      (general_linear_group(adele_ring k)) t0) (ring_matrix_scalar (adele_ring
      k) z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
                 GROUP_INV];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(ring_matrix_mul (adele_ring (k:A ring)) (x:reg2_ad^2^2) (group_inv
     (general_linear_group(adele_ring k)) (t0:reg2_ad^2^2)))`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (x:reg2_ad^2^2) (group_inv
      (general_linear_group(adele_ring k)) (t0:reg2_ad^2^2)))`;
    `q:A^2^2`; `z:reg2_ad`] o check (fun th ->
      is_forall(concl th) && free_in `t:real` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[NOT_IMP] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[IN_GROUP_SETMUL; IN_SING] THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul (general_linear_group(adele_ring (k:A ring))) (t0:reg2_ad^2^2)
         (ring_matrix_mul (adele_ring k) (ring_matrix_mul (adele_ring k)
           (group_inv (general_linear_group(adele_ring k)) (x:reg2_ad^2^2))
           (ring_matrix_map (adele_map k) (q:A^2^2))) (ring_matrix_mul
           (adele_ring k) (ring_matrix_scalar (adele_ring k) z)
           (x:reg2_ad^2^2)))`;
      `(group_inv (general_linear_group(adele_ring (k:A ring)))
        (t0:reg2_ad^2^2))`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`t0:reg2_ad^2^2`; `(ring_matrix_mul (adele_ring (k:A ring))
         (ring_matrix_mul (adele_ring (k:A ring)) (group_inv
         (general_linear_group(adele_ring (k:A ring))) (x:reg2_ad^2^2))
         (ring_matrix_map (adele_map (k:A ring)) (q:A^2^2))) (ring_matrix_mul
         (adele_ring (k:A ring)) (ring_matrix_scalar (adele_ring (k:A ring))
         z) (x:reg2_ad^2^2)))`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC GROUP_CONJUGATE_MUL_COMMUTING THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  UNDISCH_TAC `(q:A^2^2) IN gl2_elliptic_cell k` THEN
  REWRITE_TAC[IN_GL2_ELLIPTIC_CELL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `p ==> (~p ==> F)`) THEN
  MAP_EVERY EXISTS_TAC [`(q:A^2^2)$1$1`; `(q:A^2^2)$2$2`] THEN
  SUBGOAL_THEN `ring_matrix k (q:A^2^2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH; RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL]);;

(* ========================================================================= *)
(* Supports of convolutions: the product of the two compact sets.            *)
(* ========================================================================= *)

(* Products keep the agreement off a set of primes.                          *)

let CBDREG2_AGREE_MUL = prove
 (`!(k:A ring) su (x:reg2_ad^2^2) x' y y'.
     x IN group_carrier(general_linear_group(adele_ring k)) /\ x' IN
       group_carrier(general_linear_group(adele_ring k)) /\ y IN
       group_carrier(general_linear_group(adele_ring k)) /\ y' IN
       group_carrier(general_linear_group(adele_ring k)) /\
     ((!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> FST(x$i$j) =
       FST(x'$i$j)) /\ (!p. ~(p IN su) ==> local_at k p x = local_at k p x'))
       /\ ((!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> FST(y$i$j) =
       FST(y'$i$j)) /\ (!p. ~(p IN su) ==> local_at k p y = local_at k p y'))
     ==> ((!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> FST((ring_matrix_mul
       (adele_ring k) x y)$i$j) = FST((ring_matrix_mul (adele_ring k) x'
       y')$i$j)) /\ (!p. ~(p IN su) ==> local_at k p (ring_matrix_mul
       (adele_ring k) x y) = local_at k p (ring_matrix_mul (adele_ring k) x'
       y')))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDREG2_FST_ENTRIES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`; `y:reg2_ad^2^2`]
    CBDREG2_GA_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `x':reg2_ad^2^2`; `y':reg2_ad^2^2`]
    CBDREG2_GA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism (adele_ring (k:A ring),infinite_adele_ring k) FST`
    ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
      `FST:reg2_ad->reg2_ia`; `x:reg2_ad^2^2`; `y:reg2_ad^2^2`]
     RING_MATRIX_MAP_MUL) THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
      `FST:reg2_ad->reg2_ia`; `x':reg2_ad^2^2`; `y':reg2_ad^2^2`]
     RING_MATRIX_MAP_MUL) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0
    (k:A ring)})` THENL
   [ASM_SIMP_TAC[CBDREG2_LOCAL_AT_MUL];
    MATCH_MP_TAC CBDREG2_LOCAL_AT_NONPRIME THEN ASM_REWRITE_TAC[]]);;

let REG_SUPPORT_CONV = prove
 (`!(k:A ring) su c1 c2.
     number_field k /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c1
       /\
     compact_in (general_linear_topology (adele_ring k) (adele_topology k)) c2
     ==> ?c. compact_in (general_linear_topology (adele_ring k)
       (adele_topology k)) c /\
             !f1 f2. cbd_support_off k su c1 f1 /\
                     cbd_support_off k su c2 f2
                     ==> cbd_support_off k su c (cbd_convolution k f1 f2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` STF_HAAR_ADELE_GL2) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group(adele_ring k))
     ((general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
     ring))):(reg2_ad^2^2)topology)`
  ASSUME_TAC THENL [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  EXISTS_TAC `group_setmul (general_linear_group(adele_ring (k:A ring)))
    (c1:reg2_ad^2^2->bool) c2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:reg2_ad^2^2. y IN c1 \/ y IN c2 ==> y IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
       ring))):(reg2_ad^2^2)topology`; `c1:reg2_ad^2^2->bool`]
     COMPACT_IN_SUBSET_TOPSPACE) THEN
    MP_TAC(ISPECL
     [`(general_linear_topology (adele_ring (k:A ring)) (adele_topology (k:A
       ring))):(reg2_ad^2^2)topology`; `c2:reg2_ad^2^2->bool`]
     COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`f1:reg2_ad^2^2->complex`; `f2:reg2_ad^2^2->complex`] THEN
  REWRITE_TAC[cbd_support_off] THEN STRIP_TAC THEN
  X_GEN_TAC `gx:reg2_ad^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f1:reg2_ad^2^2->complex`; `f2:reg2_ad^2^2->complex`;
    `gx:reg2_ad^2^2`] CBDREG2_CONVOLUTION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:reg2_ad^2^2` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:reg2_ad^2^2` o check (fun th ->
    is_forall(concl th) && free_in `f1:reg2_ad^2^2->complex` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:reg2_ad^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(ring_matrix_mul (adele_ring (k:A ring)) (group_inv
     (general_linear_group(adele_ring k)) (y:reg2_ad^2^2)) (gx:reg2_ad^2^2))` o
   check (fun th ->
    is_forall(concl th) && free_in `f2:reg2_ad^2^2->complex` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:reg2_ad^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y1:reg2_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\ (y2:reg2_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `gx:reg2_ad^2^2`; `y:reg2_ad^2^2`]
    CBDREG2_GA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `(ring_matrix_mul (adele_ring (k:A ring)) (y1:reg2_ad^2^2)
    (y2:reg2_ad^2^2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_GROUP_SETMUL] THEN
    MAP_EVERY EXISTS_TAC [`y1:reg2_ad^2^2`; `y2:reg2_ad^2^2`] THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `su:(A->bool)->bool`; `y:reg2_ad^2^2`; `y1:reg2_ad^2^2`;
    `(ring_matrix_mul (adele_ring (k:A ring)) (group_inv
      (general_linear_group(adele_ring k)) (y:reg2_ad^2^2)) (gx:reg2_ad^2^2))`;
    `y2:reg2_ad^2^2`] CBDREG2_AGREE_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The entries of the elements of a compact subset of GL_N and of their      *)
(* inverses lie in a compact set.                                            *)
(* ========================================================================= *)

let COMPACT_IN_GENERAL_LINEAR_IMP_ENTRIES = prove
 (`!(r:A ring) (top:A topology) (c:A^N^N->bool).
        topspace top = ring_carrier r /\
        compact_in (general_linear_topology r top) c
        ==> ?s. compact_in top s /\
                !x i j. x IN c /\
                        1 <= i /\ i <= dimindex(:N) /\
                        1 <= j /\ j <= dimindex(:N)
                        ==> x$i$j IN s /\ (ring_matrix_inv r x)$i$j IN s`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `UNIONS {IMAGE (\x:A^N^N. x$i$j) c UNION
            IMAGE (\x:A^N^N. (ring_matrix_inv r x:A^N^N)$i$j) c |
            i IN 1..dimindex(:N) /\ j IN 1..dimindex(:N)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_UNIONS THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN REWRITE_TAC[FINITE_NUMSEG];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_GSPEC; IN_NUMSEG] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `top:A topology`; `i:num`; `j:num`]
      CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC COMPACT_IN_UNION THEN CONJ_TAC THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `general_linear_topology r top:(A^N^N)topology` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM; IN_UNION; IN_IMAGE; IN_NUMSEG] THEN
    MESON_TAC[]]);;

(* ========================================================================= *)
(* The image of the integers of the completion at a nonzero prime in its     *)
(* field: open, compact, with 0 and 1.                                       *)
(* ========================================================================= *)

let CBDREG2_LOCAL_INTEGERS = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> topspace (adic_completion_field_topology (ring_of_integers k) p) =
       ring_carrier (fraction_ring(adic_completion_ring (ring_of_integers k)
       p)) /\
         open_in (adic_completion_field_topology (ring_of_integers k) p)
           (IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k)
           p) {a | ring_regular (adic_completion_ring (ring_of_integers k) p)
           a}) (ring_carrier (adic_completion_ring (ring_of_integers k) p))) /\
         compact_in (adic_completion_field_topology (ring_of_integers k) p)
           (IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k)
           p) {a | ring_regular (adic_completion_ring (ring_of_integers k) p)
           a}) (ring_carrier (adic_completion_ring (ring_of_integers k) p))) /\
         ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
           k) p) {a | ring_regular (adic_completion_ring (ring_of_integers k)
           p) a}) (ring_carrier (adic_completion_ring (ring_of_integers k) p))
           /\
         ring_1 (fraction_ring(adic_completion_ring (ring_of_integers k) p))
           IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
           k) p) {a | ring_regular (adic_completion_ring (ring_of_integers k)
           p) a}) (ring_carrier (adic_completion_ring (ring_of_integers k)
           p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDREG2_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers (k:A ring)) p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[topological_ring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism ((adic_completion_ring (ring_of_integers k)
    p),(fraction_ring(adic_completion_ring (ring_of_integers k) p)))
    (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) p)
    {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) p)
    a})`
  ASSUME_TAC THENL
   [CBDREG2_ASM "field_of_fractions" MP_TAC THEN
    REWRITE_TAC[field_of_fractions; ring_monomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_0 (adic_completion_ring (ring_of_integers (k:A ring)) p)`
     THEN REWRITE_TAC[RING_0] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0];
    EXISTS_TAC `ring_1 (adic_completion_ring (ring_of_integers (k:A ring)) p)`
      THEN REWRITE_TAC[RING_1] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1]]);;

(* ========================================================================= *)
(* The components of an adelic matrix at the primes of a finite set can be   *)
(* replaced by the identity: multiply by the embedded inverses of the        *)
(* components, one prime at a time.                                          *)
(* ========================================================================= *)

let CBDREG2_LOCAL_AT_EMBED = prove
 (`!(k:A ring) q p (m:reg2_lf^2^2).
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> local_at k p (finite_gl_embedding k (local_gl_embedding
       (ring_of_integers k) q m)) =
         if p = q then m else ring_matrix_1
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `q:A->bool`; `m:reg2_lf^2^2`; `p:A->bool`]
   LOCAL_GL_EMBEDDING_COMPONENT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `local_gl_embedding (ring_of_integers (k:A ring)) q
       (m:reg2_lf^2^2):reg2_fa^2^2`]
   FINITE_GL_EMBEDDING_COMPONENTS) THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM(CONJUNCT2 th)]) THEN
  REWRITE_TAC[local_at; ring_matrix_map] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2]);;

let CBDREG2_REPLACE_COMPONENTS = prove
 (`!(k:A ring).
     number_field k
     ==> !t. FINITE t
             ==> (!p. p IN t ==> prime_ideal (ring_of_integers k) p /\ ~(p =
               {ring_0 k}))
                 ==> !gx:reg2_ad^2^2.
                       gx IN group_carrier(general_linear_group(adele_ring k))
                       ==> ?g'. g' IN
                         group_carrier(general_linear_group(adele_ring k)) /\
                                ring_matrix_map FST g' =
                                ring_matrix_map FST gx /\
                                (!p. (prime_ideal (ring_of_integers k) p /\
                              ~(p = {ring_0 k})) /\ p IN t
                                     ==> local_at k p g' =
                                         ring_matrix_1
                              (fraction_ring(adic_completion_ring
                              (ring_of_integers k) p))) /\
                                (!p. (prime_ideal (ring_of_integers k) p /\
                              ~(p = {ring_0 k})) /\ ~(p IN t)
                                     ==> local_at k p g' = local_at k p gx)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN X_GEN_TAC `gx:reg2_ad^2^2` THEN
    DISCH_TAC THEN EXISTS_TAC `gx:reg2_ad^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q:A->bool`; `t:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `gx:reg2_ad^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `gx:reg2_ad^2^2` o check (fun th ->
    is_forall(concl th) && cbdreg2_has "local_at" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:reg2_ad^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `g1:reg2_ad^2^2`]
    CBDREG2_LOCAL_AT_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) q))) (local_at k q (g1:reg2_ad^2^2)) IN
    group_carrier(general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers k) q)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:A->bool`;
    `group_inv (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) q))) (local_at k q (g1:reg2_ad^2^2))`]
   ADELICGL2_FGE_LGE_GL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring (k:A ring),infinite_adele_ring k) FST`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
      (ring_matrix_map FST (g1:reg2_ad^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_IMP_RING_MATRIX THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `(ring_matrix_mul (adele_ring (k:A ring)) (g1:reg2_ad^2^2)
     (finite_gl_embedding k (local_gl_embedding (ring_of_integers k) q
     (group_inv (general_linear_group (fraction_ring(adic_completion_ring
     (ring_of_integers k) q))) (local_at k q g1)))))` THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A
     ring)})
        ==> local_at k p
              (ring_matrix_mul (adele_ring k) (g1:reg2_ad^2^2)
                (finite_gl_embedding k (local_gl_embedding (ring_of_integers
                k) q (group_inv (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) q)))
                (local_at k q g1))))) =
            if p = q then ring_matrix_1 (fraction_ring(adic_completion_ring
              (ring_of_integers k) p)) else local_at k p g1`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:A->bool`; `g1:reg2_ad^2^2`;
      `(finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
        (k:A ring)) q (group_inv (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) q)))
                            (local_at k q (g1:reg2_ad^2^2)))))`]
     CBDREG2_LOCAL_AT_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `q:A->bool`; `p:A->bool`;
      `group_inv (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) q))) (local_at k q (g1:reg2_ad^2^2))`]
     CBDREG2_LOCAL_AT_EMBED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `p:A->bool = q` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP));
                  GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL_RINV THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_IMP_RING_MATRIX THEN
      ASM_SIMP_TAC[CBDREG2_LOCAL_AT_GL]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `g1:reg2_ad^2^2`;
      `(finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
        (k:A ring)) q (group_inv (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) q)))
                            (local_at k q (g1:reg2_ad^2^2)))))`]
     CBDREG2_GA_GROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ring_matrix_map FST (gx:reg2_ad^2^2)`)) THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
      `FST:reg2_ad->reg2_ia`; `g1:reg2_ad^2^2`;
      `(finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
        (k:A ring)) q (group_inv (general_linear_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) q)))
                            (local_at k q (g1:reg2_ad^2^2)))))`]
     RING_MATRIX_MAP_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_RID THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COND_ID] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:A->bool` THEN REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

let RING_MATRIX_INV_1 = prove
 (`!r:A ring. ring_matrix_inv r (ring_matrix_1 r:A^N^N) = ring_matrix_1 r`,
  GEN_TAC THEN
  MP_TAC(ISPEC `general_linear_group (r:A ring):(A^N^N)group`
    GROUP_INV_ID) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

(* ========================================================================= *)
(* Entries at the points where a compactly supported function on GL_N does   *)
(* not vanish; the archimedean factor and the components of a unit           *)
(* factorization; the integral matrices at a prime.                          *)
(* ========================================================================= *)

let CBDREG2_SUPPORT_ENTRIES = prove
 (`!(r:A ring) (top:A topology) (fn:A^N^N->complex).
     topspace top = ring_carrier r /\
     (?c. compact_in (general_linear_topology r top) c /\
          !x. x IN topspace(general_linear_topology r top) /\ ~(x IN c)
              ==> fn x = Cx(&0))
     ==> ?s. compact_in top s /\
             !m i j. m IN group_carrier(general_linear_group r) /\
                     ~(fn m = Cx(&0)) /\
                     1 <= i /\ i <= dimindex(:N) /\
                     1 <= j /\ j <= dimindex(:N)
                     ==> m$i$j IN s /\ (ring_matrix_inv r m)$i$j IN s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `top:A topology`; `c:A^N^N->bool`]
    COMPACT_IN_GENERAL_LINEAR_IMP_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`m:A^N^N`; `i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A^N^N` o check (fun th ->
    is_forall(concl th) && cbdreg2_has "Cx" (concl th))) THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

let CBDREG2_ARCH_SUPPORT_ENTRIES = prove
 (`!(k:A ring) fa.
     is_arch_test_factor k fa
     ==> ?sa. compact_in (infinite_adele_topology k) sa /\
              !m i j. m IN group_carrier
                             (general_linear_group(infinite_adele_ring k)) /\
                      ~(fa m = Cx(&0)) /\
                      1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> m$i$j IN sa /\
                          (ring_matrix_inv (infinite_adele_ring k) m)$i$j
                          IN sa`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_test_factor; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`; `infinite_adele_topology (k:A ring)`;
    `fa:reg2_ia^2^2->complex`] CBDREG2_SUPPORT_ENTRIES) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  MESON_TAC[TOPOLOGICAL_RING_INFINITE_ADELE_RING; topological_ring]);;

let CBDREG2_LOCAL_SUPPORT_ENTRIES = prove
 (`!(k:A ring) p fv.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
       /\ is_local_test_fn k p fv
     ==> ?e. compact_in (adic_completion_field_topology (ring_of_integers k)
       p) e /\
             !m i j. m IN group_carrier(general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
               /\ ~(fv m = Cx(&0)) /\
                     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                     ==> m$i$j IN e /\
                         (ring_matrix_inv (fraction_ring(adic_completion_ring
                           (ring_of_integers k) p)) m)$i$j IN e`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_local_test_fn; LET_DEF; LET_END_DEF] THEN BETA_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))`;
     `(adic_completion_field_topology (ring_of_integers (k:A ring)) p)`;
     `fv:reg2_lf^2^2->complex`]
   CBDREG2_SUPPORT_ENTRIES) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDREG2_LOCAL_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CBDREG2_LOCAL_INTEGRAL_ENTRIES = prove
 (`!(k:A ring) p m i j.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
       /\
     m IN local_integral_set k p /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
     ==> m$i$j IN (IMAGE (ring_fractionate (adic_completion_ring
       (ring_of_integers k) p) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) p) a}) (ring_carrier (adic_completion_ring
       (ring_of_integers k) p))) /\
         (ring_matrix_inv (fraction_ring(adic_completion_ring
           (ring_of_integers k) p)) m)$i$j IN (IMAGE (ring_fractionate
           (adic_completion_ring (ring_of_integers k) p) {a | ring_regular
           (adic_completion_ring (ring_of_integers k) p) a}) (ring_carrier
           (adic_completion_ring (ring_of_integers k) p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] CBDREG2_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism ((adic_completion_ring (ring_of_integers k)
    p),(fraction_ring(adic_completion_ring (ring_of_integers k) p)))
    (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) p)
    {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) p)
    a})`
  ASSUME_TAC THENL
   [CBDREG2_ASM "field_of_fractions" MP_TAC THEN
    REWRITE_TAC[field_of_fractions; ring_monomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CBDREG2_ASM "local_integral_set"
   (MP_TAC o REWRITE_RULE[LOCAL_INTEGRAL_SET_EQ_IMAGE; IN_IMAGE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num->A->bool)^2^2`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_inv (adic_completion_ring (ring_of_integers (k:A ring)) p)
     (a:(num->A->bool)^2^2) IN
    group_carrier(general_linear_group (adic_completion_ring (ring_of_integers
      k) p))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))`;
     `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) p)
     {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) p)
     a})`;
    `a:(num->A->bool)^2^2`] RING_MATRIX_MAP_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!b:(num->A->bool)^2^2.
       b IN group_carrier(general_linear_group (adic_completion_ring
         (ring_of_integers (k:A ring)) p))
       ==> (ring_matrix_map (ring_fractionate (adic_completion_ring
         (ring_of_integers k) p) {a | ring_regular (adic_completion_ring
         (ring_of_integers k) p) a}) b:reg2_lf^2^2)$i$j IN (IMAGE
         (ring_fractionate (adic_completion_ring (ring_of_integers k) p) {a |
         ring_regular (adic_completion_ring (ring_of_integers k) p) a})
         (ring_carrier (adic_completion_ring (ring_of_integers k) p)))`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `b:(num->A->bool)^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  MP_TAC(ISPECL [`(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `b:(num->A->bool)^2^2`]
    GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  ASM_REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The box: the matrices of GL2 of the adeles whose entries, and those of    *)
(* the inverse, have archimedean part in sa and component at p in w p. It is *)
(* compact when sa and the w p are compact and w p lies in the integers for  *)
(* almost all p (COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN and the compact sets   *)
(* of a restricted product).                                                 *)
(* ========================================================================= *)

let CBDREG2_BOX_COMPACT = prove
 (`!(k:A ring) sa w.
     number_field k /\
     compact_in (infinite_adele_topology k) sa /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) ==>
       compact_in (adic_completion_field_topology (ring_of_integers k) p) (w
       p)) /\
     FINITE {p | (prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
       ~(w p SUBSET (IMAGE (ring_fractionate (adic_completion_ring
       (ring_of_integers k) p) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) p) a}) (ring_carrier (adic_completion_ring
       (ring_of_integers k) p))))}
     ==> compact_in (general_linear_topology (adele_ring k) (adele_topology
       k)) {m:reg2_ad^2^2 | m IN group_carrier(general_linear_group(adele_ring
       k)) /\ !i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
       ==> m$i$j IN (sa CROSS cartesian_product {p | prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})} w) /\ (ring_matrix_inv
       (adele_ring k) m)$i$j IN (sa CROSS cartesian_product {p | prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})} w)}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING;
               HAUSDORFF_SPACE_ADELE_TOPOLOGY] THEN
  REWRITE_TAC[adele_topology; COMPACT_IN_CROSS] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[finite_adele_topology; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CBDREG2_LOCAL_INTEGERS]);;

let CBDREG2_BOX_ENTRY = prove
 (`!(k:A ring) sa w (y:reg2_ad^2^2) i j.
     y IN group_carrier(general_linear_group(adele_ring k)) /\ 1 <= i /\ i <=
       2 /\ 1 <= j /\ j <= 2 /\
     (ring_matrix_map FST y)$i$j IN sa /\
     (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) ==>
       (local_at k p y)$i$j IN w p)
     ==> y$i$j IN (sa CROSS cartesian_product {p | prime_ideal
       (ring_of_integers k) p /\ ~(p = {ring_0 k})} w)`,
  let lemma = prove
   (`!(k:A ring) sa w (a:reg2_ad).
       a IN ring_carrier(adele_ring k) /\ FST a IN sa /\
       (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) ==> SND a
         p IN w p)
       ==> a IN (sa CROSS cartesian_product {p | prime_ideal (ring_of_integers
         k) p /\ ~(p = {ring_0 k})} w)`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
                IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; RING_OF_INTEGERS] THEN SIMP_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC lemma THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(y:reg2_ad^2^2) IN
     group_carrier(general_linear_group(adele_ring k))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix;
                DIMINDEX_2] THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      not(is_forall(concl th)) &&
      cbdreg2_has "ring_matrix_map" (concl th))) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2];
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[local_at] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2]]);;

let CBDREG2_BOX_MEMBER = prove
 (`!(k:A ring) sa w (x:reg2_ad^2^2).
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> (ring_matrix_map FST x)$i$j IN sa /\
                (ring_matrix_inv (infinite_adele_ring k)
                   (ring_matrix_map FST x))$i$j IN sa) /\
     (!p i j. (prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\ 1
       <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> (local_at k p x)$i$j IN w p /\
                  (ring_matrix_inv (fraction_ring(adic_completion_ring
                    (ring_of_integers k) p)) (local_at k p x))$i$j IN w p)
     ==> x IN {m:reg2_ad^2^2 | m IN
       group_carrier(general_linear_group(adele_ring k)) /\ !i j. 1 <= i /\ i
       <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2) ==> m$i$j IN (sa CROSS
       cartesian_product {p | prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0 k})} w) /\ (ring_matrix_inv (adele_ring k) m)$i$j IN (sa CROSS
       cartesian_product {p | prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0 k})} w)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; DIMINDEX_2] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring (k:A ring),infinite_adele_ring k) FST`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:reg2_ad^2^2`; `x:reg2_ad^2^2`]
    CBDREG2_GA_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] o
    CONJUNCT1 o CONJUNCT2) THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC CBDREG2_BOX_ENTRY THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `infinite_adele_ring (k:A ring)`;
      `FST:reg2_ad->reg2_ia`; `x:reg2_ad^2^2`] RING_MATRIX_MAP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)]
                   CBDREG2_LOCAL_AT_INV]]);;

(* ========================================================================= *)
(* The local entries of the matrix g1 obtained from gx by replacing the      *)
(* components at the primes of su by the identity, when gx is integral       *)
(* outside s and the components fs' p do not vanish at it for p in s, and    *)
(* fs' p = fs p for p in s outside su: they lie in the sets e p (entries at  *)
(* the points where fs p does not vanish) for p in s outside su, and in the  *)
(* integers elsewhere.                                                       *)
(* ========================================================================= *)

let CBDREG2_REPLACED_LOCAL_ENTRIES = prove
 (`!(k:A ring) s su (fs:(A->bool)->reg2_lf^2^2->complex) fs' e
    (gx:reg2_ad^2^2) g1.
     number_field k /\ gx IN group_carrier(general_linear_group(adele_ring k))
       /\ g1 IN group_carrier(general_linear_group(adele_ring k)) /\
     (!p. p IN s
          ==> !m i j. m IN group_carrier(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
            ~(fs p m = Cx(&0)) /\
                      1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> m$i$j IN e p /\
                          (ring_matrix_inv (fraction_ring(adic_completion_ring
                            (ring_of_integers k) p)) m)$i$j IN e p) /\
     (!q. q IN s /\ ~(q IN su) ==> fs' q = fs q) /\
     (!p. (prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\ ~(p IN
       s)
          ==> local_at k p gx IN local_integral_set k p) /\
     (!p. p IN s ==> ~(fs' p (local_at k p gx) = Cx(&0))) /\
     (!p. (prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\ p IN su
          ==> local_at k p g1 = ring_matrix_1
            (fraction_ring(adic_completion_ring (ring_of_integers k) p))) /\
     (!p. (prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\ ~(p IN
       su) ==> local_at k p g1 = local_at k p gx)
     ==> !p i j. (prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (local_at k p g1)$i$j IN
                     (if p IN s /\ ~(p IN su) then e p else (IMAGE
                       (ring_fractionate (adic_completion_ring
                       (ring_of_integers k) p) {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) p) a})
                       (ring_carrier (adic_completion_ring (ring_of_integers
                       k) p)))) /\
                     (ring_matrix_inv (fraction_ring(adic_completion_ring
                       (ring_of_integers k) p)) (local_at k p g1))$i$j IN
                     (if p IN s /\ ~(p IN su) then e p else (IMAGE
                       (ring_fractionate (adic_completion_ring
                       (ring_of_integers k) p) {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) p) a})
                       (ring_carrier (adic_completion_ring (ring_of_integers
                       k) p))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `i:num`; `j:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:A->bool) IN su` THENL
   [ASM_SIMP_TAC[RING_MATRIX_INV_1] THEN
    ASM_SIMP_TAC[ring_matrix_1; LAMBDA_BETA; DIMINDEX_2] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[CBDREG2_LOCAL_INTEGERS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `(p:A->bool) IN s` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MATCH_MP_TAC CBDREG2_LOCAL_INTEGRAL_ENTRIES THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `~((fs:(A->bool)->reg2_lf^2^2->complex) p
        (local_at k p (gx:reg2_ad^2^2)) = Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      free_in `fs':(A->bool)->reg2_lf^2^2->complex` (concl th) &&
      not(free_in `fs:(A->bool)->reg2_lf^2^2->complex` (concl th)))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
      is_forall(concl th) &&
      free_in `fs':(A->bool)->reg2_lf^2^2->complex` (concl th) &&
      free_in `fs:(A->bool)->reg2_lf^2^2->complex` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool` o check (fun th ->
    is_forall(concl th) &&
    free_in `e:(A->bool)->reg2_lf->bool` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`local_at (k:A ring) p (gx:reg2_ad^2^2)`; `i:num`; `j:num`]) THEN
  ASM_SIMP_TAC[CBDREG2_LOCAL_AT_GL]);;

(* ========================================================================= *)
(* REG_SUPPORT_OFF: a compact set that supports, off su, every pure tensor   *)
(* with the same archimedean factor and the same components at the primes of *)
(* s outside su. The set is the box of the entries of the support of the     *)
(* archimedean factor, of the supports of the components at the primes of s  *)
(* outside su, and of the integers at all other primes; a point where the    *)
(* tensor does not vanish is moved into it by replacing its components at    *)
(* the primes of su by the identity.                                         *)
(* ========================================================================= *)

let REG_SUPPORT_OFF = prove
 (`!(k:A ring) su s f fa fb fs.
     number_field k /\ FINITE s /\
     (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
       /\
     su SUBSET s /\
     is_unit_factorization k s f fa fb fs
     ==> ?c. compact_in (general_linear_topology (adele_ring k)
       (adele_topology k)) c /\
             !f' fb' fs'.
                (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring
                  k))) ==> f' gx = Cx(&0)) /\
                is_unit_factorization k s f' fa fb' fs' /\
                (!q. q IN s /\ ~(q IN su) ==> fs' q = fs q)
                ==> cbd_support_off k su c f'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (su:(A->bool)->bool) /\ (!p. p IN su ==> prime_ideal
     (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [is_unit_factorization] th) in
    ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 2 l)) THEN
  MP_TAC(ISPECL [`k:A ring`; `fa:reg2_ia^2^2->complex`]
    CBDREG2_ARCH_SUPPORT_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sa:reg2_ia->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?e:(A->bool)->reg2_lf->bool.
       !p. p IN s
           ==> compact_in (adic_completion_field_topology (ring_of_integers
             (k:A ring)) p) (e p) /\
               !m i j. m IN group_carrier(general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
                 /\
                       ~((fs:(A->bool)->reg2_lf^2^2->complex) p m =
                         Cx(&0)) /\
                       1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                       ==> m$i$j IN e p /\
                           (ring_matrix_inv
                             (fraction_ring(adic_completion_ring
                             (ring_of_integers k) p)) m)$i$j IN e p`
  (X_CHOOSE_TAC `e:(A->bool)->reg2_lf->bool`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `p:A->bool`;
      `(fs:(A->bool)->reg2_lf^2^2->complex) p`]
     CBDREG2_LOCAL_SUPPORT_ENTRIES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w:(A->bool)->reg2_lf->bool.
       !p. w p = if p IN s /\ ~(p IN su) then e p else (IMAGE
         (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
         p) {a | ring_regular (adic_completion_ring (ring_of_integers (k:A
         ring)) p) a}) (ring_carrier (adic_completion_ring (ring_of_integers
         (k:A ring)) p)))`
  (X_CHOOSE_TAC `w:(A->bool)->reg2_lf->bool`) THENL
   [EXISTS_TAC
     `\p:A->bool. if p IN s /\ ~(p IN su)
                  then (e:(A->bool)->reg2_lf->bool) p
                  else (IMAGE (ring_fractionate (adic_completion_ring
                    (ring_of_integers (k:A ring)) p) {a | ring_regular
                    (adic_completion_ring (ring_of_integers (k:A ring)) p) a})
                    (ring_carrier (adic_completion_ring (ring_of_integers (k:A
                    ring)) p)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{m:reg2_ad^2^2 | m IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\ !i j. 1 <= i
    /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2) ==> m$i$j IN (sa CROSS
    cartesian_product {p | prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p
    = {ring_0 (k:A ring)})} w) /\ (ring_matrix_inv (adele_ring (k:A ring))
    m)$i$j IN (sa CROSS cartesian_product {p | prime_ideal (ring_of_integers
    (k:A ring)) p /\ ~(p = {ring_0 (k:A ring)})} w)}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CBDREG2_BOX_COMPACT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[CBDREG2_LOCAL_INTEGERS];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC I [SUBSET] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
      ASM_CASES_TAC `(p:A->bool) IN s` THEN ASM_REWRITE_TAC[SUBSET_REFL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`f':reg2_ad^2^2->complex`; `fb':reg2_fa^2^2->complex`;
    `fs':(A->bool)->reg2_lf^2^2->complex`] THEN
  STRIP_TAC THEN REWRITE_TAC[cbd_support_off] THEN
  X_GEN_TAC `gx:reg2_ad^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(gx:reg2_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `f':reg2_ad^2^2->complex`;
    `fa:reg2_ia^2^2->complex`; `fb':reg2_fa^2^2->complex`;
    `fs':(A->bool)->reg2_lf^2^2->complex`; `gx:reg2_ad^2^2`]
   CBDREG2_UNIT_FACT_NONZERO) THEN
  ASM_REWRITE_TAC[GSYM ring_matrix_map] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` CBDREG2_REPLACE_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `su:(A->bool)->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `gx:reg2_ad^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:reg2_ad^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring (k:A ring),infinite_adele_ring k) FST`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map FST (gx:reg2_ad^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `adele_ring (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `g1:reg2_ad^2^2` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CBDREG2_BOX_MEMBER THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`ring_matrix_map FST (gx:reg2_ad^2^2):reg2_ia^2^2`; `i:num`;
        `j:num`] o check (fun th ->
          is_forall(concl th) && free_in `sa:reg2_ia->bool` (concl th))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CBDREG2_REPLACED_LOCAL_ENTRIES THEN
      MAP_EVERY EXISTS_TAC
       [`fs:(A->bool)->reg2_lf^2^2->complex`;
        `fs':(A->bool)->reg2_lf^2^2->complex`; `gx:reg2_ad^2^2`] THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[CBDREG2_FST_ENTRIES] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p =
      {ring_0 (k:A ring)})` THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC CBDREG2_LOCAL_AT_NONPRIME THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* The twisted statements. The action of a generator sg of the Galois group  *)
(* of a cyclic extension l of k on GL2 of the adeles of l: a group           *)
(* homomorphism whose power of exponent the degree is the identity (the      *)
(* iterates: after D1_SIGMA_ADELIC_ACT_ITER).                                *)
(* ========================================================================= *)

let CBDREG2_SIGMA_ADELIC_ACT_FUN = prove
 (`!(l:B ring) sg.
     sigma_adelic_act l sg =
     (ring_matrix_map (adele_transport (l,l) sg):reg2_bd^2^2->reg2_bd^2^2)`,
  REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]);;

let CBDREG2_GALOIS_ITER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
     sg IN group_carrier(galois_group (k,l) h)
     ==> !i. ITER i sg IN group_carrier(galois_group (k,l) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER_POINTLESS] THENL
   [MP_TAC(ISPEC `galois_group (k:A ring,l:B ring) (h:A->B)` GROUP_ID) THEN
    REWRITE_TAC[el 1 (CONJUNCTS GALOIS_GROUP)];
    MP_TAC(ISPECL
     [`galois_group (k:A ring,l:B ring) (h:A->B)`; `sg:B->B`;
      `ITER i (sg:B->B)`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)]]);;

let CBDREG2_SIGMA_ITER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h)
     ==> !i (y:reg2_bd^2^2).
            y IN group_carrier(general_linear_group(adele_ring l))
            ==> ITER i (sigma_adelic_act l sg) y =
                sigma_adelic_act l (ITER i sg) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_automorphism l (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ring_automorphism l (ITER i (sg:B->B))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC GALOIS_GROUP_RING_AUTOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN
    ASM_SIMP_TAC[CBDREG2_GALOIS_ITER];
    ALL_TAC] THEN
  INDUCT_TAC THEN X_GEN_TAC `y:reg2_bd^2^2` THEN DISCH_TAC THENL
   [REWRITE_TAC[ITER; ITER_POINTLESS] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SIGMA_ADELIC_ACT_ONE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ITER] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ITER_POINTLESS] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC SIGMA_ADELIC_ACT_MUL THEN ASM_REWRITE_TAC[]);;

let CBDREG2_CYCLIC_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
     cbd_cyclic_extension (k,l) h sg
     ==> finite_extension (k,l) h /\
         ring_automorphism l sg /\
         ring_homomorphism (l,l) sg /\
         ITER (extension_degree (k,l) h) sg = I /\
         ring_homomorphism (adele_ring l,adele_ring l)
           (adele_transport (l,l) sg) /\
         group_homomorphism ((general_linear_group(adele_ring
           l)):(reg2_bd^2^2)group,(general_linear_group(adele_ring l)))
           (sigma_adelic_act l sg) /\
         (!y:reg2_bd^2^2. y IN group_carrier(general_linear_group(adele_ring
           l)) ==> sigma_adelic_act l sg y IN
           group_carrier(general_linear_group(adele_ring l))) /\
         (!y:reg2_bd^2^2.
              y IN group_carrier(general_linear_group(adele_ring l))
              ==> ITER (extension_degree (k,l) h) (sigma_adelic_act l sg) y =
                  y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN `finite_extension (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism l (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (l,l) (sg:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `sg:B->B`]
    GALOIS_GROUP_ITER_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (adele_ring l,adele_ring l)
      (adele_transport (l:B ring,l) sg)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `sg:B->B`;
      `ring_matrix_1 (adele_ring (l:B ring)):reg2_bd^2^2`]
     SIGMA_ADELIC_ACT_DET) THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_1] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism ((general_linear_group(adele_ring
     l)):(reg2_bd^2^2)group,(general_linear_group(adele_ring l)))
      (sigma_adelic_act (l:B ring) sg)`
  ASSUME_TAC THENL
   [REWRITE_TAC[CBDREG2_SIGMA_ADELIC_ACT_FUN] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  X_GEN_TAC `y:reg2_bd^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_SIGMA_ITER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`extension_degree (k:A ring,l:B ring) h`; `y:reg2_bd^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SIGMA_ADELIC_ACT_ONE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* A conjugate x^-1 (s n) x with s commuting with n and with p, written with *)
(* q = p^-1 n p; the product of the iterates of a unit under a ring          *)
(* endomorphism is a unit.                                                   *)
(* ========================================================================= *)

let GROUP_CONJUGATE_CENTRAL_FACTOR = prove
 (`!(G:A group) x p n s q.
      x IN group_carrier G /\ p IN group_carrier G /\
      n IN group_carrier G /\ s IN group_carrier G /\
      group_mul G s p = group_mul G p s /\
      group_mul G s n = group_mul G n s /\
      group_mul G (group_mul G (group_inv G p) n) p = q
      ==> group_mul G (group_mul G (group_inv G x) (group_mul G s n)) x =
          group_mul G
            (group_mul G (group_inv G (group_mul G (group_inv G p) x)) q)
            (group_mul G s (group_mul G (group_inv G p) x))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `q:A`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && free_in `n:A` (concl th))) THEN
  TRANS_TAC EQ_TRANS
   `group_mul G (group_mul G (group_inv G x) n)
      (group_mul G (group_mul G s p) (group_mul G (group_inv G p) (x:A)))` THEN
  CONJ_TAC THENL
   [GROUP_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN GROUP_TAC]);;

let RING_UNIT_PRODUCT_ITER = prove
 (`!(r:A ring) f a m.
      ring_homomorphism (r,r) f /\ ring_unit r a
      ==> ring_unit r (ring_product r {i | i < m} (\i. ITER i f a))`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RING_UNIT_PRODUCT; FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `i:num` THEN DISCH_THEN(K ALL_TAC) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
  ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]);;

(* ========================================================================= *)
(* The equation of CBDREG2_TWISTED_TERM_NORM below (its last step, as a      *)
(* tactic: the variables are those of that theorem).                         *)
(* ========================================================================= *)

let CBDREG2_TWISTED_TERM_NORM_TAC : tactic =
  FIRST_ASSUM(MP_TAC o SPECL
   [`(ring_matrix_scalar (adele_ring (l:B ring)) z):reg2_bd^2^2`;
     `x:reg2_bd^2^2`] o last o CONJUNCTS o
   GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring l))
      ((ring_matrix_scalar (adele_ring (l:B ring)) (adele_transport (l,l) sg
        z)):reg2_bd^2^2)
      (ring_matrix_map (adele_map l) (d:B^2^2)) =
    group_mul (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map
      l) d) (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_mul (adele_ring l)
     (group_inv (general_linear_group(adele_ring l)) (x:reg2_bd^2^2))
     (ring_matrix_map (adele_map l) (d:B^2^2))) (ring_matrix_mul (adele_ring
     l) (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))
     (sigma_adelic_act l sg x))) =
    (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring l) (group_inv
      (general_linear_group(adele_ring l)) x) (ring_matrix_mul (adele_ring l)
      (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))
      (ring_matrix_map (adele_map l) d))) (sigma_adelic_act l sg x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && cbdreg2_has "group_mul" (concl th))) THEN
    GROUP_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(general_linear_group(adele_ring l)):(reg2_bd^2^2)group`;
     `sigma_adelic_act (l:B ring) sg`;
    `extension_degree (k:A ring,l:B ring) h`; `x:reg2_bd^2^2`;
    `(ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_scalar (adele_ring
      l) (adele_transport (l,l) sg z)) (ring_matrix_map (adele_map l)
      (d:B^2^2)))`]
   SIGMA_NORM_POW_TWISTED_CONJUGATE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CBDREG2_GA_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `adele_transport (l:B ring,l) sg`;
    `extension_degree (k:A ring,l:B ring) h`;
    `adele_transport (l:B ring,l) sg (z:reg2_bd)`;
    `(ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)):reg2_bd^2^2`]
   SIGMA_NORM_POW_SCALAR_MUL) THEN
  ASM_REWRITE_TAC[GSYM CBDREG2_SIGMA_ADELIC_ACT_FUN] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (l:B ring):(B^2^2)group`;
    `(general_linear_group(adele_ring l)):(reg2_bd^2^2)group`;
    `ring_matrix_map (adele_map (l:B ring)):B^2^2->reg2_bd^2^2`;
    `ring_matrix_map (sg:B->B):B^2^2->B^2^2`;
    `sigma_adelic_act (l:B ring) sg`;
    `extension_degree (k:A ring,l:B ring) h`; `d:B^2^2`]
   SIGMA_NORM_POW_HOM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SIGMA_ADELIC_ACT_GLOBAL_POINTS THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(ACCEPT_TAC o SYM)];;

(* ========================================================================= *)
(* The twisted norm (of length the degree) of the term x^-1 d sg(z x) of the *)
(* twisted kernel: x^-1 (z' N(d)) x, with a unit z' and the twisted norm     *)
(* N(d) of d in GL2(l).                                                      *)
(* ========================================================================= *)

let CBDREG2_TWISTED_TERM_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (x:reg2_bd^2^2) z (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
       (adele_ring l) z /\
     d IN group_carrier(general_linear_group l)
     ==> ?z'. ring_unit (adele_ring l) z' /\
              sigma_norm_pow (general_linear_group(adele_ring l))
                (sigma_adelic_act l sg)
                (extension_degree (k,l) h)
                (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring
                  l) (group_inv (general_linear_group(adele_ring l)) x)
                  (ring_matrix_map (adele_map l) d)) (sigma_adelic_act l sg
                  (ring_matrix_mul (adele_ring l) (ring_matrix_scalar
                  (adele_ring l) z) x))) =
              (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring l)
                (group_inv (general_linear_group(adele_ring l)) x)
                (ring_matrix_mul (adele_ring l) (ring_matrix_scalar
                (adele_ring l) z') (ring_matrix_map (adele_map l)
                (sigma_norm_pow (general_linear_group l)
                                   (ring_matrix_map sg)
                                   (extension_degree (k,l) h) d)))) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  SUBGOAL_THEN `ring_homomorphism(l,adele_ring l) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_map (adele_map (l:B ring)) d):reg2_bd^2^2) IN
    group_carrier(general_linear_group(adele_ring l))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_scalar (adele_ring (l:B ring)) z):reg2_bd^2^2)
    IN group_carrier(general_linear_group(adele_ring l))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (adele_transport (l:B ring,l) sg z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((ring_matrix_scalar (adele_ring (l:B ring)) (adele_transport (l,l) sg
     z)):reg2_bd^2^2) IN group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_adelic_act (l:B ring) sg ((ring_matrix_scalar (adele_ring l)
     z):reg2_bd^2^2) =
    (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[sigma_adelic_act] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_adelic_act (l:B ring) sg (x:reg2_bd^2^2) IN
     group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_product (adele_ring (l:B ring))
      {i | i < extension_degree (k:A ring,l) h}
      (\i. ITER i (adele_transport (l,l) sg)
             (adele_transport (l,l) sg (z:reg2_bd)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_PRODUCT_ITER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CBDREG2_TWISTED_TERM_NORM_TAC);;

(* ========================================================================= *)
(* With a norm representative c of d (p^-1 N(d) p = h(c)): the twisted norm  *)
(* of x^-1 d sg(z x) is x'^-1 h(c) (z' x') with x' = p^-1 x.                 *)
(* ========================================================================= *)

let CBDREG2_NORM_CONJ_FORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (x:reg2_bd^2^2) z (d:B^2^2) (c:A^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
       (adele_ring l) z /\
     d IN group_carrier(general_linear_group l) /\
     is_norm_rep (k,l) h sg c d
     ==> ?x' z'. x' IN group_carrier(general_linear_group(adele_ring l)) /\
       ring_unit (adele_ring l) z' /\
                 (sigma_norm_pow (general_linear_group(adele_ring l))
                   (sigma_adelic_act l sg) (extension_degree (k,l) h))
                   (ring_matrix_mul (adele_ring l) (ring_matrix_mul
                     (adele_ring l) (group_inv
                     (general_linear_group(adele_ring l)) x) (ring_matrix_map
                     (adele_map l) d)) (sigma_adelic_act l sg (ring_matrix_mul
                     (adele_ring l) (ring_matrix_scalar (adele_ring l) z) x)))
                     =
                 (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring
                   l) (group_inv (general_linear_group(adele_ring l)) x')
                   (ring_matrix_map (adele_map l) (ring_matrix_map h c)))
                   (ring_matrix_mul (adele_ring l) (ring_matrix_scalar
                   (adele_ring l) z') x'))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_norm_rep] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `p:B^2^2` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `x:reg2_bd^2^2`;
    `z:reg2_bd`; `d:B^2^2`] CBDREG2_TWISTED_TERM_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:reg2_bd`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  SUBGOAL_THEN `ring_homomorphism(l,adele_ring l) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sigma_norm_pow (general_linear_group (l:B ring)) (ring_matrix_map sg)
     (extension_degree ((k:A ring),(l:B ring)) (h:A->B)) (d:B^2^2)) IN
    group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      ORBN_CYCLIC_SETUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((ring_matrix_map (adele_map (l:B ring)) (p:B^2^2)):reg2_bd^2^2) IN
     group_carrier(general_linear_group(adele_ring l)) /\
    ((ring_matrix_map (adele_map l) (sigma_norm_pow (general_linear_group l)
      (ring_matrix_map sg) (extension_degree ((k:A ring),l) (h:A->B))
      (d:B^2^2))):reg2_bd^2^2) IN
      group_carrier(general_linear_group(adele_ring l)) /\
    ((ring_matrix_scalar (adele_ring l) zt):reg2_bd^2^2) IN
      group_carrier(general_linear_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring l)) ((ring_matrix_scalar
     (adele_ring (l:B ring)) zt):reg2_bd^2^2) (ring_matrix_map (adele_map l)
     (p:B^2^2)) =
    group_mul (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map
      l) p) (ring_matrix_scalar (adele_ring l) zt) /\
    group_mul (general_linear_group(adele_ring l)) ((ring_matrix_scalar
      (adele_ring l) zt):reg2_bd^2^2)
      (ring_matrix_map (adele_map l) (sigma_norm_pow (general_linear_group l)
        (ring_matrix_map sg) (extension_degree ((k:A ring),l) (h:A->B))
        (d:B^2^2))) =
    group_mul (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map
      l) (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
      (extension_degree (k,l) h) d)) (ring_matrix_scalar (adele_ring l) zt)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring l))
      (group_mul (general_linear_group(adele_ring l)) (group_inv
        (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map (l:B
        ring)) (p:B^2^2)))
         (ring_matrix_map (adele_map l) (sigma_norm_pow (general_linear_group
           l) (ring_matrix_map sg) (extension_degree ((k:A ring),l) (h:A->B))
           (d:B^2^2))))
      (ring_matrix_map (adele_map l) p) =
    ((ring_matrix_map (adele_map l) (ring_matrix_map h
      (c:A^2^2))):reg2_bd^2^2)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ring_matrix_map (h:A->B) (c:A^2^2):B^2^2`)) THEN
    REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `adele_ring (l:B ring)`; `adele_map (l:B ring)`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(fun th ->
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; el 2 (CONJUNCTS th);
                   el 3 (CONJUNCTS th)]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_matrix_mul (adele_ring (l:B ring)) (group_inv
     (general_linear_group(adele_ring l)) (ring_matrix_map (adele_map l)
     (p:B^2^2))) (x:reg2_bd^2^2))`;
    `zt:reg2_bd`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `x:reg2_bd^2^2`; `(ring_matrix_map (adele_map (l:B ring))
       (p:B^2^2)):reg2_bd^2^2`]
     CBDREG2_GA_GROUP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  MATCH_MP_TAC GROUP_CONJUGATE_CENTRAL_FACTOR THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Double cosets of the Iwahori group under products and under the action of *)
(* sg (LS_TRANSPORT_LOCAL_GROUP and LS_TRANSPORT_REGULAR_IWAHORI of          *)
(* FLT/cbd_split_transport.ml): if the component of y1 at IMAGE sg q         *)
(* lies in the double coset of exponent a and the component of y2 at q in    *)
(* the one of exponent b, the component of y1 sg(y2) at IMAGE sg q lies in   *)
(* the one of exponent a + b.                                                *)
(* ========================================================================= *)

let CBDREG2_DC_MUL = prove
 (`!(k:A ring) u a b x y.
     number_field k /\ prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k})
       /\ x IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
       (right_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) u))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers k) u) (ring_fractionate
       (adic_completion_ring (ring_of_integers k) u) {a | ring_regular
       (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers k) u)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers k) u) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) u) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers k) u) wq)) a) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers k)
       u) (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1))
       /\ y IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
       (right_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) u))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers k) u) (ring_fractionate
       (adic_completion_ring (ring_of_integers k) u) {a | ring_regular
       (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers k) u)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers k) u) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) u) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers k) u) wq)) b) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers k)
       u) (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1))
     ==> ring_matrix_mul (fraction_ring(adic_completion_ring (ring_of_integers
       k) u)) x y IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))
       (right_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) u))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers k) u) (ring_fractionate
       (adic_completion_ring (ring_of_integers k) u) {a | ring_regular
       (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers k) u)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers k) u) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) u) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers k) u) wq)) (a + b)) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) u))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers k) u)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers k)
       u) (ring_fractionate (adic_completion_ring (ring_of_integers k) u) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) u) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) u) wq) 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `u:A->bool`] CBDREG2_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(adic_completion_ring (ring_of_integers (k:A ring)) u)`;
     `(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) u))`;
     `(ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) u)
     {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) u)
     a})`;
    `(@wq. ring_irreducible (adic_completion_ring (ring_of_integers (k:A
      ring)) u) wq)`; `a:num`; `b:num`]
   GL2_IWAHORI_DOUBLE_COSET_DIAG_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [IN_GROUP_SETMUL] THEN
  MAP_EVERY EXISTS_TAC [`x:reg2_lf^2^2`; `y:reg2_lf^2^2`] THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

let CBDREG2_LOCAL_AT_ID = prove
 (`!(k:A ring) p.
     number_field k /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> local_at k p (group_id (general_linear_group(adele_ring
       k)):reg2_ad^2^2) IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) p)))
       (right_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) p))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers k) p) (ring_fractionate
       (adic_completion_ring (ring_of_integers k) p) {a | ring_regular
       (adic_completion_ring (ring_of_integers k) p) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) p) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers k) p)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers k) p) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) p) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers k) p) wq)) 0) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) p))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers k) p)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers k)
       p) (ring_fractionate (adic_completion_ring (ring_of_integers k) p) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) p) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers k) p) wq) 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `local_at k p (group_id (general_linear_group(adele_ring (k:A
     ring))):reg2_ad^2^2) =
    group_id (general_linear_group (fraction_ring(adic_completion_ring
      (ring_of_integers k) p)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP);
                CBDREG2_LOCAL_AT_MAP] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    MATCH_MP_TAC CBDREG2_EVAL_HOM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CBDREG2_REGULAR_IWAHORI_NONZERO] THEN
  ASM_SIMP_TAC[CBDREG2_REGULAR_IWAHORI_ZERO] THEN
  MATCH_MP_TAC IN_SUBGROUP_ID THEN REWRITE_TAC[cbd_iwahori] THEN
  MATCH_MP_TAC LOCAL_CONGRUENCE_SUBGROUP_0 THEN
  REWRITE_TAC[RING_HOMOMORPHISM_FRACTION_RING]);;

let CBDREG2_TRANSPORT_DC_STEP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q a b (y1:reg2_bd^2^2) y2.
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers l) q /\
       ~(q = {ring_0 l}) /\
     y1 IN group_carrier(general_linear_group(adele_ring l)) /\ y2 IN
       group_carrier(general_linear_group(adele_ring l)) /\
     local_at l (IMAGE sg q) y1 IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE sg
       q)))) (right_coset (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE sg
       q)))) (local_congruence_subgroup_0 (adic_completion_ring
       (ring_of_integers l) (IMAGE sg q)) (ring_fractionate
       (adic_completion_ring (ring_of_integers l) (IMAGE sg q)) {a |
       ring_regular (adic_completion_ring (ring_of_integers l) (IMAGE sg q))
       a}) (@wq. ring_irreducible (adic_completion_ring (ring_of_integers l)
       (IMAGE sg q)) wq) 1) (ring_mat2 (ring_pow
       (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE sg q)))
       ((ring_fractionate (adic_completion_ring (ring_of_integers l) (IMAGE sg
       q)) {a | ring_regular (adic_completion_ring (ring_of_integers l) (IMAGE
       sg q)) a}) (@wq. ring_irreducible (adic_completion_ring
       (ring_of_integers l) (IMAGE sg q)) wq)) a) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE sg
       q)))) (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers l)
       (IMAGE sg q)))) (ring_1 (fraction_ring(adic_completion_ring
       (ring_of_integers l) (IMAGE sg q)))))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers l) (IMAGE sg q))
       (ring_fractionate (adic_completion_ring (ring_of_integers l) (IMAGE sg
       q)) {a | ring_regular (adic_completion_ring (ring_of_integers l) (IMAGE
       sg q)) a}) (@wq. ring_irreducible (adic_completion_ring
       (ring_of_integers l) (IMAGE sg q)) wq) 1)) /\
     local_at l q y2 IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers l) q)))
       (right_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers l) q))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers l) q) (ring_fractionate
       (adic_completion_ring (ring_of_integers l) q) {a | ring_regular
       (adic_completion_ring (ring_of_integers l) q) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers l) q) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers l) q)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers l) q) {a | ring_regular (adic_completion_ring
       (ring_of_integers l) q) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers l) q) wq)) b) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers l) q))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers l) q))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers l) q)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers l)
       q) (ring_fractionate (adic_completion_ring (ring_of_integers l) q) {a |
       ring_regular (adic_completion_ring (ring_of_integers l) q) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers l) q) wq) 1))
     ==> local_at l (IMAGE sg q) (ring_matrix_mul (adele_ring l) y1
       (sigma_adelic_act l sg y2)) IN
         (group_setmul (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE sg
           q)))) (right_coset (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE sg
           q)))) (local_congruence_subgroup_0 (adic_completion_ring
           (ring_of_integers l) (IMAGE sg q)) (ring_fractionate
           (adic_completion_ring (ring_of_integers l) (IMAGE sg q)) {a |
           ring_regular (adic_completion_ring (ring_of_integers l) (IMAGE sg
           q)) a}) (@wq. ring_irreducible (adic_completion_ring
           (ring_of_integers l) (IMAGE sg q)) wq) 1) (ring_mat2 (ring_pow
           (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE sg
           q))) ((ring_fractionate (adic_completion_ring (ring_of_integers l)
           (IMAGE sg q)) {a | ring_regular (adic_completion_ring
           (ring_of_integers l) (IMAGE sg q)) a}) (@wq. ring_irreducible
           (adic_completion_ring (ring_of_integers l) (IMAGE sg q)) wq)) (a +
           b)) (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
           l) (IMAGE sg q)))) (ring_0 (fraction_ring(adic_completion_ring
           (ring_of_integers l) (IMAGE sg q)))) (ring_1
           (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE sg
           q)))))) (local_congruence_subgroup_0 (adic_completion_ring
           (ring_of_integers l) (IMAGE sg q)) (ring_fractionate
           (adic_completion_ring (ring_of_integers l) (IMAGE sg q)) {a |
           ring_regular (adic_completion_ring (ring_of_integers l) (IMAGE sg
           q)) a}) (@wq. ring_irreducible (adic_completion_ring
           (ring_of_integers l) (IMAGE sg q)) wq) 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
   LS_TRANSPORT_LOCAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))) THEN
    ASSUME_TAC(last(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  MP_TAC(ISPECL
   [`l:B ring`; `IMAGE (sg:B->B) q`; `y1:reg2_bd^2^2`;
    `sigma_adelic_act (l:B ring) sg (y2:reg2_bd^2^2)`]
   CBDREG2_LOCAL_AT_MUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC CBDREG2_DC_MUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM CBDREG2_REGULAR_IWAHORI_NONZERO] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`; `b:num`;
    `local_at (l:B ring) q (y2:reg2_bd^2^2)`]
   LS_TRANSPORT_REGULAR_IWAHORI) THEN
  ASM_SIMP_TAC[CBDREG2_LOCAL_AT_GL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[CBDREG2_REGULAR_IWAHORI_NONZERO]);;

(* ========================================================================= *)
(* The primes above u in cyclic order, when there are as many as the degree  *)
(* (PRIME_FIBRE_GALOIS_CYCLE of FLT/splitfibre.ml): they are the images      *)
(* of w0 under the iterates of sg, each for exactly one exponent below the   *)
(* degree.                                                                   *)
(* ========================================================================= *)

let CBDREG2_FIBRE_CYCLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg u w0.
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     w0 IN prime_fibre (k,l) h u
     ==> (!i. IMAGE (ITER i sg) w0 IN prime_fibre (k,l) h u) /\
         (!w. w IN prime_fibre (k,l) h u
              ==> (prime_ideal (ring_of_integers l) w /\ ~(w = {ring_0 l})) /\
                IMAGE sg w IN prime_fibre (k,l) h u) /\
         (!w. w IN prime_fibre (k,l) h u
              ==> ?i. i < extension_degree (k,l) h /\
                      w = IMAGE (ITER i sg) w0) /\
         (!i. i < extension_degree (k,l) h /\ IMAGE (ITER i sg) w0 = w0
              ==> i = 0) /\
         IMAGE (ITER (extension_degree (k,l) h) sg) w0 = w0 /\
         0 < extension_degree (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  SUBGOAL_THEN `0 < extension_degree (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(?w:B->bool. prime_fibre (k:A ring,l:B ring) h u = {w})`
  ASSUME_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `w:B->bool` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (cbdreg2_has "HAS_SIZE" o concl)) THEN
    REWRITE_TAC[HAS_SIZE; CARD_SING; FINITE_SING] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `w0:B->bool`]
   PRIME_FIBRE_GALOIS_CYCLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:B->bool. w IN prime_fibre (k:A ring,l:B ring) h u ==> prime_ideal
     (ring_of_integers l) w /\ ~(w = {ring_0 l})`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`; `w:B->bool`]
     PRIME_FIBRE_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN REPEAT CONJ_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_POINTLESS; IMAGE_I; IMAGE_o] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) && cbdreg2_has "?!" (concl th))) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN SIMP_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w0:B->bool` o check (fun th ->
      is_forall(concl th) && cbdreg2_has "?!" (concl th))) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `0`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_I]]);;

(* ========================================================================= *)
(* The components of the partial twisted norms gx sg(gx) .. (j factors) at   *)
(* the primes sg^i(w0), i below the degree m1 + 1, when the component of gx  *)
(* at w0 lies in the double coset of exponent n and its components at the    *)
(* other primes of the cycle in the Iwahori groups: the double coset of      *)
(* exponent n for i < j, the Iwahori group otherwise.                        *)
(* ========================================================================= *)

let CBDREG2_NORM_CYCLE_INDUCT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (w0:B->bool) n m1 (gx:reg2_bd^2^2).
     cbd_cyclic_extension (k,l) h sg /\ gx IN
       group_carrier(general_linear_group(adele_ring l)) /\
     (!i. prime_ideal (ring_of_integers l) (IMAGE (ITER i sg) w0) /\ ~((IMAGE
       (ITER i sg) w0) = {ring_0 l})) /\
     IMAGE sg (IMAGE (ITER m1 sg) w0) = w0 /\
     (!i. i < SUC m1
          ==> local_at l (IMAGE (ITER i sg) w0) gx IN
              (group_setmul (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers l)
                (IMAGE (ITER i sg) w0)))) (right_coset (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers l)
                (IMAGE (ITER i sg) w0)))) (local_congruence_subgroup_0
                (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
                w0)) (ring_fractionate (adic_completion_ring (ring_of_integers
                l) (IMAGE (ITER i sg) w0)) {a | ring_regular
                (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
                w0)) a}) (@wq. ring_irreducible (adic_completion_ring
                (ring_of_integers l) (IMAGE (ITER i sg) w0)) wq) 1) (ring_mat2
                (ring_pow (fraction_ring(adic_completion_ring
                (ring_of_integers l) (IMAGE (ITER i sg) w0)))
                ((ring_fractionate (adic_completion_ring (ring_of_integers l)
                (IMAGE (ITER i sg) w0)) {a | ring_regular
                (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
                w0)) a}) (@wq. ring_irreducible (adic_completion_ring
                (ring_of_integers l) (IMAGE (ITER i sg) w0)) wq)) (if i = 0
                then n else 0)) (ring_0 (fraction_ring(adic_completion_ring
                (ring_of_integers l) (IMAGE (ITER i sg) w0)))) (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers l)
                (IMAGE (ITER i sg) w0)))) (ring_1
                (fraction_ring(adic_completion_ring (ring_of_integers l)
                (IMAGE (ITER i sg) w0)))))) (local_congruence_subgroup_0
                (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
                w0)) (ring_fractionate (adic_completion_ring (ring_of_integers
                l) (IMAGE (ITER i sg) w0)) {a | ring_regular
                (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
                w0)) a}) (@wq. ring_irreducible (adic_completion_ring
                (ring_of_integers l) (IMAGE (ITER i sg) w0)) wq) 1)))
     ==> !j. j <= SUC m1
             ==> !i. i < SUC m1
                     ==> local_at l (IMAGE (ITER i sg) w0)
                           (sigma_norm_pow (general_linear_group(adele_ring
                             l)) (sigma_adelic_act l sg)
                              j gx) IN
                         (group_setmul (general_linear_group
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0))))
                           (right_coset (general_linear_group
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0))))
                           (local_congruence_subgroup_0 (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0))
                           (ring_fractionate (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) {a |
                           ring_regular (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) a})
                           (@wq. ring_irreducible (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) wq) 1)
                           (ring_mat2 (ring_pow
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)))
                           ((ring_fractionate (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) {a |
                           ring_regular (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) a})
                           (@wq. ring_irreducible (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) wq))
                           (if i < j then n else 0)) (ring_0
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0))))
                           (ring_0 (fraction_ring(adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0))))
                           (ring_1 (fraction_ring(adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0))))))
                           (local_congruence_subgroup_0 (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0))
                           (ring_fractionate (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) {a |
                           ring_regular (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) a})
                           (@wq. ring_irreducible (adic_completion_ring
                           (ring_of_integers l) (IMAGE (ITER i sg) w0)) wq)
                           1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  SUBGOAL_THEN
   `!j. sigma_norm_pow (general_linear_group(adele_ring l)) (sigma_adelic_act
     (l:B ring) sg) j
          (gx:reg2_bd^2^2) IN group_carrier(general_linear_group(adele_ring
            l))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[sigma_norm_pow; LT; LE_0] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC CBDREG2_LOCAL_AT_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[sigma_norm_pow; el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  INDUCT_TAC THENL [ALL_TAC; POP_ASSUM(K ALL_TAC)] THEN DISCH_TAC THENL
   [REWRITE_TAC[ITER_POINTLESS; IMAGE_I; LT_0] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `IMAGE (ITER m1 (sg:B->B)) (w0:B->bool)`; `n:num`; `0`;
      `gx:reg2_bd^2^2`;
      `sigma_norm_pow (general_linear_group(adele_ring l)) (sigma_adelic_act
        (l:B ring) sg) j
         (gx:reg2_bd^2^2)`]
     CBDREG2_TRANSPORT_DC_STEP) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
        is_forall(concl th) && cbdreg2_has "local_at" (concl th) &&
        not(cbdreg2_has "sigma_norm_pow" (concl th)))) THEN
      REWRITE_TAC[LT_0; ITER_POINTLESS; IMAGE_I];
      FIRST_X_ASSUM(MP_TAC o SPEC `m1:num` o check (fun th ->
        is_forall(concl th) && cbdreg2_has "local_at" (concl th) &&
        cbdreg2_has "sigma_norm_pow" (concl th))) THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(m1:num < j)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]];
    REWRITE_TAC[ITER_POINTLESS; IMAGE_o; LT_SUC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `IMAGE (ITER i (sg:B->B)) (w0:B->bool)`; `0`;
      `if (i:num) < j then (n:num) else 0`; `gx:reg2_bd^2^2`;
      `sigma_norm_pow (general_linear_group(adele_ring l)) (sigma_adelic_act
        (l:B ring) sg) j
         (gx:reg2_bd^2^2)`]
     CBDREG2_TRANSPORT_DC_STEP) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `SUC i` o check (fun th ->
        is_forall(concl th) && cbdreg2_has "local_at" (concl th) &&
        not(cbdreg2_has "sigma_norm_pow" (concl th)))) THEN
      ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_o; NOT_SUC];
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) && cbdreg2_has "local_at" (concl th) &&
        cbdreg2_has "sigma_norm_pow" (concl th))) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]]);;

(* ========================================================================= *)
(* The components of the twisted norm at the primes above u: if the          *)
(* component of gx at w0 lies in the double coset of exponent n and its      *)
(* components at the other primes above u in the Iwahori groups, then all    *)
(* components of the twisted norm of gx at the primes above u lie in the     *)
(* double cosets of exponent n.                                              *)
(* ========================================================================= *)

let CBDREG2_NORM_COMPONENTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg u w0 n (gx:reg2_bd^2^2).
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     w0 IN prime_fibre (k,l) h u /\
     gx IN group_carrier(general_linear_group(adele_ring l)) /\
     local_at l w0 gx IN (group_setmul (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers l) w0)))
       (right_coset (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers l) w0))) (local_congruence_subgroup_0
       (adic_completion_ring (ring_of_integers l) w0) (ring_fractionate
       (adic_completion_ring (ring_of_integers l) w0) {a | ring_regular
       (adic_completion_ring (ring_of_integers l) w0) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers l) w0) wq) 1)
       (ring_mat2 (ring_pow (fraction_ring(adic_completion_ring
       (ring_of_integers l) w0)) ((ring_fractionate (adic_completion_ring
       (ring_of_integers l) w0) {a | ring_regular (adic_completion_ring
       (ring_of_integers l) w0) a}) (@wq. ring_irreducible
       (adic_completion_ring (ring_of_integers l) w0) wq)) n) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers l) w0))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers l) w0))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers l) w0)))))
       (local_congruence_subgroup_0 (adic_completion_ring (ring_of_integers l)
       w0) (ring_fractionate (adic_completion_ring (ring_of_integers l) w0) {a
       | ring_regular (adic_completion_ring (ring_of_integers l) w0) a}) (@wq.
       ring_irreducible (adic_completion_ring (ring_of_integers l) w0) wq) 1))
       /\
     (!w. w IN prime_fibre (k,l) h u /\ ~(w = w0)
          ==> local_at l w gx IN cbd_iwahori l w)
     ==> !w. w IN prime_fibre (k,l) h u
             ==> local_at l w ((sigma_norm_pow
               (general_linear_group(adele_ring l)) (sigma_adelic_act l sg)
               (extension_degree (k,l) h)) gx) IN (group_setmul
               (general_linear_group (fraction_ring(adic_completion_ring
               (ring_of_integers l) w))) (right_coset (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) w)))
               (local_congruence_subgroup_0 (adic_completion_ring
               (ring_of_integers l) w) (ring_fractionate (adic_completion_ring
               (ring_of_integers l) w) {a | ring_regular (adic_completion_ring
               (ring_of_integers l) w) a}) (@wq. ring_irreducible
               (adic_completion_ring (ring_of_integers l) w) wq) 1) (ring_mat2
               (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers
               l) w)) ((ring_fractionate (adic_completion_ring
               (ring_of_integers l) w) {a | ring_regular (adic_completion_ring
               (ring_of_integers l) w) a}) (@wq. ring_irreducible
               (adic_completion_ring (ring_of_integers l) w) wq)) n) (ring_0
               (fraction_ring(adic_completion_ring (ring_of_integers l) w)))
               (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
               l) w))) (ring_1 (fraction_ring(adic_completion_ring
               (ring_of_integers l) w))))) (local_congruence_subgroup_0
               (adic_completion_ring (ring_of_integers l) w) (ring_fractionate
               (adic_completion_ring (ring_of_integers l) w) {a | ring_regular
               (adic_completion_ring (ring_of_integers l) w) a}) (@wq.
               ring_irreducible (adic_completion_ring (ring_of_integers l) w)
               wq) 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `w0:B->bool`]
   CBDREG2_FIBRE_CYCLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  SUBGOAL_THEN `!i. prime_ideal (ring_of_integers (l:B ring)) (IMAGE (ITER i
    (sg:B->B)) w0) /\ ~((IMAGE (ITER i (sg:B->B)) w0) = {ring_0 (l:B ring)})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < extension_degree (k:A ring,l:B ring) h
        ==> local_at l (IMAGE (ITER i sg) w0) (gx:reg2_bd^2^2) IN
            (group_setmul (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE
              (ITER i sg) w0)))) (right_coset (general_linear_group
              (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE
              (ITER i sg) w0)))) (local_congruence_subgroup_0
              (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
              w0)) (ring_fractionate (adic_completion_ring (ring_of_integers
              l) (IMAGE (ITER i sg) w0)) {a | ring_regular
              (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
              w0)) a}) (@wq. ring_irreducible (adic_completion_ring
              (ring_of_integers l) (IMAGE (ITER i sg) w0)) wq) 1) (ring_mat2
              (ring_pow (fraction_ring(adic_completion_ring (ring_of_integers
              l) (IMAGE (ITER i sg) w0))) ((ring_fractionate
              (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
              w0)) {a | ring_regular (adic_completion_ring (ring_of_integers
              l) (IMAGE (ITER i sg) w0)) a}) (@wq. ring_irreducible
              (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
              w0)) wq)) (if i = 0 then n else 0)) (ring_0
              (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE
              (ITER i sg) w0)))) (ring_0 (fraction_ring(adic_completion_ring
              (ring_of_integers l) (IMAGE (ITER i sg) w0)))) (ring_1
              (fraction_ring(adic_completion_ring (ring_of_integers l) (IMAGE
              (ITER i sg) w0)))))) (local_congruence_subgroup_0
              (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
              w0)) (ring_fractionate (adic_completion_ring (ring_of_integers
              l) (IMAGE (ITER i sg) w0)) {a | ring_regular
              (adic_completion_ring (ring_of_integers l) (IMAGE (ITER i sg)
              w0)) a}) (@wq. ring_irreducible (adic_completion_ring
              (ring_of_integers l) (IMAGE (ITER i sg) w0)) wq) 1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i = 0` THENL
     [ASM_REWRITE_TAC[ITER_POINTLESS; IMAGE_I]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM CBDREG2_REGULAR_IWAHORI_NONZERO] THEN
    ASM_SIMP_TAC[CBDREG2_REGULAR_IWAHORI_ZERO] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `extension_degree (k:A ring,l:B ring) h` num_CASES) THEN
  ASM_CASES_TAC `extension_degree (k:A ring,l:B ring) h = 0` THENL
   [UNDISCH_TAC `0 < extension_degree (k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[LT_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `IMAGE sg (IMAGE (ITER m1 (sg:B->B)) w0) = (w0:B->bool)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `w0:B->bool`)) THEN
    REWRITE_TAC[ITER_POINTLESS; IMAGE_o];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `w0:B->bool`; `n:num`;
    `m1:num`; `gx:reg2_bd^2^2`] CBDREG2_NORM_CYCLE_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `SUC m1`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
    is_forall(concl th) && cbdreg2_has "?" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) && cbdreg2_has "sigma_norm_pow" (concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The action of sg and the twisted norms keep the agreement of two adelic   *)
(* matrices off the primes above u (every nonzero prime of l is the image    *)
(* under sg of a nonzero prime, and the primes above u are stable); the      *)
(* twisted norms are continuous.                                             *)
(* ========================================================================= *)

let CBDREG2_PRIME_PREDECESSOR = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg p.
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers l) p /\
       ~(p = {ring_0 l})
     ==> ?q. (prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})) /\
       IMAGE sg q = p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. prime_ideal (ring_of_integers (l:B ring)) (IMAGE (ITER i
    (sg:B->B)) p) /\ ~((IMAGE (ITER i (sg:B->B)) p) = {ring_0 (l:B ring)})`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_POINTLESS; IMAGE_I; IMAGE_o] THENL
     [ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
        `IMAGE (ITER i (sg:B->B)) (p:B->bool)`]
       LS_TRANSPORT_LOCAL_GROUP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2 o el 4 o CONJUNCTS o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `extension_degree (k:A ring,l:B ring) h` num_CASES) THEN
  ASM_CASES_TAC `extension_degree (k:A ring,l:B ring) h = 0` THENL
   [UNDISCH_TAC `2 <= extension_degree (k:A ring,l:B ring) h` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC) THEN
  EXISTS_TAC `IMAGE (ITER m1 (sg:B->B)) (p:B->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM IMAGE_o; GSYM(CONJUNCT2 ITER_POINTLESS)] THEN
  ASM_REWRITE_TAC[IMAGE_I]);;

let CBDREG2_AGREE_SIGMA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg u w0 (x:reg2_bd^2^2) x'.
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     w0 IN prime_fibre (k,l) h u /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\ x' IN
       group_carrier(general_linear_group(adele_ring l)) /\
     ((!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> FST(x$i$j) =
       FST(x'$i$j)) /\ (!p. ~(p IN (prime_fibre (k,l) h u)) ==> local_at l p x
       = local_at l p x'))
     ==> ((!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==>
       FST((sigma_adelic_act l sg x)$i$j) = FST((sigma_adelic_act l sg
       x')$i$j)) /\ (!p. ~(p IN (prime_fibre (k,l) h u)) ==> local_at l p
       (sigma_adelic_act l sg x) = local_at l p (sigma_adelic_act l sg x')))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDREG2_FST_ENTRIES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `w0:B->bool`]
   CBDREG2_FIBRE_CYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!y:reg2_bd^2^2.
        ring_matrix_map FST (sigma_adelic_act (l:B ring) sg y) =
        ring_matrix_map (infinite_adele_transport (l,l) sg)
          (ring_matrix_map FST y)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; sigma_adelic_act; LAMBDA_BETA;
             adele_transport; FST];
    ALL_TAC] THEN
  X_GEN_TAC `p:B->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers (l:B ring)) p /\ ~(p = {ring_0
    (l:B ring)})` THENL
   [ALL_TAC;
    MATCH_MP_TAC CBDREG2_LOCAL_AT_NONPRIME THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:B->bool`]
    CBDREG2_PRIME_PREDECESSOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->bool`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`]
    LS_TRANSPORT_LOCAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[last(CONJUNCTS th)]) THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
  ASM_SMT_TAC[]);;

let CBDREG2_AGREE_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg u w0 (x:reg2_bd^2^2) x'.
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     w0 IN prime_fibre (k,l) h u /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\ x' IN
       group_carrier(general_linear_group(adele_ring l)) /\
     ((!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> FST(x$i$j) =
       FST(x'$i$j)) /\ (!p. ~(p IN (prime_fibre (k,l) h u)) ==> local_at l p x
       = local_at l p x'))
     ==> !m. ((!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==>
       FST((sigma_norm_pow (general_linear_group(adele_ring l))
       (sigma_adelic_act l sg) m x)$i$j) = FST((sigma_norm_pow
       (general_linear_group(adele_ring l)) (sigma_adelic_act l sg) m
       x')$i$j)) /\ (!p. ~(p IN (prime_fibre (k,l) h u)) ==> local_at l p
       (sigma_norm_pow (general_linear_group(adele_ring l)) (sigma_adelic_act
       l sg) m x) = local_at l p (sigma_norm_pow
       (general_linear_group(adele_ring l)) (sigma_adelic_act l sg) m x')))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. sigma_norm_pow (general_linear_group(adele_ring l)) (sigma_adelic_act
     (l:B ring) sg) j
          (x:reg2_bd^2^2) IN group_carrier(general_linear_group(adele_ring l))
            /\
        sigma_norm_pow (general_linear_group(adele_ring l)) (sigma_adelic_act
          l sg) j
          (x':reg2_bd^2^2) IN group_carrier(general_linear_group(adele_ring
            l)) /\
        sigma_adelic_act l sg
          (sigma_norm_pow (general_linear_group(adele_ring l))
            (sigma_adelic_act l sg) j x) IN
            group_carrier(general_linear_group(adele_ring l)) /\
        sigma_adelic_act l sg
          (sigma_norm_pow (general_linear_group(adele_ring l))
            (sigma_adelic_act l sg) j x') IN
            group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MATCH_MP_TAC(TAUT
     `(a /\ b) /\ (a /\ b ==> c /\ d) ==> a /\ b /\ c /\ d`) THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[sigma_norm_pow]; ALL_TAC] THEN
  REWRITE_TAC[sigma_norm_pow; el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MATCH_MP_TAC CBDREG2_AGREE_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CBDREG2_AGREE_SIGMA THEN
  EXISTS_TAC `w0:B->bool` THEN ASM_REWRITE_TAC[]);;

let CBDREG2_NORM_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg.
     cbd_cyclic_extension (k,l) h sg
     ==> !j. continuous_map ((general_linear_topology (adele_ring l)
       (adele_topology l)),(general_linear_topology (adele_ring l)
       (adele_topology l)))
               (sigma_norm_pow (general_linear_group(adele_ring l))
                 (sigma_adelic_act l sg) j
                :reg2_bd^2^2->reg2_bd^2^2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  MP_TAC(ISPEC `l:B ring` STF_HAAR_ADELE_GL2) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group(adele_ring l))
     ((general_linear_topology (adele_ring (l:B ring)) (adele_topology (l:B
     ring))):(reg2_bd^2^2)topology)`
  ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [SUBGOAL_THEN
     `sigma_norm_pow (general_linear_group(adele_ring l)) (sigma_adelic_act
       (l:B ring) sg) 0 =
      \x:reg2_bd^2^2. group_id (general_linear_group(adele_ring l))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; sigma_norm_pow]; ALL_TAC] THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group(adele_ring l)) (sigma_adelic_act (l:B
     ring) sg) (SUC j) =
    \x:reg2_bd^2^2.
       group_mul (general_linear_group(adele_ring l)) x
         ((sigma_adelic_act l sg o
           sigma_norm_pow (general_linear_group(adele_ring l))
             (sigma_adelic_act l sg) j) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; sigma_norm_pow; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; ETA_AX] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `(general_linear_topology (adele_ring (l:B ring)) (adele_topology
    (l:B ring))):(reg2_bd^2^2)topology` THEN
  ASM_SIMP_TAC[CONTINUOUS_SIGMA_ADELIC_ACT]);;

(* ========================================================================= *)
(* An element of l fixed by sg has the same valuation at all the primes      *)
(* above u (FINITE_ADELE_VALUATION_GALOIS_TRANSPORT and the transport of     *)
(* principal adeles).                                                        *)
(* ========================================================================= *)

let CBDREG2_VALUATION_SIGMA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg q b.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     (prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})) /\ (prime_ideal
       (ring_of_integers l) (IMAGE sg q) /\ ~((IMAGE sg q) = {ring_0 l})) /\
     b IN ring_carrier l /\ ~(b = ring_0 l) /\ sg b = b
     ==> (dedekind_valuation (ring_of_integers l,l) I (IMAGE sg q) b) =
       (dedekind_valuation (ring_of_integers l,l) I q b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(q = {ring_0 (ring_of_integers (l:B ring))}) /\
    ~(IMAGE (sg:B->B) q = {ring_0 (ring_of_integers l)})`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `l:B ring`; `I:B->B`]
   RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `l:B ring`; `I:B->B`;
    `IMAGE (sg:B->B) q`; `b:B`] FINITE_ADELE_VALUATION_MAP) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `l:B ring`; `I:B->B`; `q:B->bool`; `b:B`]
   FINITE_ADELE_VALUATION_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:B->bool`;
    `(finite_adele_map (ring_of_integers (l:B ring),(l:B ring)) I (b:B))`]
      FINITE_ADELE_VALUATION_GALOIS_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`ring_of_integers (l:B ring)`; `ring_of_integers (l:B ring)`; `sg:B->B`;
    `l:B ring`; `l:B ring`; `I:B->B`; `I:B->B`; `sg:B->B`; `b:B`]
   FINITE_ADELE_TRANSPORT_MAP) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ring_automorphism;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM];
    ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]]);;

let CBDREG2_FIBRE_VALUATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg u w0 b.
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     w0 IN prime_fibre (k,l) h u /\
     b IN ring_carrier l /\ ~(b = ring_0 l) /\ sg b = b
     ==> !w. w IN prime_fibre (k,l) h u ==> (dedekind_valuation
       (ring_of_integers l,l) I w b) = (dedekind_valuation (ring_of_integers
       l,l) I w0 b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `w0:B->bool`]
   CBDREG2_FIBRE_CYCLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  SUBGOAL_THEN
   `!i. (dedekind_valuation (ring_of_integers (l:B ring),(l:B ring)) I (IMAGE
     (ITER i (sg:B->B)) w0) (b:B)) = (dedekind_valuation (ring_of_integers
     l,l) I w0 b)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_POINTLESS; IMAGE_I; IMAGE_o] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CBDREG2_VALUATION_SIGMA THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[GSYM IMAGE_o; GSYM(CONJUNCT2 ITER_POINTLESS)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
    is_forall(concl th) && cbdreg2_has "?" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (SUBST1_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* An element d of GL2(l) outside the twisted elliptic set has a norm        *)
(* representative c in GL2(k) with eigenvalues a, b in k (ORB_NORM_REP_      *)
(* EXISTS and ORB_NORM_CLASS_MAP_EQ of FLT/cbd_orb_normclass.ml); the        *)
(* image of c in GL2(l) has the eigenvalues h a, h b, and their quotient is  *)
(* a nonzero element of l fixed by sg.                                       *)
(* ========================================================================= *)

let CBDREG2_TWISTED_NONELLIPTIC_REP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     d IN group_carrier(general_linear_group l) /\
     ~(d IN cbd_twisted_elliptic_set (k,l) h sg)
     ==> ?c a b. c IN group_carrier(general_linear_group k) /\
                 is_norm_rep (k,l) h sg c d /\
                 a IN ring_carrier k /\ b IN ring_carrier k /\
                 ring_matrix_trace k c = ring_add k a b /\
                 ring_matrix_det k c = ring_mul k a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    ORB_NORM_REP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:A^2^2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~((d:B^2^2) IN cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg)` THEN
  REWRITE_TAC[cbd_twisted_elliptic_set; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `c:A^2^2` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c:A^2^2`; `d:B^2^2`]
   ORB_NORM_CLASS_MAP_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_GL2_ELLIPTIC_CELL]);;

let CBDREG2_SPLIT_IMAGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (c:A^2^2) a b.
     cbd_cyclic_extension (k,l) h sg /\
     c IN group_carrier(general_linear_group k) /\
     a IN ring_carrier k /\ b IN ring_carrier k /\
     ring_matrix_trace k c = ring_add k a b /\
     ring_matrix_det k c = ring_mul k a b
     ==> ring_matrix_map h c IN group_carrier(general_linear_group l) /\
         h a IN ring_carrier l /\ h b IN ring_carrier l /\
         ring_matrix_trace l (ring_matrix_map h c) =
         ring_add l (h a) (h b) /\
         ring_matrix_det l (ring_matrix_map h c) = ring_mul l (h a) (h b) /\
         ring_mul l (h a) (ring_inv l (h b)) IN ring_carrier l /\
         ~(ring_mul l (h a) (ring_inv l (h b)) = ring_0 l) /\
         sg(ring_mul l (h a) (ring_inv l (h b))) =
         ring_mul l (h a) (ring_inv l (h b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (a:A) /\ ring_unit k (b:A)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
    ASM_SIMP_TAC[CONJUNCT1 GENERAL_LINEAR_GROUP; IN_ELIM_THM;
                 RING_UNIT_MUL_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((h:A->B) a) /\ ring_unit l (h b)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l /\
    ring_matrix k (c:A^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_ADD) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MUL; RING_INV];
    SUBGOAL_THEN `ring_unit l (ring_mul l ((h:A->B) a) (ring_inv l (h b)))`
    MP_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ASM_SIMP_TAC[FIELD_UNIT]];
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `sg:B->B`]
      RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[RING_INV]]);;

(* ========================================================================= *)
(* A point gx where a function ph that is regular above u with exponent n    *)
(* and supported in c off the primes above u does not vanish: its twisted    *)
(* norm has components in the double cosets of exponent n at all primes      *)
(* above u, and agrees off these primes with the twisted norm of an element  *)
(* of c.                                                                     *)
(* ========================================================================= *)

let CBDREG2_TWISTED_SUPPORT_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg u w0 c n ph (gx:reg2_bd^2^2).
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     compact_in (general_linear_topology (adele_ring l) (adele_topology l)) c
       /\
     cbd_regular_above (k,l) h u w0 n ph /\
     cbd_support_off l (prime_fibre (k,l) h u) c ph /\
     gx IN group_carrier(general_linear_group(adele_ring l)) /\ ~(ph gx =
       Cx(&0))
     ==> (sigma_norm_pow (general_linear_group(adele_ring l))
       (sigma_adelic_act l sg) (extension_degree (k,l) h)) gx IN
       group_carrier(general_linear_group(adele_ring l)) /\
         (!w. w IN prime_fibre (k,l) h u
              ==> local_at l w ((sigma_norm_pow
                (general_linear_group(adele_ring l)) (sigma_adelic_act l sg)
                (extension_degree (k,l) h)) gx) IN (group_setmul
                (general_linear_group (fraction_ring(adic_completion_ring
                (ring_of_integers l) w))) (right_coset (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers l) w)))
                (local_congruence_subgroup_0 (adic_completion_ring
                (ring_of_integers l) w) (ring_fractionate
                (adic_completion_ring (ring_of_integers l) w) {a |
                ring_regular (adic_completion_ring (ring_of_integers l) w) a})
                (@wq. ring_irreducible (adic_completion_ring (ring_of_integers
                l) w) wq) 1) (ring_mat2 (ring_pow
                (fraction_ring(adic_completion_ring (ring_of_integers l) w))
                ((ring_fractionate (adic_completion_ring (ring_of_integers l)
                w) {a | ring_regular (adic_completion_ring (ring_of_integers
                l) w) a}) (@wq. ring_irreducible (adic_completion_ring
                (ring_of_integers l) w) wq)) n) (ring_0
                (fraction_ring(adic_completion_ring (ring_of_integers l) w)))
                (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers
                l) w))) (ring_1 (fraction_ring(adic_completion_ring
                (ring_of_integers l) w))))) (local_congruence_subgroup_0
                (adic_completion_ring (ring_of_integers l) w)
                (ring_fractionate (adic_completion_ring (ring_of_integers l)
                w) {a | ring_regular (adic_completion_ring (ring_of_integers
                l) w) a}) (@wq. ring_irreducible (adic_completion_ring
                (ring_of_integers l) w) wq) 1))) /\
         (?g'. g' IN IMAGE ((sigma_norm_pow (general_linear_group(adele_ring
           l)) (sigma_adelic_act l sg) (extension_degree (k,l) h))) c /\
               ((!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==>
                 FST(((sigma_norm_pow (general_linear_group(adele_ring l))
                 (sigma_adelic_act l sg) (extension_degree (k,l) h)) gx)$i$j)
                 = FST(g'$i$j)) /\ (!p. ~(p IN (prime_fibre (k,l) h u)) ==>
                 local_at l p ((sigma_norm_pow
                 (general_linear_group(adele_ring l)) (sigma_adelic_act l sg)
                 (extension_degree (k,l) h)) gx) = local_at l p g')))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_regular_above; cbd_support_off] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `gx:reg2_bd^2^2` o check (fun th ->
    is_forall(concl th) &&
    cbdreg2_has "cbd_regular_iwahori" (concl th))) THEN
  ASM_REWRITE_TAC[CBDREG2_REGULAR_IWAHORI_NONZERO] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `gx:reg2_bd^2^2` o check (fun th ->
    is_forall(concl th) && cbdreg2_has "FST" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:reg2_bd^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(g1:reg2_bd^2^2) IN
    group_carrier(general_linear_group(adele_ring l))` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`(general_linear_topology (adele_ring (l:B ring)) (adele_topology (l:B
       ring))):(reg2_bd^2^2)topology`; `c:reg2_bd^2^2->bool`]
     COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CBDREG2_NORM_COMPONENTS THEN
    EXISTS_TAC `w0:B->bool` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `(sigma_norm_pow (general_linear_group(adele_ring (l:B ring)))
      (sigma_adelic_act (l:B ring) sg) (extension_degree ((k:A ring),(l:B
      ring)) (h:A->B))) (g1:reg2_bd^2^2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
        `w0:B->bool`; `gx:reg2_bd^2^2`; `g1:reg2_bd^2^2`]
       CBDREG2_AGREE_NORM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o SPEC
        `extension_degree (k:A ring,l:B ring) h`)]]);;

(* ========================================================================= *)
(* The data of CBDREG2_SPLIT_PROPER_GEN over l for the twisted norm of a     *)
(* term x^-1 d sg(z x) where ph does not vanish, d outside the twisted       *)
(* elliptic set: the set of primes is the fibre above u, the rational matrix *)
(* the image of a norm representative of d.                                  *)
(* ========================================================================= *)

let CBDREG2_TWISTED_NORM_DATA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (x:reg2_bd^2^2) z (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
       (adele_ring l) z /\
     d IN group_carrier(general_linear_group l) /\
     ~(d IN cbd_twisted_elliptic_set (k,l) h sg)
     ==> ?q a b x' z'.
           x' IN group_carrier(general_linear_group(adele_ring l)) /\
             ring_unit (adele_ring l) z' /\
           q IN group_carrier(general_linear_group l) /\
           a IN ring_carrier l /\ b IN ring_carrier l /\
           ring_matrix_trace l q = ring_add l a b /\
           ring_matrix_det l q = ring_mul l a b /\
           ring_mul l a (ring_inv l b) IN ring_carrier l /\
           ~(ring_mul l a (ring_inv l b) = ring_0 l) /\
           sg(ring_mul l a (ring_inv l b)) = ring_mul l a (ring_inv l b) /\
           (sigma_norm_pow (general_linear_group(adele_ring l))
             (sigma_adelic_act l sg) (extension_degree (k,l) h))
             (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring l)
             (group_inv (general_linear_group(adele_ring l)) x)
             (ring_matrix_map (adele_map l) d)) (sigma_adelic_act l sg
             (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring
             l) z) x))) = (ring_matrix_mul (adele_ring l) (ring_matrix_mul
             (adele_ring l) (group_inv (general_linear_group(adele_ring l))
             x') (ring_matrix_map (adele_map l) q)) (ring_matrix_mul
             (adele_ring l) (ring_matrix_scalar (adele_ring l) z') x'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    CBDREG2_TWISTED_NONELLIPTIC_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A^2^2` (X_CHOOSE_THEN `a0:A`
   (X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `x:reg2_bd^2^2`;
    `z:reg2_bd`; `d:B^2^2`; `c0:A^2^2`] CBDREG2_NORM_CONJ_FORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:reg2_bd^2^2` (X_CHOOSE_THEN `z1:reg2_bd`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c0:A^2^2`; `a0:A`; `b0:A`]
   CBDREG2_SPLIT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_map (h:A->B) (c0:A^2^2)`; `(h:A->B) a0`; `(h:A->B) b0`;
    `x1:reg2_bd^2^2`; `z1:reg2_bd`] THEN
  ASM_REWRITE_TAC[]);;

let CBDREG2_TWISTED_TERM_IN_GA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (x:reg2_bd^2^2) z (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
       (adele_ring l) z /\
     d IN group_carrier(general_linear_group l)
     ==> (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring l)
       (group_inv (general_linear_group(adele_ring l)) x) (ring_matrix_map
       (adele_map l) d)) (sigma_adelic_act l sg (ring_matrix_mul (adele_ring
       l) (ring_matrix_scalar (adele_ring l) z) x))) IN
       group_carrier(general_linear_group(adele_ring l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  SUBGOAL_THEN `ring_homomorphism(l,adele_ring l) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_map (adele_map (l:B ring)) d):reg2_bd^2^2) IN
    group_carrier(general_linear_group(adele_ring l))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_scalar (adele_ring (l:B ring)) z):reg2_bd^2^2)
    IN group_carrier(general_linear_group(adele_ring l))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let CBDREG2_TWISTED_SPLIT_DATA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg u w0 c n ph (x:reg2_bd^2^2) z
    (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\ prime_ideal (ring_of_integers k) u /\
       ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     compact_in (general_linear_topology (adele_ring l) (adele_topology l)) c
       /\ 1 <= n /\
     cbd_regular_above (k,l) h u w0 n ph /\
     cbd_support_off l (prime_fibre (k,l) h u) c ph /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
       (adele_ring l) z /\
     d IN group_carrier(general_linear_group l) /\
     ~(d IN cbd_twisted_elliptic_set (k,l) h sg) /\
     ~(ph (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring l)
       (group_inv (general_linear_group(adele_ring l)) x) (ring_matrix_map
       (adele_map l) d)) (sigma_adelic_act l sg (ring_matrix_mul (adele_ring
       l) (ring_matrix_scalar (adele_ring l) z) x))) = Cx(&0))
     ==> ?q a b x' z' g'.
           FINITE (prime_fibre (k,l) h u) /\
           ~(prime_fibre (k,l) h u = {}) /\
           (!p. p IN prime_fibre (k,l) h u ==> prime_ideal (ring_of_integers
             l) p /\ ~(p = {ring_0 l})) /\
           x' IN group_carrier(general_linear_group(adele_ring l)) /\
             ring_unit (adele_ring l) z' /\
           q IN group_carrier(general_linear_group l) /\
           a IN ring_carrier l /\ b IN ring_carrier l /\
           ring_matrix_trace l q = ring_add l a b /\
           ring_matrix_det l q = ring_mul l a b /\
           g' IN IMAGE ((sigma_norm_pow (general_linear_group(adele_ring l))
             (sigma_adelic_act l sg) (extension_degree (k,l) h))) c /\
           (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> FST((ring_matrix_mul (adele_ring l) (ring_matrix_mul
                    (adele_ring l) (group_inv (general_linear_group(adele_ring
                    l)) x') (ring_matrix_map (adele_map l) q))
                    (ring_matrix_mul (adele_ring l) (ring_matrix_scalar
                    (adele_ring l) z') x'))$i$j) = FST(g'$i$j)) /\
           (!p. prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l}) /\ ~(p
             IN prime_fibre (k,l) h u)
                ==> local_at l p (ring_matrix_mul (adele_ring l)
                  (ring_matrix_mul (adele_ring l) (group_inv
                  (general_linear_group(adele_ring l)) x') (ring_matrix_map
                  (adele_map l) q)) (ring_matrix_mul (adele_ring l)
                  (ring_matrix_scalar (adele_ring l) z') x')) = local_at l p
                  g') /\
           (!p. p IN prime_fibre (k,l) h u
                ==> ~(SND(ring_matrix_trace (adele_ring l) (ring_matrix_mul
                  (adele_ring l) (ring_matrix_mul (adele_ring l) (group_inv
                  (general_linear_group(adele_ring l)) x') (ring_matrix_map
                  (adele_map l) q)) (ring_matrix_mul (adele_ring l)
                  (ring_matrix_scalar (adele_ring l) z') x'))) p =
                      ring_0 (fraction_ring(adic_completion_ring
                        (ring_of_integers l) p))) /\
                    finite_adele_valuation (ring_of_integers l) p
                      (SND(ring_matrix_trace (adele_ring l)
                                   (ring_matrix_mul (adele_ring l)
                              (ring_matrix_mul (adele_ring l) (group_inv
                              (general_linear_group(adele_ring l)) x')
                              (ring_matrix_map (adele_map l) q))
                              (ring_matrix_mul (adele_ring l)
                              (ring_matrix_scalar (adele_ring l) z') x')))) =
                              &0 /\
                    finite_adele_valuation (ring_of_integers l) p
                      (SND(ring_matrix_det (adele_ring l)
                                   (ring_matrix_mul (adele_ring l)
                              (ring_matrix_mul (adele_ring l) (group_inv
                              (general_linear_group(adele_ring l)) x')
                              (ring_matrix_map (adele_map l) q))
                              (ring_matrix_mul (adele_ring l)
                              (ring_matrix_scalar (adele_ring l) z') x')))) =
                              &n) /\
           (!p p'. p IN prime_fibre (k,l) h u /\ p' IN prime_fibre (k,l) h u
                   ==> (dedekind_valuation (ring_of_integers l,l) I p
                     (ring_mul l a (ring_inv l b))) =
                       (dedekind_valuation (ring_of_integers l,l) I p'
                         (ring_mul l a (ring_inv l b))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cbd_regular_above])
    THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `x:reg2_bd^2^2`;
    `z:reg2_bd`; `d:B^2^2`] CBDREG2_TWISTED_TERM_IN_GA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `w0:B->bool`;
    `c:reg2_bd^2^2->bool`; `n:num`; `ph:reg2_bd^2^2->complex`;
    `(ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_mul (adele_ring
      (l:B ring)) (group_inv (general_linear_group(adele_ring (l:B ring)))
      (x:reg2_bd^2^2)) (ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)))
      (sigma_adelic_act (l:B ring) sg (ring_matrix_mul (adele_ring (l:B ring))
      (ring_matrix_scalar (adele_ring (l:B ring)) z) (x:reg2_bd^2^2))))`]
   CBDREG2_TWISTED_SUPPORT_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g1:reg2_bd^2^2` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `x:reg2_bd^2^2`;
    `z:reg2_bd`; `d:B^2^2`] CBDREG2_TWISTED_NORM_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B^2^2` (X_CHOOSE_THEN `a:B`
   (X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `x1:reg2_bd^2^2`
     (X_CHOOSE_THEN `z1:reg2_bd` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `w0:B->bool`]
   CBDREG2_FIBRE_CYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `w0:B->bool`;
    `ring_mul l (a:B) (ring_inv l b)`] CBDREG2_FIBRE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p p'. p IN prime_fibre (k:A ring,l:B ring) h u /\
           p' IN prime_fibre (k,l) h u
           ==> (dedekind_valuation (ring_of_integers l,l) I p (ring_mul l
             (a:B) (ring_inv l b))) =
               (dedekind_valuation (ring_of_integers l,l) I p' (ring_mul l a
                 (ring_inv l b)))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:B->bool`; `p':B->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if cbdreg2_has "dedekind_valuation" (concl th)
      then MP_TAC(SPEC `p:B->bool` th) THEN MP_TAC(SPEC `p':B->bool` th)
      else failwith "not the valuations") THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(prime_fibre (k:A ring,l:B ring) h u = {})` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `w0:B->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`q:B^2^2`; `a:B`; `b:B`; `x1:reg2_bd^2^2`; `z1:reg2_bd`;
    `g1:reg2_bd^2^2`] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && cbdreg2_has "sigma_norm_pow" (lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `p:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC CBDREG2_REGULAR_AT_LOCAL THEN
  ASM_SIMP_TAC[CBDREG2_REGULAR_IWAHORI_NONZERO]);;

(* ========================================================================= *)
(* REG_VANISH_ABOVE: for n large the twisted kernel of a function that is    *)
(* regular above u with exponent n and supported in c off the primes above   *)
(* u has no terms outside the twisted elliptic set. The bound is the one of  *)
(* CBDREG2_SPLIT_PROPER_GEN over l for the compact set of the twisted norms  *)
(* of c. (Assumes PRIME_FIBRE_GALOIS_CYCLE of s1, LS_TRANSPORT_LOCAL_GROUP   *)
(* and LS_TRANSPORT_REGULAR_IWAHORI of s5.)                                  *)
(* ========================================================================= *)

let REG_VANISH_ABOVE = prove
 (`!(k:A ring) (l:B ring) h sg u w0 c.
     cbd_cyclic_extension (k,l) h sg /\
     prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
     prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
     compact_in (general_linear_topology (adele_ring l) (adele_topology l)) c
     ==> ?n0. !n ph. n0 < n /\ cbd_regular_above (k,l) h u w0 n ph /\
                     cbd_support_off l (prime_fibre (k,l) h u) c ph
                     ==> cbd_twisted_elliptic_only (k,l) h sg ph`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_NORM_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SPEC `extension_degree (k:A ring,l:B ring) h`) THEN
  MP_TAC(ISPECL
   [`l:B ring`;
    `IMAGE ((sigma_norm_pow (general_linear_group(adele_ring (l:B ring)))
      (sigma_adelic_act (l:B ring) sg) (extension_degree ((k:A ring),(l:B
      ring)) (h:A->B))))
           (c:reg2_bd^2^2->bool)`]
   CBDREG2_SPLIT_PROPER_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `(general_linear_topology (adele_ring (l:B ring))
      (adele_topology (l:B ring))):(reg2_bd^2^2)topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `ph:reg2_bd^2^2->complex`] THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_twisted_elliptic_only] THEN
  MAP_EVERY X_GEN_TAC [`x:reg2_bd^2^2`; `z:reg2_bd`] THEN STRIP_TAC THEN
  REWRITE_TAC[adelic_kernel_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC(SMT[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]
   `!s (t:B^2^2->complex). s = {}
      ==> (if FINITE s then vsum s t else Cx(&0)) = Cx(&0)`) THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; IN_DIFF] THEN
  X_GEN_TAC `d:B^2^2` THEN
  REWRITE_TAC[TAUT `~((a /\ ~b) /\ a' /\ ~c) <=> a /\ a' /\ ~c ==> b`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `w0:B->bool`;
    `c:reg2_bd^2^2->bool`; `n:num`; `ph:reg2_bd^2^2->complex`;
    `x:reg2_bd^2^2`; `z:reg2_bd`; `d:B^2^2`]
   CBDREG2_TWISTED_SPLIT_DATA) THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B^2^2` (X_CHOOSE_THEN `a:B`
   (X_CHOOSE_THEN `b:B` (X_CHOOSE_THEN `x1:reg2_bd^2^2`
     (X_CHOOSE_THEN `z1:reg2_bd` (X_CHOOSE_THEN `g1:reg2_bd^2^2`
        STRIP_ASSUME_TAC)))))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`prime_fibre (k:A ring,l:B ring) h u`; `n:num`; `q:B^2^2`; `a:B`; `b:B`;
    `x1:reg2_bd^2^2`; `z1:reg2_bd`; `g1:reg2_bd^2^2`] o check (fun th ->
      is_forall(concl th) && free_in `n0:num` (concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The second twisted statement. The action of the Galois group on GL2 of    *)
(* the adeles keeps the integral elements (adelic_level_zero of the unit     *)
(* ideal). The four lemmas of this section have twins in                     *)
(* FLT/cbd_descent_levels.ml (the family of the descent, which this          *)
(* file does not load): CBDREG2_LEVEL_ZERO_MATRIX_MAP =                      *)
(* FINITE_LEVEL_ZERO_MATRIX_MAP, CBDREG2_SIGMA_GROUP_HOM =                   *)
(* GROUP_HOMOMORPHISM_SIGMA_ADELIC_ACT, CBDREG2_TRANSPORT_LEVEL_ZERO =       *)
(* FINITE_ADELE_TRANSPORT_FINITE_LEVEL_ZERO, CBDREG2_SIGMA_LEVEL_ZERO =      *)
(* SIGMA_ADELIC_ACT_ADELIC_LEVEL_ZERO.                                       *)
(* ========================================================================= *)

let CBDREG2_LEVEL_ZERO_MATRIX_MAP = prove
 (`!(r:A ring)
    (t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
    (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
        (!x. x IN integral_finite_adeles r
             ==> t x IN integral_finite_adeles r) /\
        finite_level_zero_matrix r (ring_carrier r) m
        ==> finite_level_zero_matrix r (ring_carrier r)
              (ring_matrix_map t m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_level_zero_matrix] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> (ring_matrix_map
                (t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
                (m:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
               :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j IN
              integral_finite_adeles (r:A ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_FINITE_ADELE_IN_IDEAL_BALL_CARRIER THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let CBDREG2_SIGMA_GROUP_HOM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f.
     number_field l /\ f IN group_carrier(galois_group (k,l) h)
     ==> group_homomorphism
          (general_linear_group(adele_ring l),
           general_linear_group(adele_ring l))
          (sigma_adelic_act l f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `sigma_adelic_act (l:B ring) f =
    ring_matrix_map (adele_transport (l,l) f)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism] o CONJUNCT1) THEN
  MATCH_ACCEPT_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM);;

let CBDREG2_TRANSPORT_LEVEL_ZERO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f
    (b:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2).
     number_field l /\ f IN group_carrier(galois_group (k,l) h) /\
     b IN finite_level_zero (ring_of_integers l)
            (ring_carrier(ring_of_integers l))
     ==> ring_matrix_map
           (finite_adele_transport (ring_of_integers l,ring_of_integers l) f)
           b IN
         finite_level_zero (ring_of_integers l)
           (ring_carrier(ring_of_integers l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_level_zero; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    FINITE_ADELE_GALOIS_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `!y. y IN integral_finite_adeles (ring_of_integers (l:B ring))
        ==> finite_adele_transport (ring_of_integers l,ring_of_integers l)
              (f:B->B) y IN
            integral_finite_adeles (ring_of_integers l)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (l:B ring))`;
    `finite_adele_ring(ring_of_integers (l:B ring))`;
    `finite_adele_transport (ring_of_integers (l:B ring),ring_of_integers l)
       (f:B->B)`]
   (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
    MATCH_ACCEPT_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM;
    ALL_TAC] THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(GSYM(el 2 (CONJUNCTS th)))) THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC CBDREG2_LEVEL_ZERO_MATRIX_MAP THEN ASM_REWRITE_TAC[]);;

let CBDREG2_SIGMA_LEVEL_ZERO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     number_field l /\ f IN group_carrier(galois_group (k,l) h) /\
     x IN adelic_level_zero l (ring_carrier(ring_of_integers l))
     ==> sigma_adelic_act l f x IN
         adelic_level_zero l (ring_carrier(ring_of_integers l))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_level_zero; IN_ELIM_THM; GSYM ring_matrix_map] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`]
      CBDREG2_SIGMA_GROUP_HOM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_map SND
      (sigma_adelic_act (l:B ring) f
        (x:(((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2))
     :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2) =
    ring_matrix_map
      (finite_adele_transport (ring_of_integers l,ring_of_integers l) f)
      (ring_matrix_map SND x)`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; ring_matrix_map; sigma_adelic_act; LAMBDA_BETA;
             adele_transport; SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`;
    `(ring_matrix_map SND
       (x:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)
      :((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2)`]
   CBDREG2_TRANSPORT_LEVEL_ZERO) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The action of an automorphism sg of l on GL2 of the adeles keeps the      *)
(* archimedean height: it permutes the complex embeddings of l (s goes to    *)
(* the restriction of s o sg), and the height is a product over them.        *)
(* ========================================================================= *)

let CBDREG2_EMBEDDINGS_SHIFT = prove
 (`!(l:B ring) sg.
     number_field l /\ ring_automorphism l sg
     ==> IMAGE (\s. RESTRICTION (ring_carrier l) (s o sg))
               (complex_embeddings l) = complex_embeddings l /\
         (!s s'. s IN complex_embeddings l /\ s' IN complex_embeddings l /\
                 RESTRICTION (ring_carrier l) (s o sg) =
                 RESTRICTION (ring_carrier l) (s' o sg)
                 ==> s = s')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `l:B ring` FINITE_COMPLEX_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier l ==> ?x. x IN ring_carrier l /\ sg x = y`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:B->complex`; `s':B->complex`] THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
     [ALL_TAC; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (fun th ->
      is_forall(concl th) && cbdreg2_has "?" (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (fun th ->
      is_eq(concl th) && cbdreg2_has "RESTRICTION" (concl th))) THEN
    ASM_REWRITE_TAC[RESTRICTION; o_THM];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\s:B->complex. RESTRICTION (ring_carrier (l:B ring))
                            (s o (sg:B->B)))
          (complex_embeddings l) SUBSET complex_embeddings l`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COMPLEX_EMBEDDINGS_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_embeddings (l:B ring)`;
    `\s:B->complex. RESTRICTION (ring_carrier (l:B ring)) (s o (sg:B->B))`]
   SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN ASM_MESON_TAC[]);;

let CBDREG2_ARCH_HEIGHT_SIGMA = prove
 (`!(l:B ring) sg (x:reg2_bd^2^2).
     number_field l /\ ring_automorphism l sg
     ==> arch_height l (ring_matrix_map FST (sigma_adelic_act l sg x)) =
         arch_height l (ring_matrix_map FST x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`] CBDREG2_EMBEDDINGS_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[arch_height] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
  MP_TAC(ISPECL
   [`\s:B->complex. RESTRICTION (ring_carrier (l:B ring)) (s o (sg:B->B))`;
    `\s:B->complex.
        arch_local_height
         (lambda i j. ((ring_matrix_map FST (x:reg2_bd^2^2):reg2_ib^2^2)$i$j)
                      s)`;
    `complex_embeddings (l:B ring)`] PRODUCT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `s:B->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; sigma_adelic_act;
               adele_transport; infinite_adele_transport; RESTRICTION]);;

(* ========================================================================= *)
(* Upper triangular matrices of GL2(l) and their twisted norms: the partial  *)
(* norms are upper triangular; if d sg(n) = n d for upper triangular d, n    *)
(* over a field then the diagonal entries of n are fixed by sg.              *)
(* ========================================================================= *)

let CBDREG2_GL2_ENTRIES = prove
 (`!(r:A ring) (m:A^2^2).
     m IN group_carrier(general_linear_group r)
     ==> m$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
         m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GENERAL_LINEAR_GROUP_IMP_RING_MATRIX) THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let CBDREG2_NORM_UPPER = prove
 (`!(l:B ring) sg (d:B^2^2).
     ring_homomorphism (l,l) sg /\
     d IN group_carrier(general_linear_group l) /\ d$2$1 = ring_0 l
     ==> !j. sigma_norm_pow (general_linear_group l) (ring_matrix_map sg) j d
             IN group_carrier(general_linear_group l) /\
             (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
                j d)$2$1 = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:B^2^2. y IN group_carrier(general_linear_group l)
              ==> ring_matrix_map (sg:B->B) y IN
                  group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[sigma_norm_pow] THENL
   [REWRITE_TAC[GROUP_ID; el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    SIMP_TAC[ring_matrix_1; LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ABBREV_TAC
   `nj = sigma_norm_pow (general_linear_group l) (ring_matrix_map (sg:B->B))
           j (d:B^2^2)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `d:B^2^2`; `ring_matrix_map (sg:B->B) (nj:B^2^2)`]
   RING_MATRIX_MUL_2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] CBDREG2_GL2_ENTRIES) THEN
  MP_TAC(ISPECL [`l:B ring`; `nj:B^2^2`] CBDREG2_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(sg:B->B) ((nj:B^2^2)$1$1) IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_0]);;

let CBDREG2_UPPER_COMMUTE_FIXED = prove
 (`!(l:B ring) sg (d:B^2^2) (n:B^2^2).
     field l /\ ring_homomorphism (l,l) sg /\
     d IN group_carrier(general_linear_group l) /\
     n IN group_carrier(general_linear_group l) /\
     d$2$1 = ring_0 l /\ n$2$1 = ring_0 l /\
     ring_matrix_mul l d (ring_matrix_map sg n) = ring_matrix_mul l n d
     ==> sg(n$1$1) = n$1$1 /\ sg(n$2$2) = n$2$2`,
  let lemma1 = RING_RULE
   `!r (a:A) b c e f.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        e IN ring_carrier r /\ f IN ring_carrier r /\
        ring_add r (ring_mul r a f) (ring_mul r b (ring_0 r)) =
        ring_add r (ring_mul r c a) (ring_mul r e (ring_0 r))
        ==> ring_mul r a f = ring_mul r a c`
  and lemma2 = RING_RULE
   `!r (a:A) b c e f.
        a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r /\
        e IN ring_carrier r /\ f IN ring_carrier r /\
        ring_add r (ring_mul r (ring_0 r) e) (ring_mul r a f) =
        ring_add r (ring_mul r (ring_0 r) b) (ring_mul r c a)
        ==> ring_mul r a f = ring_mul r a c` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] CBDREG2_GL2_ENTRIES) THEN
  MP_TAC(ISPECL [`l:B ring`; `n:B^2^2`] CBDREG2_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (sg:B->B) (n:B^2^2) IN
    group_carrier(general_linear_group l)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:B->B) ((n:B^2^2)$1$1) IN ring_carrier l /\
    sg (n$1$2) IN ring_carrier l /\ sg (n$2$2) IN ring_carrier l /\
    sg (ring_0 l) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((d:B^2^2)$1$1 = ring_0 l) /\ ~(d$2$2 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `d:B^2^2`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX; RING_MUL_RZERO;
                 RING_SUB_RZERO; RING_MUL] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    UNDISCH_TAC `(d:B^2^2) IN group_carrier(general_linear_group l)` THEN
    ASM_SIMP_TAC[CONJUNCT1 GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT;
                 FIELD_MUL_EQ_0; DE_MORGAN_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && cbdreg2_has "ring_matrix_mul" (concl th)
    then MP_TAC(AP_TERM `\m:B^2^2. m$1$1` th) THEN
         MP_TAC(AP_TERM `\m:B^2^2. m$2$2` th)
    else failwith "not the matrix equation") THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `d:B^2^2`; `ring_matrix_map (sg:B->B) (n:B^2^2)`]
   RING_MATRIX_MUL_2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`l:B ring`; `n:B^2^2`; `d:B^2^2`] RING_MATRIX_MUL_2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THENL
   [MAP_EVERY EXISTS_TAC [`l:B ring`; `(d:B^2^2)$1$1`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC lemma1 THEN
    MAP_EVERY EXISTS_TAC [`(d:B^2^2)$1$2`; `(n:B^2^2)$1$2`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`l:B ring`; `(d:B^2^2)$2$2`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    MATCH_MP_TAC lemma2 THEN
    MAP_EVERY EXISTS_TAC [`(d:B^2^2)$1$2`; `(sg:B->B) ((n:B^2^2)$1$2)`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* An upper triangular element d of GL2(l) is not in the twisted elliptic    *)
(* set: its twisted norm N(d) is upper triangular with diagonal entries      *)
(* fixed by sg (d sg(N(d)) = N(d) d), so in the image of k, and a norm       *)
(* representative has their trace and determinant.                           *)
(* ========================================================================= *)

let CBDREG2_UPPER_NORM_DIAG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     d IN group_carrier(general_linear_group l) /\ d$2$1 = ring_0 l
     ==> ?al be. al IN ring_carrier k /\ be IN ring_carrier k /\
                 ring_matrix_trace l (sigma_norm_pow (general_linear_group l)
                   (ring_matrix_map sg) (extension_degree (k,l) h) d) =
                 h(ring_add k al be) /\
                 ring_matrix_det l (sigma_norm_pow (general_linear_group l)
                   (ring_matrix_map sg) (extension_degree (k,l) h) d) =
                   h(ring_mul k al be) /\
                 (sigma_norm_pow (general_linear_group l) (ring_matrix_map sg)
                   (extension_degree (k,l) h) d) IN
                   group_carrier(general_linear_group l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBN_CYCLIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `d:B^2^2`] CBDREG2_NORM_UPPER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC
    `extension_degree (k:A ring,l:B ring) h`) THEN
  MP_TAC(ISPECL
   [`general_linear_group (l:B ring):(B^2^2)group`;
    `ring_matrix_map (sg:B->B):B^2^2->B^2^2`;
    `extension_degree (k:A ring,l:B ring) h`; `d:B^2^2`]
   SIGMA_NORM_POW_MAP_COMMUTE) THEN
  ASM_REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN DISCH_TAC THEN
  ABBREV_TAC `nd:B^2^2 = (sigma_norm_pow (general_linear_group (l:B ring))
    (ring_matrix_map sg) (extension_degree ((k:A ring),(l:B ring)) (h:A->B))
    (d:B^2^2))` THEN
  MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `d:B^2^2`; `nd:B^2^2`]
    CBDREG2_UPPER_COMMUTE_FIXED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `nd:B^2^2`] CBDREG2_GL2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && cbdreg2_has "IMAGE" (concl th)
    then MP_TAC(SPEC `(nd:B^2^2)$1$1` th) THEN
         MP_TAC(SPEC `(nd:B^2^2)$2$2` th)
    else failwith "not the fixed field") THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `be:A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`al:A`; `be:A`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(h:A->B) al IN ring_carrier l /\ h be IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `nd:B^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_ADD) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_MUL) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX; RING_MUL_RZERO;
               RING_SUB_RZERO; RING_MUL]);;

let CBDREG2_UPPER_NOT_TWISTED_ELLIPTIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     d IN group_carrier(general_linear_group l) /\ d$2$1 = ring_0 l
     ==> ~(d IN cbd_twisted_elliptic_set (k,l) h sg)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
    CBDREG2_UPPER_NORM_DIAG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` (X_CHOOSE_THEN `be:A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    ORBN_CYCLIC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_twisted_elliptic_set; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GL2_ELLIPTIC_CELL])
    THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `c0:A^2^2`; `d:B^2^2`]
   ORB_NORM_CLASS_MAP_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[is_norm_rep; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_trace l (ring_matrix_map (h:A->B) (c0:A^2^2)) =
    h(ring_add k al be) /\
    ring_matrix_det l (ring_matrix_map h c0) = h(ring_mul k al be)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) = `ring_matrix_map (h:A->B) (c0:A^2^2):B^2^2`)) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `p:B^2^2`; `(sigma_norm_pow (general_linear_group (l:B
       ring)) (ring_matrix_map sg) (extension_degree ((k:A ring),(l:B ring))
       (h:A->B)) (d:B^2^2))`]
     RING_MATRIX_TRACE_DET_CONJUGATE_INV) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_matrix_trace k (c0:A^2^2)) = h(ring_add k al be) /\
    h(ring_matrix_det k c0) = h(ring_mul k al be)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c0:A^2^2`]
      RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c0:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_trace k (c0:A^2^2) IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `c0:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
    MP_TAC(ISPECL [`k:A ring`; `c0:A^2^2`] CBDREG2_GL2_ENTRIES) THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX; RING_ADD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && cbdreg2_has "ring_matrix_trace" (concl th))) THEN
  REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`al:A`; `be:A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_MATRIX_DET]);;

(* ========================================================================= *)
(* The term t x^-1 d s u v v^-1 t^-1 .. of the twisted kernel after a        *)
(* translation, s commuting with u.                                          *)
(* ========================================================================= *)

let GROUP_TWISTED_CONJUGATE_TRANSLATE = prove
 (`!(G:A group) x t d s u v.
      x IN group_carrier G /\ t IN group_carrier G /\
      d IN group_carrier G /\ s IN group_carrier G /\
      u IN group_carrier G /\ v IN group_carrier G /\
      group_mul G s u = group_mul G u s
      ==> group_mul G
            (group_mul G
              (group_mul G (group_inv G (group_mul G x (group_inv G t))) d)
              u) s =
          group_mul G
            (group_mul G t
              (group_mul G (group_mul G (group_inv G x) d)
                           (group_mul G s (group_mul G u v))))
            (group_inv G v)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_mul G
      (group_mul G t
        (group_mul G (group_mul G (group_inv G x) d)
                     (group_mul G (group_mul G s u) (v:A))))
      (group_inv G v)` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN GROUP_TAC;
    GROUP_TAC]);;

(* ========================================================================= *)
(* The term x^-1 d sg(z x) of the twisted kernel, moved by t0 on the left    *)
(* and sg(t0)^-1 on the right, is x'^-1 d sg(x') sg(z) with x' = x t0^-1.    *)
(* ========================================================================= *)

let CBDREG2_COMPACT_ABOVE_TERM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg (x:reg2_bd^2^2) z t0 (d:B^2^2).
     cbd_cyclic_extension (k,l) h sg /\
     x IN group_carrier(general_linear_group(adele_ring l)) /\ t0 IN
       group_carrier(general_linear_group(adele_ring l)) /\ ring_unit
       (adele_ring l) z /\
     d IN group_carrier(general_linear_group l)
     ==> ring_unit (adele_ring l) (adele_transport (l,l) sg z) /\
         (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring l)
           (ring_matrix_mul (adele_ring l) (group_inv
           (general_linear_group(adele_ring l)) (ring_matrix_mul (adele_ring
           l) x (group_inv (general_linear_group(adele_ring l)) t0)))
           (ring_matrix_map (adele_map l) d)) (sigma_adelic_act l sg
           (ring_matrix_mul (adele_ring l) x (group_inv
           (general_linear_group(adele_ring l)) t0)))) (ring_matrix_scalar
           (adele_ring l) (adele_transport (l,l) sg z))) =
         group_mul (general_linear_group(adele_ring l)) (group_mul
           (general_linear_group(adele_ring l)) t0 (ring_matrix_mul
           (adele_ring l) (ring_matrix_mul (adele_ring l) (group_inv
           (general_linear_group(adele_ring l)) x) (ring_matrix_map (adele_map
           l) d)) (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
           (ring_matrix_scalar (adele_ring l) z) x))))
                   (group_inv (general_linear_group(adele_ring l))
                     (sigma_adelic_act l sg t0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  SUBGOAL_THEN `ring_homomorphism(l,adele_ring l) (adele_map (l:B ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_map (adele_map (l:B ring)) d):reg2_bd^2^2) IN
    group_carrier(general_linear_group(adele_ring l))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((ring_matrix_scalar (adele_ring (l:B ring)) z):reg2_bd^2^2)
    IN group_carrier(general_linear_group(adele_ring l))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring l) (adele_transport (l:B ring,l) sg z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((ring_matrix_scalar (adele_ring (l:B ring)) (adele_transport (l,l) sg
     z)):reg2_bd^2^2) IN group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_adelic_act (l:B ring) sg ((ring_matrix_scalar (adele_ring l)
     z):reg2_bd^2^2) =
    (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[sigma_adelic_act] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring l)) (x:reg2_bd^2^2) (group_inv
     (general_linear_group(adele_ring l)) t0) IN
     group_carrier(general_linear_group(adele_ring l)) /\
    sigma_adelic_act l sg (t0:reg2_bd^2^2) IN
      group_carrier(general_linear_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_adelic_act l sg (group_mul (general_linear_group(adele_ring l))
     (x:reg2_bd^2^2) (group_inv (general_linear_group(adele_ring l)) t0)) IN
    group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_adelic_act l sg
      (group_mul (general_linear_group(adele_ring l)) ((ring_matrix_scalar
        (adele_ring (l:B ring)) z):reg2_bd^2^2) x) =
    group_mul (general_linear_group(adele_ring l)) (ring_matrix_scalar
      (adele_ring l) (adele_transport (l,l) sg z))
      (group_mul (general_linear_group(adele_ring l))
         (sigma_adelic_act l sg (group_mul (general_linear_group(adele_ring
           l)) x (group_inv (general_linear_group(adele_ring l)) t0)))
         (sigma_adelic_act l sg t0))`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> MP_TAC(SPECL
      [`(ring_matrix_scalar (adele_ring (l:B ring)) z):reg2_bd^2^2`;
        `x:reg2_bd^2^2`]
      (last(CONJUNCTS(GEN_REWRITE_RULE I [group_homomorphism] th))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPECL
      [`group_mul (general_linear_group(adele_ring l)) (x:reg2_bd^2^2)
        (group_inv (general_linear_group(adele_ring l)) t0)`; `t0:reg2_bd^2^2`]
      (last(CONJUNCTS(GEN_REWRITE_RULE I [group_homomorphism] th))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    GROUP_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_TWISTED_CONJUGATE_TRANSLATE THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_IMP_RING_MATRIX THEN
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* REG_COMPACT_ABOVE (the inner antecedent begins with the conjunct that x   *)
(* is in GL2 of the adeles of l). The twisted kernel on                      *)
(* the twisted elliptic set vanishes high in the cusp: with x' = x t0^-1 the *)
(* term x^-1 d sg(z x) moved by t0 and sg(t0)^-1 is x'^-1 d sg(x') sg(z);    *)
(* sg keeps the integral elements and the archimedean height, so the         *)
(* theorem of FLT/siegelsets.ml gives that d is upper triangular, and        *)
(* an upper triangular d is not in the twisted elliptic set.                 *)
(* ========================================================================= *)

let REG_COMPACT_ABOVE = prove
 (`!(k:A ring) (l:B ring) h sg ph t0.
     cbd_cyclic_extension (k,l) h sg /\
     continuous_map ((general_linear_topology (adele_ring l) (adele_topology
       l)),euclidean) ph /\
     (?c. compact_in (general_linear_topology (adele_ring l) (adele_topology
       l)) c /\ !gx. ~(gx IN c) ==> ph gx = Cx(&0)) /\
     t0 IN group_carrier(general_linear_group(adele_ring l))
     ==> ?t. !x z.
               x IN group_carrier(general_linear_group(adele_ring l)) /\
               (ring_matrix_mul (adele_ring l) x (group_inv
                 (general_linear_group(adele_ring l)) t0)) IN
               adelic_level_zero l (ring_carrier(ring_of_integers l)) /\
               t < arch_height l (ring_matrix_map FST (ring_matrix_mul
                 (adele_ring l) x (group_inv (general_linear_group(adele_ring
                 l)) t0))) /\
               ring_unit (adele_ring l) z
               ==> adelic_kernel_on l (cbd_twisted_elliptic_set (k,l) h sg)
                     ph x
                     (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l)
                       (ring_matrix_scalar (adele_ring l) z) x)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    CBDREG2_CYCLIC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension])
    THEN
  MP_TAC(ISPEC `l:B ring` STF_HAAR_ADELE_GL2) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group(adele_ring l))
     ((general_linear_topology (adele_ring (l:B ring)) (adele_topology (l:B
     ring))):(reg2_bd^2^2)topology)`
  ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `sigma_adelic_act l sg (t0:reg2_bd^2^2) IN
    group_carrier(general_linear_group(adele_ring l))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `w = group_setmul (general_linear_group(adele_ring (l:B ring)))
          (group_setmul (general_linear_group(adele_ring l)) {t0:reg2_bd^2^2}
            c)
          {(group_inv (general_linear_group(adele_ring l)) (sigma_adelic_act l
            sg t0))}` THEN
  SUBGOAL_THEN `compact_in (general_linear_topology (adele_ring (l:B ring))
    (adele_topology (l:B ring))) (w:reg2_bd^2^2->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
      ASM_REWRITE_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      ASM_SIMP_TAC[COMPACT_IN_SING; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                   GROUP_INV]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:reg2_bd^2^2->bool`]
    GLOBAL_POINTS_COMPACT_ARCH_HEIGHT_UPPER_TRIANGULAR_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:reg2_bd^2^2`; `z:reg2_bd`] THEN STRIP_TAC THEN
  REWRITE_TAC[adelic_kernel_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC(SMT[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]
   `!s (t:B^2^2->complex). s = {}
      ==> (if FINITE s then vsum s t else Cx(&0)) = Cx(&0)`) THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  X_GEN_TAC `d:B^2^2` THEN
  REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_mul
    (adele_ring (l:B ring)) (group_inv (general_linear_group(adele_ring (l:B
    ring))) (x:reg2_bd^2^2)) (ring_matrix_map (adele_map (l:B ring))
    (d:B^2^2))) (sigma_adelic_act (l:B ring) sg (ring_matrix_mul (adele_ring
    (l:B ring)) (ring_matrix_scalar (adele_ring (l:B ring)) z)
    (x:reg2_bd^2^2)))) IN c`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `(ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_mul (adele_ring
       (l:B ring)) (group_inv (general_linear_group(adele_ring (l:B ring)))
       (x:reg2_bd^2^2)) (ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)))
       (sigma_adelic_act (l:B ring) sg (ring_matrix_mul (adele_ring (l:B
       ring)) (ring_matrix_scalar (adele_ring (l:B ring)) z)
       (x:reg2_bd^2^2))))` o check (fun th ->
        is_forall(concl th) && cbdreg2_has "Cx" (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `x:reg2_bd^2^2`;
    `z:reg2_bd`; `t0:reg2_bd^2^2`; `d:B^2^2`] CBDREG2_COMPACT_ABOVE_TERM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `(ring_matrix_mul (adele_ring (l:B ring)) (x:reg2_bd^2^2) (group_inv
      (general_linear_group(adele_ring l)) t0))`]
   CBDREG2_SIGMA_LEVEL_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `sg:B->B`; `(ring_matrix_mul (adele_ring (l:B ring))
     (x:reg2_bd^2^2) (group_inv (general_linear_group(adele_ring l)) t0))`]
   CBDREG2_ARCH_HEIGHT_SIGMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(ring_matrix_mul (adele_ring (l:B ring)) (x:reg2_bd^2^2) (group_inv
     (general_linear_group(adele_ring l)) t0))`;
    `sigma_adelic_act l sg (ring_matrix_mul (adele_ring (l:B ring))
      (x:reg2_bd^2^2) (group_inv (general_linear_group(adele_ring l)) t0))`;
    `d:B^2^2`; `adele_transport (l:B ring,l) sg (z:reg2_bd)`] o
   check (fun th ->
      is_forall(concl th) && free_in `t:real` (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[IN_GROUP_SETMUL; IN_SING] THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul (general_linear_group(adele_ring (l:B ring))) (t0:reg2_bd^2^2)
         (ring_matrix_mul (adele_ring l) (ring_matrix_mul (adele_ring l)
           (group_inv (general_linear_group(adele_ring l)) (x:reg2_bd^2^2))
           (ring_matrix_map (adele_map l) (d:B^2^2))) (sigma_adelic_act l sg
           (ring_matrix_mul (adele_ring l) (ring_matrix_scalar (adele_ring l)
           z) (x:reg2_bd^2^2))))`;
      `(group_inv (general_linear_group(adele_ring (l:B ring)))
        (sigma_adelic_act l sg (t0:reg2_bd^2^2)))`] THEN
    REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`t0:reg2_bd^2^2`;
      `(ring_matrix_mul (adele_ring (l:B ring)) (ring_matrix_mul (adele_ring
        (l:B ring)) (group_inv (general_linear_group(adele_ring (l:B ring)))
        (x:reg2_bd^2^2)) (ring_matrix_map (adele_map (l:B ring)) (d:B^2^2)))
        (sigma_adelic_act (l:B ring) sg (ring_matrix_mul (adele_ring (l:B
        ring)) (ring_matrix_scalar (adele_ring (l:B ring)) z)
        (x:reg2_bd^2^2))))`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `d:B^2^2`]
      CBDREG2_UPPER_NOT_TWISTED_ELLIPTIC) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The end: the type abbreviations of this file are removed, the interface   *)
(* and the type invention flag are restored.                                 *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "reg2_ad";;
remove_type_abbrev "reg2_fa";;
remove_type_abbrev "reg2_lf";;
remove_type_abbrev "reg2_ia";;
remove_type_abbrev "reg2_bd";;
remove_type_abbrev "reg2_bf";;
remove_type_abbrev "reg2_bl";;
remove_type_abbrev "reg2_ib";;
the_interface := cbd_reg_vanish_saved_interface;;
type_invention_error := cbd_reg_vanish_saved_tie;;
