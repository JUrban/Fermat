(* ========================================================================= *)
(* The diamond automorphisms of the function field of X_1(M) and the field   *)
(* of the group Gamma_1(N) INTER Gamma_0(M), for N dividing M.               *)
(*                                                                           *)
(*   DIAMOND_AUT_FIXES_X1X0_FIELD, DIAMOND_AUT_BAR_FIXES_X1X0_FIELD   the    *)
(*       diamond automorphism <d> with d = 1 (mod N) fixes the field of      *)
(*       Gamma_1(N) INTER Gamma_0(M), over the rationals and over every      *)
(*       field with a homomorphism from the rationals: a matrix of           *)
(*       Gamma_0(M) with upper left entry d lies in that group, so the forms *)
(*       on the group are invariant under it;                                *)
(*   DIAMOND_AUT_BAR_IN_GALOIS_GROUP_X1X0   so <d> lies in the Galois group  *)
(*       of the field of X_1(M) over that field;                             *)
(*   DIAMOND_AUT_EQ_IMP_CONG, DIAMOND_AUT_BAR_EQ_IMP_CONG   two diamond      *)
(*       automorphisms <d>, <d'> that agree on the field of X_1(M) have      *)
(*       d = d' or d = -d' (mod M): otherwise forms on Gamma_1(M) with       *)
(*       integral q-expansions separate the two slashes                      *)
(*       (EXISTS_INT_SERIES_C_MUL_NE_SLASH_OF_GAMMA0_UNITS_NOT_MEM of        *)
(*       FLT/mg_dia_sep.ml);                                                 *)
(*   IS_DIAMOND_AUT_COEFFMAP_RATIO   the value of a diamond automorphism at  *)
(*       a ratio of forms is the ratio of the slashed q-expansions;          *)
(*   NORM_FREE_REPS_AT_CARD   the residues d < M prime to M with d = 1       *)
(*       (mod M / q), q a prime that divides M exactly once, are q - 1 in    *)
(*       number;                                                             *)
(*   DIAMOND_AUT_BAR_INJECTIVE_ON_NORM_FREE_REPS   for 3 <= M / q their      *)
(*       diamond automorphisms are distinct;                                 *)
(*   X1X0_GALOIS_OF_DEGREE_LE   so, IF the field of X_1(M) is finite of      *)
(*       degree at most q - 1 over the field of Gamma_1(M / q) INTER         *)
(*       Gamma_0(M), it is Galois of degree q - 1 over it with these q - 1   *)
(*       automorphisms as its Galois group.                                  *)
(* General lemmas: GALOIS_EXTENSION_FROM_AUTOMORPHISMS (a finite extension   *)
(* with a set of at least [l:k] automorphisms over k is Galois, and the set  *)
(* is its Galois group) and CARD_COPRIME_CONG_ONE_EQ_PHI (for coprime N, m   *)
(* the residues modulo N m that are prime to N m and 1 modulo N are phi(m)   *)
(* in number).                                                               *)
(* ========================================================================= *)

let mg_ig_fd_diam_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
type_invention_error := false;;
needs "FLT/mg_dia_sep.ml";;

let mg_ig_fd_diam_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A finite extension with a set s of automorphisms over the base field      *)
(* that has at least as many elements as the degree is Galois, the degree    *)
(* is the number of the elements of s, and s is the whole Galois group.      *)
(* ------------------------------------------------------------------------- *)

let GALOIS_EXTENSION_FROM_AUTOMORPHISMS = prove
 (`!(h:A->B) k l s.
        finite_extension (k,l) h /\
        s SUBSET group_carrier (galois_group (k,l) h) /\
        extension_degree (k,l) h <= CARD s
        ==> galois_extension (k,l) h /\
            extension_degree (k,l) h = CARD s /\
            group_carrier (galois_group (k,l) h) = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] CARD_GALOIS_GROUP_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = group_carrier (galois_group (k:A ring,l:B ring) h)` THEN
  SUBGOAL_THEN `CARD (s:(B->B)->bool) <= CARD (G:(B->B)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD (s:(B->B)->bool) = CARD (G:(B->B)->bool) /\
    CARD G = extension_degree (k:A ring,l:B ring) h`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE
     `d <= a /\ a <= b /\ b <= d ==> a = b /\ b = d`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s:(B->B)->bool = G` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For coprime N and m, the residues d < N m prime to N m with d = 1 (mod N) *)
(* correspond to the residues prime to m by d |-> d MOD m (Chinese remainder *)
(* theorem), so their number is phi(m).                                      *)
(* ------------------------------------------------------------------------- *)

let CARD_COPRIME_CONG_ONE_EQ_PHI = prove
 (`!N m. ~(N = 0) /\ coprime(N,m)
         ==> FINITE {d | d < N * m /\ coprime(d,N * m) /\ (d == 1) (mod N)} /\
             CARD {d | d < N * m /\ coprime(d,N * m) /\ (d == 1) (mod N)} =
             phi m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d < N * m}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  ASM_CASES_TAC `m = 0` THENL
   [SUBGOAL_THEN
     `{d | d < N * m /\ coprime(d,N * m) /\ (d == 1) (mod N)} = {} /\
      {j | 0 < j /\ j <= m /\ coprime(j,m)} = {}`
     (fun th -> REWRITE_TAC[phi; th; CARD_CLAUSES]) THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; MULT_CLAUSES;
                    LT] THEN
    MESON_TAC[ARITH_RULE `~(0 < x /\ x <= 0)`];
    ALL_TAC] THEN
  REWRITE_TAC[PHI_ALT] THEN MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  EXISTS_TAC `\d:num. d MOD m` THEN
  EXISTS_TAC
   `\u:num. @x. coprime(x,N * m) /\ x < N * m /\
               (x == 1) (mod N) /\ (x == u) (mod m)` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(d MOD m,m)` ASSUME_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!x d m:num. (x == d) (mod m) /\ coprime(d,m) ==> coprime(x,m)`) THEN
      EXISTS_TAC `d:num` THEN REWRITE_TAC[CONG_MOD] THEN
      UNDISCH_TAC `coprime(d,N * m)` THEN SIMP_TAC[COPRIME_RMUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:num` THEN
    REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
      EXISTS_TAC `N * m` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONG_CHINESE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[CONG_SYM; CONG_TRANS];
        ASM_MESON_TAC[CONG_MOD; CONG_SYM; CONG_TRANS]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[CONG_SYM] THEN REWRITE_TAC[CONG_MOD]];
    X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `1`; `u:num`]
      CHINESE_REMAINDER_COPRIME_UNIQUE) THEN
    ASM_REWRITE_TAC[COPRIME_1; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE o CONJUNCT1) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CONG_MOD_LT]]);;

(* The representatives of the diamond operators that are trivial modulo M /  *)
(* q, for a prime q that divides M exactly once: they are q - 1 in number.   *)

let NORM_FREE_REPS_AT_CARD = prove
 (`!M q. prime q /\ q divides M /\ ~(q EXP 2 divides M)
         ==> FINITE (norm_free_reps_at M q) /\
             CARD (norm_free_reps_at M q) = q - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[norm_free_reps_at] THEN
  ABBREV_TAC `N = M DIV q` THEN
  SUBGOAL_THEN `M = N * q` SUBST_ALL_TAC THENL
   [EXPAND_TAC "N" THEN UNDISCH_TAC `q divides M` THEN
    REWRITE_TAC[DIVIDES_DIV_MULT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(N,q)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides N * q)` THEN
    REWRITE_TAC[EXP_2] THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(q EXP 2 divides 0 * q)` THEN
    REWRITE_TAC[MULT_CLAUSES; DIVIDES_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] CARD_COPRIME_CONG_ONE_EQ_PHI) THEN
  ASM_SIMP_TAC[PHI_PRIME]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphism <d> of the function field of X_1(M) over the     *)
(* rationals, for d prime to M, has the defining property.                   *)
(* ------------------------------------------------------------------------- *)

let IS_DIAMOND_AUT_DIAMOND_AUT = prove
 (`!M d. ~(M = 0) /\ coprime(d,M) ==> is_diamond_aut M d (diamond_aut M d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `d:num`] EXISTS_IS_DIAMOND_AUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[diamond_aut] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A ratio of two forms on Gamma_1(M) with integral q-expansions lies in the *)
(* function field of X_1(M) over the rationals, a subfield of the field of   *)
(* Laurent series, and so does its image under an automorphism of the field. *)
(* ------------------------------------------------------------------------- *)

let X1_FUNCTION_FIELD_RATIO_IN_CARRIER = prove
 (`!M (s:(((1->num)->real)#((1->num)->real)->bool)->
         ((1->num)->real)#((1->num)->real)->bool)
     w f r (pf:(1->num)->int) (pg:(1->num)->int).
     s IN group_carrier (galois_group (rational_field,x1_function_field M)
                          (laurent_const rational_field)) /\
     modular_form w (congruence_subgroup_1 M) f /\
         modular_form w (congruence_subgroup_1 M) r /\
     is_integral_qexp f pf /\ is_integral_qexp r pg /\
     ~(int_series_c rational_field pg =
       ring_0 (laurent_field rational_field))
     ==> ring_div (laurent_field rational_field)
           (int_series_c rational_field pf)
           (int_series_c rational_field pg) IN
         ring_carrier (x1_function_field M) /\
         ring_div (laurent_field rational_field)
           (int_series_c rational_field pf)
           (int_series_c rational_field pg) IN
         ring_carrier (laurent_field rational_field) /\
         s (ring_div (laurent_field rational_field)
              (int_series_c rational_field pf)
              (int_series_c rational_field pg)) IN
         ring_carrier (x1_function_field M) /\
         s (ring_div (laurent_field rational_field)
              (int_series_c rational_field pf)
              (int_series_c rational_field pg)) IN
         ring_carrier (laurent_field rational_field)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `x = ring_div (laurent_field rational_field)
          (int_series_c rational_field pf) (int_series_c rational_field pg)`
  THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (x1_function_field M)
        ==> z IN ring_carrier (laurent_field rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field; x1_function_field_c;
                QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:((1->num)->real)#((1->num)->real)->bool) IN
    ring_carrier (x1_function_field M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
    MP_TAC(ISPECL [`rational_field`; `congruence_subgroup_1 M`]
      QEXP_FUNCTION_FIELD_C_INT_FORM_RATIOS) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`w:num`; `f:complex->complex`; `r:complex->complex`;
      `pf:(1->num)->int`; `pg:(1->num)->int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:(((1->num)->real)#((1->num)->real)->bool)->
       ((1->num)->real)#((1->num)->real)->bool) x IN
    ring_carrier (x1_function_field M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_const rational_field`;
      `s:(((1->num)->real)#((1->num)->real)->bool)->
         ((1->num)->real)#((1->num)->real)->bool`;
      `rational_field`; `x1_function_field M`;
      `x:((1->num)->real)#((1->num)->real)->bool`]
     GALOIS_GROUP_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The value of a diamond automorphism at a ratio of two forms on Gamma_1(M) *)
(* with integral q-expansions: its image in the complex Laurent series is    *)
(* the ratio of the q-expansions of the two forms slashed by a matrix gm of  *)
(* Gamma_0(M) with upper left entry d.                                       *)
(* ------------------------------------------------------------------------- *)

let IS_DIAMOND_AUT_COEFFMAP_RATIO = prove
 (`!M d (s:(((1->num)->real)#((1->num)->real)->bool)->
           ((1->num)->real)#((1->num)->real)->bool)
     w f r (pf:(1->num)->int) (pg:(1->num)->int) gm.
     s IN group_carrier (galois_group (rational_field,x1_function_field M)
                          (laurent_const rational_field)) /\
     is_diamond_aut M d s /\
     modular_form w (congruence_subgroup_1 M) f /\
         modular_form w (congruence_subgroup_1 M) r /\
     is_integral_qexp f pf /\ is_integral_qexp r pg /\
     ~(int_series_c rational_field pg =
       ring_0 (laurent_field rational_field)) /\
     gm IN congruence_subgroup_0 M /\ (gm$1$1 == &d) (mod &M)
     ==> laurent_coeffmap (rational_field,complex_ring) Cx
          (s (ring_div (laurent_field rational_field)
                (int_series_c rational_field pf)
                (int_series_c rational_field pg))) =
         ring_div (laurent_field complex_ring)
          (slash_qexp_c w f gm) (slash_qexp_c w r gm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field complex_ring) /\
                field(laurent_field rational_field)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[LAURENT_FIELD; FIELD_COMPLEX_RING; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`w:num`; `f:complex->complex`; `r:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`; `gm:mat2`] o
   CONJUNCT2 o GEN_REWRITE_RULE I [is_diamond_aut]) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = ring_div (laurent_field rational_field)
          (int_series_c rational_field pf) (int_series_c rational_field pg)`
  THEN DISCH_THEN(LABEL_TAC "eq") THEN
  MP_TAC(ISPECL [`w:num`; `M:num`; `r:complex->complex`; `pg:(1->num)->int`;
                 `gm:mat2`] SLASH_QEXP_C_NZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `slash_qexp_c w f gm IN ring_carrier(laurent_field complex_ring) /\
    slash_qexp_c w r gm IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[slash_qexp_c; LAURENT_EMBED_QCOEFF_IN]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`;
    `s:(((1->num)->real)#((1->num)->real)->bool)->
       ((1->num)->real)#((1->num)->real)->bool`;
    `w:num`; `f:complex->complex`; `r:complex->complex`;
    `pf:(1->num)->int`; `pg:(1->num)->int`]
   X1_FUNCTION_FIELD_RATIO_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,complex_ring) Cx
     ((s:(((1->num)->real)#((1->num)->real)->bool)->
         ((1->num)->real)#((1->num)->real)->bool) x) IN
    ring_carrier(laurent_field complex_ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
                RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
    DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `laurent_field rational_field` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphism <d> with d = 1 (mod N) fixes the field of        *)
(* Gamma_1(N) INTER Gamma_0(M) over the rationals, for N dividing M: a       *)
(* matrix gm of Gamma_0(M) with upper left entry d lies in that group, so    *)
(* the forms f, g on it are invariant under gm and the image of the ratio of *)
(* their q-expansions is that ratio again.                                   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_FIXES_X1X0_FIELD = prove
 (`!M N d y.
     ~(M = 0) /\ N divides M /\ coprime(d,M) /\ (d == 1) (mod N) /\
     y IN ring_carrier (x1x0_function_field_c rational_field N M)
     ==> diamond_aut M d y = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rational_field`; `congruence_subgroup_1 M`; `congruence_subgroup_1 N INTER
    congruence_subgroup_0 M`;
    `diamond_aut M d`] QEXP_FIELD_AUT_FIXES_SUBFIELD) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `y IN ring_carrier (x1x0_function_field_c rational_field N M)` THEN
    REWRITE_TAC[x1x0_function_field_c]] THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD;
              REWRITE_RULE[x1_function_field; x1_function_field_c]
                DIAMOND_AUT_IN_GALOIS_GROUP] THEN
  ASM_SIMP_TAC[GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0] THEN
  REWRITE_TAC[INT_FORM_RATIOS_C; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((1->num)->real)#((1->num)->real)->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `r:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))))))))) THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `gm IN
      congruence_subgroup_1 N INTER congruence_subgroup_0 M` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER] THEN
    UNDISCH_TAC `((gm:mat2)$1$1 == &d) (mod &M)` THEN
    UNDISCH_TAC `gm IN congruence_subgroup_0 M` THEN
    UNDISCH_TAC `(d == 1) (mod N)` THEN
    UNDISCH_TAC `N divides M` THEN
    REWRITE_TAC[num_congruent; num_divides] THEN
    SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2; IN_GAMMA1;
                RING_MAT2_COMPONENT]
    THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_form w (congruence_subgroup_1 M) f /\
       modular_form w (congruence_subgroup_1 M) r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC MODULAR_FORM_MULT_SUBSET THEN
    EXISTS_TAC `congruence_subgroup_1 N INTER congruence_subgroup_0 M` THEN
    ASM_SIMP_TAC[GSYM MODULAR_FORM_ALT; GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane ==> modular_slash (&w) gm f z = f z) /\
    (!z. z IN upper_halfplane ==> modular_slash (&w) gm r z = r z)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `modular_form w
    (congruence_subgroup_1 N INTER congruence_subgroup_0 M) r` THEN
    UNDISCH_TAC `modular_form w
        (congruence_subgroup_1 N INTER congruence_subgroup_0 M) f` THEN
    REWRITE_TAC[MODULAR_FORM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `d:num`; `diamond_aut M d`; `w:num`; `f:complex->complex`;
    `r:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`;
    `gm:mat2`] IS_DIAMOND_AUT_COEFFMAP_RATIO) THEN
  ASM_SIMP_TAC[DIAMOND_AUT_IN_GALOIS_GROUP; IS_DIAMOND_AUT_DIAMOND_AUT] THEN
  SUBGOAL_THEN
   `slash_qexp_c w f gm =
    laurent_embed complex_ring (\m:1->num. qcoefficient (&1) f (m one)) /\
    slash_qexp_c w r gm =
    laurent_embed complex_ring (\m:1->num. qcoefficient (&1) r (m one))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[slash_qexp_c] THEN CONJ_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN AP_THM_TAC THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `r:complex->complex`;
                 `pf:(1->num)->int`; `pg:(1->num)->int`]
    LAURENT_COEFFMAP_CX_INTEGRAL_RATIO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `diamond_aut M d`; `w:num`; `f:complex->complex`;
    `r:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]
   X1_FUNCTION_FIELD_RATIO_IN_CARRIER) THEN
  ASM_REWRITE_TAC[DIAMOND_AUT_IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
              RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphism over a field k with a homomorphism h from the    *)
(* rationals, in terms of the fields of q-expansions: it lies in the Galois  *)
(* group of the field of Gamma_1(M) over k and commutes with the coefficient *)
(* map of h (the facts DIAMOND_AUT_BAR_IN_GALOIS_GROUP of                    *)
(* FLT/xhdiamondcomm.ml and the third clause of G6D_DIAMOND_AUT_BAR_FACTS    *)
(* of FLT/mg_g6_dict_dcomm.ml in this form, from                             *)
(* BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C).                                   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_BAR_QEXP_BASE_CHANGE = prove
 (`!(k:B ring) (h:real->B) M d.
     field k /\ ring_homomorphism (rational_field,k) h
     ==> diamond_aut_bar k h M d IN
         group_carrier
          (galois_group (k,qexp_function_field_c k (congruence_subgroup_1 M))
                        (laurent_const k)) /\
         (!y. y IN ring_carrier
                    (qexp_function_field_c rational_field
                     (congruence_subgroup_1 M))
              ==> diamond_aut_bar k h M d
                    (laurent_coeffmap (rational_field,k) h y) =
                  laurent_coeffmap (rational_field,k) h
                    (diamond_aut M d y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`; `diamond_aut M
          d`]
    BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[x1_function_field; x1_function_field_c]
                   DIAMOND_AUT_IN_GALOIS_GROUP] THEN
  ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  REWRITE_TAC[diamond_aut_bar; x1_function_field; x1_function_field_c;
              is_base_change_aut_of]);;

(* ------------------------------------------------------------------------- *)
(* The same over a field k with a homomorphism from the rationals: the       *)
(* ratios of forms over k are the images of the ratios over the rationals    *)
(* under the coefficient map, with which the diamond automorphism commutes.  *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_BAR_FIXES_X1X0_FIELD = prove
 (`!(k:B ring) (h:real->B) M N d y.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ N divides M /\ coprime(d,M) /\ (d == 1) (mod N) /\
     y IN ring_carrier
           (laurent_base_change (rational_field,k) h
              (x1x0_function_field_c rational_field N M))
     ==> diamond_aut_bar k h M d y = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_QEXP_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc")) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `congruence_subgroup_1 M`; `congruence_subgroup_1 N INTER
    congruence_subgroup_0 M`;
    `diamond_aut_bar (k:B ring) h M d`] QEXP_FIELD_AUT_FIXES_SUBFIELD) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `y IN ring_carrier
            (laurent_base_change (rational_field,k) (h:real->B)
               (x1x0_function_field_c rational_field N M))` THEN
    ASM_SIMP_TAC[x1x0_function_field_c;
                 LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]] THEN
  ASM_SIMP_TAC[GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0] THEN
  MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`;
                 `congruence_subgroup_1 N INTER congruence_subgroup_0 M`]
    LAURENT_COEFFMAP_INT_FORM_RATIOS_C) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x0:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
         [`rational_field`; `congruence_subgroup_1 N INTER
          congruence_subgroup_0 M`]
    QEXP_FIELD_LAURENT_BASICS) THEN
  REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x0 IN ring_carrier
           (qexp_function_field_c rational_field
            (congruence_subgroup_1 N INTER congruence_subgroup_0 M))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x0 IN
       ring_carrier
           (qexp_function_field_c rational_field (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
           [`rational_field`; `congruence_subgroup_1 N INTER
            congruence_subgroup_0 M`; `congruence_subgroup_1 M`]
      QEXP_FUNCTION_FIELD_C_MONO) THEN
    ASM_SIMP_TAC[GAMMA1_SUBSET_GAMMA1_INTER_GAMMA0] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "bc" (fun th -> ASM_SIMP_TAC[th]) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC DIAMOND_AUT_FIXES_X1X0_FIELD THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[x1x0_function_field_c]);;

(* So <d> with d = 1 (mod N) lies in the Galois group of the field of        *)
(* X_1(M) over the field of Gamma_1(N) INTER Gamma_0(M).                     *)

let DIAMOND_AUT_BAR_IN_GALOIS_GROUP_X1X0 = prove
 (`!(k:B ring) (h:real->B) M N d.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ N divides M /\ coprime(d,M) /\ (d == 1) (mod N)
     ==> diamond_aut_bar k h M d IN
         group_carrier
          (galois_group
            (laurent_base_change (rational_field,k) h
               (x1x0_function_field_c rational_field N M),
             x1_function_field_bar k h M) I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_QEXP_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
  ASM_SIMP_TAC[x1_function_field_bar; x1_function_field;
               x1_function_field_c;
               LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC DIAMOND_AUT_BAR_FIXES_X1X0_FIELD THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two diamond automorphisms <d>, <d'> that agree on the function field of   *)
(* X_1(M) over the rationals have d = d' or d = -d' (mod M). Otherwise take  *)
(* gm, gm' in Gamma_0(M) with upper left entries d, d' and R = gm' gm^-1:    *)
(* its lower right entry is not +-1 (mod M), so there are forms f, g on      *)
(* Gamma_1(M) such that f, g, f|R, g|R have integral q-expansions and the    *)
(* ratios (f|R)^/(g|R)^ and (f)^/(g)^ differ; but <d> takes at the first     *)
(* the value ((f|R)|gm)^/((g|R)|gm)^ = (f|gm')^/(g|gm')^, which is the value *)
(* of <d'> at the second.                                                    *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_EQ_IMP_CONG =
  let ent_tac =
    EXPAND_TAC "R" THEN
    UNDISCH_TAC `((gm':mat2)$1$1 == &d') (mod &M)` THEN
    UNDISCH_TAC `gm' IN congruence_subgroup_0 M` THEN
    UNDISCH_TAC `((gm:mat2)$1$1 == &d) (mod &M)` THEN
    UNDISCH_TAC `gm IN congruence_subgroup_0 M` THEN
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_ADD] THEN
    SPEC_TAC(`gm':mat2`,`gm':mat2`) THEN SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT;
                mat2_adj;
                INTEGER_MATRIX_MUL_MAT2] THEN
    CONV_TAC INTEGER_RULE in
  prove
 (`!M d d'.
     ~(M = 0) /\ coprime(d,M) /\ coprime(d',M) /\
     (!y. y IN ring_carrier (x1_function_field M)
          ==> diamond_aut M d y = diamond_aut M d' y)
     ==> (d == d') (mod M) \/ (d + d' == 0) (mod M)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "ptw") THEN
  ASM_CASES_TAC `M = 1` THENL [ASM_REWRITE_TAC[CONG_MOD_1]; ALL_TAC] THEN
  ASM_CASES_TAC `(d == d') (mod M)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(d + d' == 0) (mod M)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`M:num`; `d:num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`M:num`; `d':num`] GAMMA0_EXISTS_MAT2_A_CONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `gm':mat2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `(R:mat2) = ring_matrix_mul integer_ring gm' (mat2_adj gm)` THEN
  SUBGOAL_THEN
   `~(((R:mat2)$2$2 == &1) (mod &M)) /\ ~((R$2$2 == -- &1) (mod &M))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~((d == d') (mod M))`;
      UNDISCH_TAC `~((d + d' == 0) (mod M))`] THEN
    REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN ent_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN `R IN congruence_subgroup_0 M` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC GAMMA0_MUL THEN
    ASM_SIMP_TAC[GAMMA0_ADJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring (R:mat2) (gm:mat2) =
      gm'` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    SUBGOAL_THEN `ring_matrix_mul integer_ring (mat2_adj gm) gm =
        ring_matrix_1 integer_ring` SUBST1_TAC THENL
     [MATCH_MP_TAC MAT2_MUL_ADJ_LEFT THEN
      UNDISCH_TAC `gm IN congruence_subgroup_0 M` THEN
      SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                  INTEGER_MATRIX_DET_MAT2] THEN SIMP_TAC[];
      REWRITE_TAC[INTEGER_MATRIX_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ring_matrix_det integer_ring (R:mat2) /\
      &0 < ring_matrix_det integer_ring (gm:mat2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GAMMA0_DET_POS THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `is_diamond_aut M d (diamond_aut M d) /\
    is_diamond_aut M d' (diamond_aut M d')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IS_DIAMOND_AUT_DIAMOND_AUT]; ALL_TAC] THEN
  SUBGOAL_THEN `1 < M` ASSUME_TAC THENL
   [UNDISCH_TAC `~(M = 1)` THEN UNDISCH_TAC `~(M = 0)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `M:num`; `{1}:num->bool`; `R:mat2`]
    EXISTS_INT_SERIES_C_MUL_NE_SLASH_OF_GAMMA0_UNITS_NOT_MEM) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; ZMOD_UNIT_SUBGROUP_TRIVIAL; IN_SING;
                  FORALL_UNWIND_THM2; UNWIND_THM2; GAMMAH_TRIVIAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `r:complex->complex` (X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `r1:complex->complex` (X_CHOOSE_THEN `pf:(1->num)->int`
   (X_CHOOSE_THEN `pg:(1->num)->int` (X_CHOOSE_THEN `pf1:(1->num)->int`
   (X_CHOOSE_THEN `pg1:(1->num)->int` STRIP_ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN
   `slash_qexp_c w f1 gm = slash_qexp_c w f gm' /\
    slash_qexp_c w r1 gm = slash_qexp_c w r gm'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[slash_qexp_c] THEN CONJ_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN AP_THM_TAC THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    UNDISCH_THEN `ring_matrix_mul integer_ring (R:mat2) (gm:mat2) =
        gm'` (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[SLASH_MUL] THEN MATCH_MP_TAC SLASH_UHP_EQ THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `d:num`; `diamond_aut M d`; `w:num`; `f1:complex->complex`;
    `r1:complex->complex`; `pf1:(1->num)->int`; `pg1:(1->num)->int`;
    `gm:mat2`] IS_DIAMOND_AUT_COEFFMAP_RATIO) THEN
  MP_TAC(ISPECL
   [`M:num`; `d':num`; `diamond_aut M d'`; `w:num`; `f:complex->complex`;
    `r:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`;
    `gm':mat2`] IS_DIAMOND_AUT_COEFFMAP_RATIO) THEN
  ASM_REWRITE_TAC[DIAMOND_AUT_IN_GALOIS_GROUP] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    ASSUME_TAC(TRANS th2 (SYM th1)))) THEN
  MP_TAC(ISPECL
   [`M:num`; `diamond_aut M d`; `w:num`; `f1:complex->complex`;
    `r1:complex->complex`; `pf1:(1->num)->int`; `pg1:(1->num)->int`]
   X1_FUNCTION_FIELD_RATIO_IN_CARRIER) THEN
  ASM_REWRITE_TAC[DIAMOND_AUT_IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `diamond_aut M d`; `w:num`; `f:complex->complex`;
    `r:complex->complex`; `pf:(1->num)->int`; `pg:(1->num)->int`]
   X1_FUNCTION_FIELD_RATIO_IN_CARRIER) THEN
  ASM_REWRITE_TAC[DIAMOND_AUT_IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_div (laurent_field rational_field)
      (int_series_c rational_field pf1) (int_series_c rational_field pg1) =
    ring_div (laurent_field rational_field)
      (int_series_c rational_field pf) (int_series_c rational_field pg)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`diamond_aut M d`; `ring_carrier (x1_function_field M)`]
      PERMUTES_INJECTIVE) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`M:num`; `d:num`] DIAMOND_AUT_IN_GALOIS_GROUP) THEN
      SIMP_TAC[IN_GALOIS_GROUP];
      DISCH_THEN(fun th -> GEN_REWRITE_TAC I [GSYM th])] THEN
    MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
                RING_HOMOMORPHISM_RATIONAL_COMPLEX_CX] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "ptw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (laurent_field rational_field)` ASSUME_TAC THENL
   [SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_DIV_EQ_CROSS; INT_SERIES_C_IN_CARRIER;
               FIELD_RATIONAL_FIELD] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `~(ring_mul (laurent_field rational_field)
        (int_series_c rational_field pf) (int_series_c rational_field pg1) =
      ring_mul (laurent_field rational_field)
        (int_series_c rational_field pg) (int_series_c rational_field pf1))`
  THEN REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_MUL_SYM THEN
  SIMP_TAC[INT_SERIES_C_IN_CARRIER; FIELD_RATIONAL_FIELD]);;

(* The same over a field k with a homomorphism h from the rationals: the     *)
(* diamond automorphisms over k commute with the coefficient map of h, which *)
(* is injective.                                                             *)

let DIAMOND_AUT_BAR_EQ_IMP_CONG = prove
 (`!(k:B ring) (h:real->B) M d d'.
     field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
     coprime(d,M) /\ coprime(d',M) /\
     (!y. y IN ring_carrier (x1_function_field_bar k h M)
          ==> diamond_aut_bar k h M d y = diamond_aut_bar k h M d' y)
     ==> (d == d') (mod M) \/ (d + d' == 0) (mod M)`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "ptw") THEN
  MATCH_MP_TAC DIAMOND_AUT_EQ_IMP_CONG THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((1->num)->real)#((1->num)->real)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (x1_function_field M)
        ==> z IN ring_carrier (laurent_field rational_field)`
  (LABEL_TAC "sub") THENL
   [REWRITE_TAC[x1_function_field; x1_function_field_c;
                QEXP_FUNCTION_FIELD_C] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (rational_field,k) (h:real->B) y IN
    ring_carrier (x1_function_field_bar k h M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `laurent_field rational_field` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_COEFFMAP; FIELD_RATIONAL_FIELD];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "ptw" (MP_TAC o SPEC
   `laurent_coeffmap (rational_field,k) (h:real->B) y`) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`]
    DIAMOND_AUT_BAR_QEXP_BASE_CHANGE) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d':num`]
    DIAMOND_AUT_BAR_QEXP_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[GSYM x1_function_field_c; GSYM x1_function_field] THEN
  DISCH_THEN(MP_TAC o SPEC `y:((1->num)->real)#((1->num)->real)->bool` o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `y:((1->num)->real)#((1->num)->real)->bool` o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN USE_THEN "sub" MATCH_MP_TAC THEN
  MATCH_MP_TAC DIAMOND_AUT_IN_X1_FUNCTION_FIELD THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The representatives d < M prime to M with d = 1 (mod M / q): for 3 <= M / *)
(* q their diamond automorphisms over k are distinct (two of them with d =   *)
(* -d' (mod M) would give 2 = 0 (mod M / q)).                                *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_BAR_INJECTIVE_ON_NORM_FREE_REPS = prove
 (`!(k:B ring) (h:real->B) M q d d'.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ q divides M /\ 3 <= M DIV q /\
     d IN norm_free_reps_at M q /\ d' IN norm_free_reps_at M q /\
     diamond_aut_bar k h M d = diamond_aut_bar k h M d'
     ==> d = d'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[norm_free_reps_at; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `d:num`; `d':num`]
    DIAMOND_AUT_BAR_EQ_IMP_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M DIV q) divides 2` MP_TAC THENL
   [SUBGOAL_THEN `(M DIV q) divides M` MP_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_DIV_SELF]; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC
     [`(d + d' == 0) (mod M)`; `(d' == 1) (mod (M DIV q))`;
      `(d == 1) (mod (M DIV q))`] THEN
    SPEC_TAC(`M DIV q`,`n:num`) THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `3 <= M DIV q` THEN
    SPEC_TAC(`M DIV q`,`n:num`) THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The field of X_1(M) over the field of Gamma_1(M / q) INTER Gamma_0(M),    *)
(* for a prime q that divides M exactly once and 3 <= M / q, over a field k  *)
(* with a homomorphism from the rationals: IF the extension is finite of     *)
(* degree at most q - 1, then it is Galois of degree q - 1 and its Galois    *)
(* group consists of the q - 1 distinct diamond automorphisms <d>, d = 1     *)
(* (mod M / q). (These lie in the group, they are distinct, and a finite     *)
(* extension has at most as many automorphisms as its degree.)               *)
(* ------------------------------------------------------------------------- *)

let X1X0_GALOIS_OF_DEGREE_LE = prove
 (`!(k:B ring) (h:real->B) M q.
     field k /\ ring_homomorphism (rational_field,k) h /\
     ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
     3 <= M DIV q /\
     finite_extension
      (laurent_base_change (rational_field,k) h
         (x1x0_function_field_c rational_field (M DIV q) M),
       x1_function_field_bar k h M) I /\
     extension_degree
      (laurent_base_change (rational_field,k) h
         (x1x0_function_field_c rational_field (M DIV q) M),
       x1_function_field_bar k h M) I <= q - 1
     ==> galois_extension
          (laurent_base_change (rational_field,k) h
             (x1x0_function_field_c rational_field (M DIV q) M),
           x1_function_field_bar k h M) I /\
         extension_degree
          (laurent_base_change (rational_field,k) h
             (x1x0_function_field_c rational_field (M DIV q) M),
           x1_function_field_bar k h M) I = q - 1 /\
         group_carrier
          (galois_group
            (laurent_base_change (rational_field,k) h
               (x1x0_function_field_c rational_field (M DIV q) M),
             x1_function_field_bar k h M) I) =
         IMAGE (diamond_aut_bar k h M) (norm_free_reps_at M q) /\
         (!d d'. d IN norm_free_reps_at M q /\
                 d' IN norm_free_reps_at M q /\
                 diamond_aut_bar k h M d = diamond_aut_bar k h M d'
                 ==> d = d')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `fd = laurent_base_change (rational_field,k) (h:real->B)
           (x1x0_function_field_c rational_field (M DIV q) M)` THEN
  ABBREV_TAC `fm = x1_function_field_bar (k:B ring) h M` THEN
  SUBGOAL_THEN
   `!d d'. d IN norm_free_reps_at M q /\ d' IN norm_free_reps_at M q /\
           diamond_aut_bar (k:B ring) h M d = diamond_aut_bar k h M d'
           ==> d = d'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `d:num`;
                   `d':num`] DIAMOND_AUT_BAR_INJECTIVE_ON_NORM_FREE_REPS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`M:num`; `q:num`] NORM_FREE_REPS_AT_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD (IMAGE (diamond_aut_bar (k:B ring) h M) (norm_free_reps_at M q)) =
    q - 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`diamond_aut_bar (k:B ring) h M`; `norm_free_reps_at M q`]
      CARD_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:(((1->num)->B)#((1->num)->B)->bool)->
       ((1->num)->B)#((1->num)->B)->bool`;
    `fd:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `fm:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `IMAGE (diamond_aut_bar (k:B ring) h M) (norm_free_reps_at M q)`]
   GALOIS_EXTENSION_FROM_AUTOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `d:num` THEN
  REWRITE_TAC[norm_free_reps_at; IN_ELIM_THM] THEN STRIP_TAC THEN
  MAP_EVERY EXPAND_TAC ["fd"; "fm"] THEN
  MATCH_MP_TAC DIAMOND_AUT_BAR_IN_GALOIS_GROUP_X1X0 THEN
  ASM_SIMP_TAC[DIVIDES_DIV_SELF]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ig_fd_diam_saved_interface;;
type_invention_error := mg_ig_fd_diam_saved_tie;;
