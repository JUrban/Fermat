(* ========================================================================= *)
(* Modularity lifting, the automorphic side: A POINT OF THE HECKE RING OF A  *)
(* TAYLOR-WILES LEVEL IS NEW AT A PRIME v WHEN THE MODULE OF THE LEVEL N / v *)
(* IS ZERO.                                                                  *)
(*                                                                           *)
(* The Taylor-Wiles data (the notation of FLT/ml_aut_repchi_ring.ml and      *)
(* ml_aut_repchi_form.ml): a level N, a set Tp of primes dividing N exactly  *)
(* once, a Taylor-Wiles set Q, L = cohcarrier_tw_level N Q, the group H =    *)
(* cohcarrier_tw_units p L (Tp UNION Q), the system th, the localized module *)
(* of the level with its Hecke ring TT and the operators hop t of ALL the    *)
(* generators t (T_l or U_l at INL l, the diamond at INR d); the trace ring  *)
(* Tr inside TT. The setting is the common antecedent of the two files       *)
(* without its last three conjuncts.                                         *)
(*                                                                           *)
(*   ML_TW_NEW_AT  for a prime v of sp that divides N exactly once: if the   *)
(*      Taylor-Wiles module of the data (N DIV v, Tp DELETE v), localized at *)
(*      the same system, is zero, then every point x of TT (a ring           *)
(*      homomorphism into a complete discrete valuation ring a of            *)
(*      characteristic 0) that is 1 on the diamonds at v carries a           *)
(*      normalized newform f of weight 2 and of a level M with v || M, the   *)
(*      primes of M dividing L, and a ring homomorphism io of the ring of    *)
(*      its coefficients away from sp and L into a with io(a_l(f)) = x(<d>)  *)
(*      x(T_l) for every unit class d with d d l in H (the twisted traces).  *)
(*   ML_TW_POINT_NEW_AT  the instance at a prime v0 of Tp: the module M1 of  *)
(*      the data (N DIV v0, Tp DELETE v0) with the trivial character is      *)
(*      zero, and x is 1 on the diamonds at Tp.                              *)
(*   ML_IA_PN  the instance at v = p for the points of the trace ring, in    *)
(*      the full setting: if p divides N exactly once and the module of      *)
(*      level N DIV p is zero, every point carries a newform new at p.       *)
(*                                                                           *)
(* How the proofs go. A point of TT has an eigenclass z of all the Hecke     *)
(* operators over a field kx of characteristic 0 (MLREP_POINT_EIGENCLASS).   *)
(* Its twisted system is a point y of the Hecke algebra of Gamma_0(L prod    *)
(* vp) (MLRPB_TWIST_CORE), vp the set of the primes where the character of   *)
(* the point is ramified: v is not in vp. By MLPT_POINT_OLD_OR_NEW at v the  *)
(* point y is new at v, which is the statement, or old at v. In the old case *)
(* y gives a parabolic class of a level prime to v with the twisted          *)
(* eigenvalues, and the eigen-system of z goes down to the level L / v       *)
(* (MLNW_FIELD_CLASS): the classes are moved to the complex numbers through  *)
(* the algebraic elements of kx; there the eigenform of z is a combination   *)
(* of dilations of its newform, whose level is prime to v because its twist  *)
(* is the newform of the old point (strong multiplicity one), so the form is *)
(* h1(z) + h2(v z) with forms of level L / v; a common eigenform of level    *)
(* L / v with the same eigenvalues exists (MLNW_LEVEL_LOWER_EIGENFORM), and  *)
(* its period class is not zero because the period map is injective on cusp  *)
(* forms (MLNW_PERIOD_INJECTIVE). The class of level L / v so found is an    *)
(* eigenvector of all the operators of the lower level with a system that    *)
(* is the localized one, since TT is local with residue values th            *)
(* (MLNW_POINT_EVAL), so the localized module of the data (N DIV v, Tp       *)
(* DELETE v) is not zero (MLNW_LOCALIZED_NONZERO): a contradiction. For the  *)
(* trace ring the point is first extended to TT (MLNW_POINT_EXTENSION: lying *)
(* over). The theorems are proved with the Hecke ring and the operators as   *)
(* variables (MLNW_OLD_ABSTRACT, MLNW_MAIN_ABSTRACT) and then in the         *)
(* concrete notation.                                                        *)
(*                                                                           *)
(* The first sections have general lemmas: the period map of cusp forms of   *)
(* weight 2 is injective; forms that are old at a prime; a character trivial *)
(* on the residues = 1 modulo L1 comes from a character modulo L1;           *)
(* eigenclasses over fields; points of prime ideals and of subrings. The     *)
(* statements on the Taylor-Wiles data are built from pieces of text         *)
(* (mlnw_setting, ..), as in the two files named above.                      *)
(* ========================================================================= *)

(* Loading. The needs lines with the reason for each; no file of the         *)
(* closure is read twice. Before every line the numeral priorities are set   *)
(* so that every file is read under the priorities of a fresh load of the    *)
(* line that brings it.                                                      *)

let ml_aut_newat_saved_tie = !type_invention_error;;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
(* MLRPB_TWIST_CORE, MLRPB_CORE_CHARACTER, MLRPB_COMPLEX_CHARACTER,         *)
(* MLRPB_ALGEBRAIC_EMBEDDING, MLRPB_POINT_SYSTEM, MLRPB_TW_UNITS, ..;       *)
(* through it FLT/ml_aut_repchi_ring.ml (MLREP_RING_AT, MLREP_              *)
(* DIAMONDS_AT, MLREP_TW_NONZERO), ml_aut_repchi_class.ml (MLREP_POINT_     *)
(* EIGENCLASS), ml_aut_point.ml (MLPT_POINT_OLD_OR_NEW, MLPT_EIGENCLASS_OF_ *)
(* POINT), ml_aut_chi.ml (MLCHI_EIGENFORM_CHI, MLCHI_EIGEN_DESCENT_DIA),    *)
(* ml_aut_chiperiod.ml (ml_period_hom, MLCHP_PERIOD_HOM_PARABOLIC),         *)
(* ml_aut_lift.ml (MLLIFT_HECKEDATA_EIGENVECTOR) and ml_q_iacore.ml         *)
(* (ML_IAC_RA81_TW_FREE_ZERO, ML_IAC_RA81_STEPC_F0, ML_IAC_RA82_TW_SIDE)    *)
needs "FLT/ml_aut_repchi_form.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
(* CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS (an eigenfunction is a *)
(* combination of dilations of a newform), HECKE_NEWFORMS_STRONG_           *)
(* MULTIPLICITY_ONE_PRIMES, HECKE_NEWFORMS_DILATION_CUSP_FORMS_CHARACTER    *)
needs "Modular/newform_basis.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
(* MODULAR_TWIST_CUSP_FORMS_CHARACTER, HECKE_OPERATOR_LEVEL_MODULAR_TWIST_  *)
(* EIGEN (the twist of an eigenform); through it Sieve/characters.ml        *)
(* (PRIMITIVE_CHARACTER_EXISTS)                                             *)
needs "Modular/twists.ml";;
needs "FLT/iatwfreedirect.ml";;
needs "FLT/iatwcoinvdirect.ml";;
needs "100/dirichlet_lemmas.ml";;
type_invention_error := true;;

let ml_aut_newat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Two tactics. ASM_REWRITE_TAC without the assumptions of the given labels, *)
(* and an instance of a labelled assumption put in front of the goal and     *)
(* simplified by the OTHER assumptions (the assumption itself would rewrite  *)
(* its instance to T).                                                       *)
(* ------------------------------------------------------------------------- *)

let MLNW_ASM_REWRITE_BUT labs ths (asl,w) =
  REWRITE_TAC
   (map snd (filter (fun (s,_) -> not(mem s labs)) asl) @ ths) (asl,w);;

let MLNW_USE_TAC lab rule ths =
  USE_THEN lab (MP_TAC o rule) THEN MLNW_ASM_REWRITE_BUT [lab] ths;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* The divisibility of natural numbers, unfolded (the name "divides" of the  *)
(* definition is bound again by other files).                                *)

let MLNW_DIVIDES = prove
 (`!a b:num. a divides b <=> ?x. b = a * x`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `b DIV a` THEN
    ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM];
    DISCH_THEN(X_CHOOSE_THEN `x:num` SUBST1_TAC) THEN
    CONV_TAC NUMBER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The period map of the cusp forms of weight 2 on a subgroup G of finite    *)
(* index of the modular group is injective: if all periods of h along the    *)
(* elements of G vanish then h = 0. (The primitive P of h is then invariant  *)
(* under G, it is bounded at every cusp because h decays exponentially       *)
(* there and P is periodic, so P is a modular form of weight 0 on G, hence   *)
(* constant.)                                                                *)
(* ------------------------------------------------------------------------- *)

(* The primitive of a form with vanishing periods is invariant. *)

let MLNW_CPRIM_INVARIANT = prove
 (`!(G:int^2^2->bool) (h:complex->complex).
        G SUBSET group_carrier modular_group /\
        h holomorphic_on upper_halfplane /\
        (!x z. x IN G /\ z IN upper_halfplane
               ==> modular_slash (&2) x h z = h z) /\
        (!x. x IN G ==> eperiod h x = Cx(&0))
        ==> !x z. x IN G /\ z IN upper_halfplane
                  ==> cprim h (fractional_linear x z) = cprim h z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:int^2^2` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. cprim h (fractional_linear (x:int^2^2) w) - cprim h w`;
    `upper_halfplane`] HAS_COMPLEX_DERIVATIVE_ZERO_CONNECTED_CONSTANT) THEN
  REWRITE_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `Cx(&0) = modular_slash (&2) (x:int^2^2) h w - h w`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_SUB_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC CPRIM_SLASH_HAS_DERIVATIVE THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`h:complex->complex`; `w:complex`] CPRIM_AT) THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THEN
  SUBGOAL_THEN `c = Cx(&0)` SUBST_ALL_TAC THENL
   [USE_THEN "c" (MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM eperiod] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MLNW_USE_TAC "c" (SPEC `z:complex`) [] THEN
  CONV_TAC COMPLEX_RING);;

(* A holomorphic function on a half-plane b <= Im z whose derivative decays  *)
(* like exp(-Im z / c) differs from its value on the line Im z = b by at     *)
(* most B c (the substitution z = x0 + i b - i c log u makes the derivative  *)
(* bounded on a convex set).                                                 *)

let MLNW_VERTICAL_BOUND = prove
 (`!(Fc:complex->complex) (f':complex->complex) B b c.
        &0 < c /\ &0 <= b /\ &0 <= B /\
        (!z. b <= Im z
             ==> (Fc has_complex_derivative f' z) (at z) /\
                 norm(f' z) <= B * exp(--(Im z / c)))
        ==> !z. b <= Im z
                ==> norm(Fc z - Fc(Cx(Re z) + ii * Cx b)) <= B * c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "der")))) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `exp(--((Im z - b) / c)) <= &1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> --x <= &0`) THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `zf = \u. (Cx(Re z) + ii * Cx b) - ii * Cx c * clog u` THEN
  MP_TAC(ISPECL
   [`(Fc:complex->complex) o (zf:complex->complex)`;
    `\u. (f':complex->complex) (zf u) * (Cx(&0) - ii * Cx c * inv u)`;
    `{u | Re u > &0} INTER cball(Cx(&0),&1)`; `B * c:real`]
   COMPLEX_DIFFERENTIABLE_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[CONVEX_INTER; CONVEX_HALFSPACE_RE_GT; CONVEX_CBALL];
      ALL_TAC] THEN
    X_GEN_TAC `u:complex` THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; COMPLEX_IN_CBALL_0; real_gt] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(u = Cx(&0))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `&0 < Re(Cx(&0))` THEN
      REWRITE_TAC[RE_CX; REAL_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < norm(u:complex)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_NORM_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `Im((zf:complex->complex) u) = b - c * log(norm u)`
    (LABEL_TAC "imz") THENL
     [EXPAND_TAC "zf" THEN
      ASM_SIMP_TAC[IM_ADD; IM_SUB; IM_MUL_II; IM_CX; RE_CX; RE_MUL_CX;
                   RE_CLOG] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `log(norm(u:complex)) <= &0` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN
      ASM_SIMP_TAC[EXP_LOG; REAL_EXP_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `b <= Im((zf:complex->complex) u)` ASSUME_TAC THENL
     [USE_THEN "imz" SUBST1_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= c * --l ==> b <= b - c * l`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "der" (MP_TAC o SPEC `(zf:complex->complex) u`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      EXPAND_TAC "zf" THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_CONST] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CLOG THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm((f':complex->complex) (zf (u:complex))) <= B * norm u`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
       `x <= B * e ==> B * e <= B * n ==> x <= B * n`)) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `--(Im((zf:complex->complex) u) / c) = log(norm u) + --(b / c)`
      SUBST1_TAC THENL
       [USE_THEN "imz" SUBST1_TAC THEN UNDISCH_TAC `&0 < c` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_EXP_ADD] THEN ASM_SIMP_TAC[EXP_LOG] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> --x <= &0`) THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_SUB_LZERO; NORM_NEG;
                COMPLEX_NORM_II; COMPLEX_NORM_CX; COMPLEX_NORM_INV;
                REAL_MUL_LID] THEN
    TRANS_TAC REAL_LE_TRANS
     `(B * norm(u:complex)) * abs c * inv(norm u)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_ABS_POS; REAL_LE_INV_EQ; NORM_POS_LE];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < c ==> abs c = c`] THEN
      UNDISCH_TAC `&0 < norm(u:complex)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`Cx(exp(--((Im z - b) / c)))`; `Cx(&1)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; COMPLEX_IN_CBALL_0; real_gt;
                    RE_CX; COMPLEX_NORM_CX; REAL_ABS_EXP; REAL_EXP_POS_LT;
                    REAL_ABS_NUM; REAL_LT_01; REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `(zf:complex->complex) (Cx(&1)) = Cx(Re z) + ii * Cx b /\
    zf (Cx(exp(--((Im z - b) / c)))) = z`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "zf" THEN
    REWRITE_TAC[CLOG_1; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
    SIMP_TAC[GSYM CX_LOG; REAL_EXP_POS_LT; LOG_EXP] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; RE_SUB; IM_ADD; IM_SUB; RE_MUL_II;
                IM_MUL_II; RE_CX; IM_CX; RE_MUL_CX; IM_MUL_CX] THEN
    UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= bc ==> x <= y ==> x <= bc`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < e /\ e <= &1 ==> abs(e - &1) <= &1`) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT]);;

(* The primitive of a cusp form of weight 2 with vanishing periods is        *)
(* bounded at every cusp.                                                    *)

let MLNW_CPRIM_BOUNDED_CUSP = prove
 (`!(G:int^2^2->bool) (h:complex->complex) (g:int^2^2).
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        h IN cusp_forms (&2) G /\
        (!x. x IN G ==> eperiod h x = Cx(&0)) /\
        g IN group_carrier modular_group
        ==> ?B. eventually
                 (\z. norm(cprim h (fractional_linear g z)) <= B)
                 at_im_posinfinity`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[IN_CUSP_FORMS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  SUBGOAL_THEN `(G:int^2^2->bool) SUBSET group_carrier modular_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `h:complex->complex`]
    MLNW_CPRIM_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv") THEN
  MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`] MODULAR_CUSP_WIDTH_POS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = modular_cusp_width G g` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &w` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&2:int`; `G:int^2^2->bool`; `h:complex->complex`;
                `g:int^2^2`] CUSP_FORMS_EXPONENTIAL_DECAY_CUSP) THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:real` (X_CHOOSE_THEN `b0:real`
    (LABEL_TAC "dec0"))) THEN
  ABBREV_TAC `b = max b0 (&1)` THEN
  ABBREV_TAC `B = abs B0` THEN
  ABBREV_TAC `c = &w / (&2 * pi)` THEN
  SUBGOAL_THEN `&0 < c /\ &1 <= b /\ &0 <= B` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "b"; "B"] THEN
    REWRITE_TAC[REAL_ABS_POS; REAL_ARITH `&1 <= max b0 (&1)`] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; MP_TAC PI_POS THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Fg = \z. cprim h (fractional_linear (g:int^2^2) z)` THEN
  SUBGOAL_THEN
   `!z. b <= Im z
        ==> z IN upper_halfplane /\
            ((Fg:complex->complex) has_complex_derivative
             modular_slash (&2) g h z) (at z) /\
            norm(modular_slash (&2) (g:int^2^2) h z)
            <= B * exp(--(Im z / c))`
  (LABEL_TAC "dd") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "Fg" THEN MATCH_MP_TAC CPRIM_SLASH_HAS_DERIVATIVE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "dec0" (MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `b <= Im z` THEN EXPAND_TAC "b" THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * pi * Im z / &w = Im z / c` SUBST1_TAC THENL
     [EXPAND_TAC "c" THEN MP_TAC PI_POS THEN UNDISCH_TAC `&0 < &w` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `B0 * e <= B * e ==> x <= B0 * e ==> x <= B * e`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    EXPAND_TAC "B" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z (m:int). z IN upper_halfplane
        ==> (Fg:complex->complex)(z + Cx(real_of_int(m * &w))) = Fg z`
  (LABEL_TAC "per") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Fg" THEN
    ABBREV_TAC `t:int^2^2 = ring_mat2 (&1:int) (m * &w) (&0) (&1)` THEN
    SUBGOAL_THEN `(t:int^2^2) IN group_carrier modular_group` ASSUME_TAC
    THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[MODULAR_GROUP_TRANSLATION];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_conjugation modular_group g (t:int^2^2) IN G`
    ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN
      MP_TAC(SPECL [`G:int^2^2->bool`; `g:int^2^2`; `(m:int) * &w`]
        MODULAR_CUSP_WIDTH_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_det integer_ring (g:int^2^2) = &1 /\
      ring_matrix_det integer_ring (t:int^2^2) = &1 /\
      ring_matrix_det integer_ring (group_conjugation modular_group g t) =
      &1`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_MODULAR_GROUP] THEN
      ASM_SIMP_TAC[GROUP_CONJUGATION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `fractional_linear (g:int^2^2) (z + Cx(real_of_int(m * &w))) =
      fractional_linear (group_conjugation modular_group g t)
                        (fractional_linear g z)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `fractional_linear (ring_matrix_mul integer_ring g (t:int^2^2)) z`
      THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`g:int^2^2`; `t:int^2^2`; `z:complex`]
          FRACTIONAL_LINEAR_MUL_POS) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "t" THEN
        REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION];
        MP_TAC(SPECL [`g:int^2^2`; `t:int^2^2`]
          MODULAR_GROUP_CONJUGATION_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC FRACTIONAL_LINEAR_MUL_POS THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z1 z2. b <= Im z1 /\ b <= Im z2
            ==> norm((Fg:complex->complex) z1 - Fg z2) <= B * norm(z1 - z2)`
  (LABEL_TAC "hor") THENL
   [MP_TAC(ISPECL
     [`Fg:complex->complex`; `modular_slash (&2) (g:int^2^2) h`;
      `{z | Im z >= b}`; `B:real`] COMPLEX_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_HALFSPACE_IM_GE; IN_ELIM_THM; real_ge] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MLNW_USE_TAC "dd" (SPEC `z:complex`) [] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
        `x <= B * e ==> B * e <= B ==> x <= B`)) THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> --x <= &0`) THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0. norm((Fg:complex->complex)(Cx x0 + ii * Cx b))
         <= norm(Fg(ii * Cx b)) + B * &w`
  (LABEL_TAC "base") THENL
   [X_GEN_TAC `x0:real` THEN
    ABBREV_TAC `m = int_of_real(--(floor(x0 / &w)))` THEN
    SUBGOAL_THEN `real_of_int m = --(floor(x0 / &w))` ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN
      SIMP_TAC[INTEGER_NEG; FLOOR];
      ALL_TAC] THEN
    ABBREV_TAC `x1 = x0 - floor(x0 / &w) * &w` THEN
    SUBGOAL_THEN `&0 <= x1 /\ x1 <= &w` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "x1" THEN MP_TAC(CONJUNCT2(SPEC `x0 / &w` FLOOR)) THEN
      UNDISCH_TAC `&0 < &w` THEN
      SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "per" (MP_TAC o SPECL [`Cx x0 + ii * Cx b`; `m:int`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(Cx x0 + ii * Cx b) + Cx(real_of_int(m * &w)) = Cx x1 + ii * Cx b`
    SUBST1_TAC THENL
     [REWRITE_TAC[int_mul_th; int_of_num_th] THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "x1" THEN REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_NEG] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "hor" (MP_TAC o SPECL [`Cx x1 + ii * Cx b`; `ii * Cx b`]) THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID;
                REAL_LE_REFL] THEN
    REWRITE_TAC[COMPLEX_RING `(x + y) - y:complex = x`; COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC(NORM_ARITH
     `t <= e ==> norm(a - b:complex) <= t ==> norm a <= norm b + e`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `norm((Fg:complex->complex)(ii * Cx b)) + B * &w + B * c` THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN EXISTS_TAC `b:real` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cprim h (fractional_linear (g:int^2^2) z) = (Fg:complex->complex) z`
  SUBST1_TAC THENL [EXPAND_TAC "Fg" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Fg:complex->complex`; `modular_slash (&2) (g:int^2^2) h`;
                 `B:real`; `b:real`; `c:real`] MLNW_VERTICAL_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `u:complex` THEN DISCH_TAC THEN
    MLNW_USE_TAC "dd" (SPEC `u:complex`) [] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "base" (MP_TAC o SPEC `Re z`) THEN
  SPEC_TAC(`B * c:real`,`e2:real`) THEN
  SPEC_TAC(`B * &w:real`,`e1:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC NORM_ARITH);;

(* The injectivity of the period map. *)

let MLNW_PERIOD_INJECTIVE = prove
 (`!(G:int^2^2->bool) (h:complex->complex).
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        h IN cusp_forms (&2) G /\
        (!x. x IN G ==> eperiod h x = Cx(&0))
        ==> !z. z IN upper_halfplane ==> h z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_CUSP_FORMS]) THEN
  SUBGOAL_THEN `(G:int^2^2->bool) SUBSET group_carrier modular_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (cprim h has_complex_derivative h z) (at z)`
  (LABEL_TAC "der") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:complex->complex`; `z:complex`] CPRIM_AT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:int^2^2->bool`; `cprim (h:complex->complex)`]
    MODULAR_FORMS_WEIGHT_ZERO_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `cprim (h:complex->complex) IN modular_forms (&0) G`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[IN_MODULAR_FORMS] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[MATCH_MP HOLOMORPHIC_ON_OPEN OPEN_UPPER_HALFPLANE] THEN
      ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`x:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[MODULAR_SLASH; COMPLEX_ZPOW_NUM; complex_pow;
                  COMPLEX_DIV_1] THEN
      MP_TAC(SPECL [`G:int^2^2->bool`; `h:complex->complex`]
        MLNW_CPRIM_INVARIANT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`G:int^2^2->bool`; `h:complex->complex`; `g:int^2^2`]
        MLNW_CPRIM_BOUNDED_CUSP) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MODULAR_SLASH; COMPLEX_ZPOW_NUM; complex_pow;
                  COMPLEX_DIV_1]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:complex` (LABEL_TAC "c")) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC [`cprim (h:complex->complex)`; `z:complex`] THEN
  CONJ_TAC THENL
   [USE_THEN "der" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC [`\w:complex. (c:complex)`; `upper_halfplane`] THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; HAS_COMPLEX_DERIVATIVE_CONST]);;

(* ------------------------------------------------------------------------- *)
(* A power of a Dirichlet character.                                         *)
(* ------------------------------------------------------------------------- *)

let MLNW_DIRICHLET_CHARACTER_CPOW = prove
 (`!d (c:num->complex) e.
        dirichlet_character d c /\ ~(e = 0)
        ==> dirichlet_character d (\m. c m pow e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dirichlet_character] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_POW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The level of a newform and a twist. Let chi1 be a character modulo L1 of  *)
(* odd order nn and psi its power with the exponent (nn + 1) / 2, so that    *)
(* psi^2 = chi1. If g0 is a common eigenfunction of all Hecke operators of a *)
(* level n0 prime to v with trivial character, and f is a newform of level l *)
(* whose character and coefficients at the primes outside a finite set sq    *)
(* are chi1 p and lam0(p) psi(p), then f is the newform of the twist of g0   *)
(* by psi, of a level dividing n0 L1^2: so v does not divide l.              *)
(* ------------------------------------------------------------------------- *)

let MLNW_NEWFORM_LEVEL_TWIST = prove
 (`!L1 v n0 (chi1:num->complex) nn (g0:complex->complex)
    (chi0:num->complex) (lam0:num->complex) (c:num->complex) (sq:num->bool)
    l (f:complex->complex) (c':num->complex).
        ~(L1 = 0) /\ ~(n0 = 0) /\ prime v /\ ~(v divides L1) /\
        ~(v divides n0) /\
        dirichlet_character L1 chi1 /\ ODD nn /\
        (!d. coprime(d,L1) ==> chi1 d pow nn = Cx(&1)) /\
        FINITE sq /\
        dirichlet_character n0 chi0 /\
        (!d. coprime(d,n0) ==> chi0 d = Cx(&1)) /\
        g0 IN cusp_forms_character (&2) n0 chi0 /\
        ~(!z. z IN upper_halfplane ==> g0 z = Cx(&0)) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n0 m (&2) g0 z = lam0 m * g0 z) /\
        (!p. prime p /\ ~(p IN sq)
             ==> lam0 p * chi1 p pow ((nn + 1) DIV 2) = c p) /\
        ~(l = 0) /\ f IN hecke_newforms (&2) l /\
        dirichlet_character l c' /\
        f IN cusp_forms_character (&2) l c' /\
        (!p. prime p /\ ~(p IN sq)
             ==> c' p = chi1 p /\ qcoefficient (&1) f p = c p)
        ==> ~(v divides l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"ord";"";"";"ch0";"";"";"ev0";"lc";"";"";"";
           "";"fc"] (CONJUNCTS th))) THEN
  ABBREV_TAC `e = (nn + 1) DIV 2` THEN
  SUBGOAL_THEN `~(e = 0) /\ 2 * e = nn + 1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ODD nn` THEN REWRITE_TAC[ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
    EXPAND_TAC "e" THEN
    SUBGOAL_THEN `SUC(2 * j) + 1 = 2 * (j + 1)` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[DIV_MULT; ARITH] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `psi = \m:num. (chi1:num->complex) m pow e` THEN
  SUBGOAL_THEN `dirichlet_character L1 (psi:num->complex)` ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN MATCH_MP_TAC MLNW_DIRICHLET_CHARACTER_CPOW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `n2 = n0 * L1 EXP 2` THEN
  SUBGOAL_THEN `~(n2 = 0) /\ ~(v divides n2)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n2" THEN ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    ASM_SMT_TAC[PRIME_DIVPROD; PRIME_DIVEXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g0 IN modular_forms_character (&2) n0 chi0 /\
    g0 IN modular_forms (&2) (congruence_subgroup_1 n0) /\
    g0 IN cusp_forms (&2) (congruence_subgroup_1 n0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER;
                  CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS;
                  CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(qcoefficient (&1) (g0:complex->complex) 1 = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`n0:num`; `&2:int`; `g0:complex->complex`;
                   `lam0:num->complex`]
      HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`&2:int`; `congruence_subgroup_1 n0`;
                   `g0:complex->complex`] CUSP_FORMS_QCOEFFICIENT_0) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `gt = modular_twist (psi:num->complex) (g0:complex->complex)` THEN
  ABBREV_TAC `ct = \m:num. (chi0:num->complex) m * psi m * psi m` THEN
  SUBGOAL_THEN
   `dirichlet_character n2 (ct:num->complex) /\
    (gt:complex->complex) IN cusp_forms_character (&2) n2 ct`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ct"; "gt"; "n2"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_MODULAR_TWIST THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_TWIST_CUSP_FORMS_CHARACTER THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m z. ~(m = 0) /\ z IN upper_halfplane
          ==> hecke_operator_level n2 m (&2) (gt:complex->complex) z =
              (psi m * lam0 m) * gt z`
  (LABEL_TAC "evt") THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["gt"; "n2"] THEN
    MP_TAC(ISPECL
     [`n0:num`; `L1:num`; `m:num`; `&2:int`; `chi0:num->complex`;
      `psi:num->complex`; `g0:complex->complex`; `(lam0:num->complex) m`]
     HECKE_OPERATOR_LEVEL_MODULAR_TWIST_EIGEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!z. z IN upper_halfplane ==> (gt:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&2:int`; `congruence_subgroup_1 n2`;
                   `gt:complex->complex`] MODULAR_FORMS_EQ_0) THEN
    REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
      EXISTS_TAC `ct:num->complex` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `1`) THEN EXPAND_TAC "gt" THEN
    MP_TAC(ISPECL
     [`&2:int`; `congruence_subgroup_1 n0`; `L1:num`; `psi:num->complex`;
      `g0:complex->complex`; `1`]
     QCOEFFICIENT_MODULAR_FORMS_TWIST_PERIODIC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
      UNDISCH_TAC `dirichlet_character L1 (psi:num->complex)` THEN
      SIMP_TAC[dirichlet_character];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`L1:num`; `psi:num->complex`]
      DIRICHLET_CHARACTER_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n2:num`; `&2:int`; `1`; `ct:num->complex`; `gt:complex->complex`;
    `\m:num. (psi:num->complex) m * lam0 m`]
   CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `l2:num` (X_CHOOSE_THEN `f2:complex->complex`
   (X_CHOOSE_THEN `c2:num->complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c2")
   (CONJUNCTS_THEN2 (LABEL_TAC "a2") (K ALL_TAC)))))))))) THEN
  SUBGOAL_THEN `~(l2 = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `bb:num` (LABEL_TAC "bb") o
    GEN_REWRITE_RULE I [num_FINITE]) THEN
  MP_TAC(ISPECL
   [`&2:int`; `l:num`; `l2:num`; `FACT bb * n2`; `c':num->complex`;
    `c2:num->complex`; `f:complex->complex`; `f2:complex->complex`]
   HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE_PRIMES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER;
                 MULT_EQ_0; FACT_NZ] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(q IN (sq:num->bool)) /\ ~(q divides n2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~(q divides FACT bb * n2)` THEN REWRITE_TAC[] THENL
       [MATCH_MP_TAC DIVIDES_RMUL THEN MATCH_MP_TAC DIVIDES_FACT THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[PRIME_GE_2; ARITH_RULE `2 <= q ==> 1 <= q`];
          USE_THEN "bb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC DIVIDES_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `coprime(q,n2) /\ coprime(q,n0) /\ coprime(q,L1) /\ ~(q = 0)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
      EXPAND_TAC "n2" THEN
      REWRITE_TAC[COPRIME_RMUL; COPRIME_REXP; ARITH] THEN
      ASM_SMT_TAC[PRIME_0];
      ALL_TAC] THEN
    MLNW_USE_TAC "fc" (SPEC `q:num`) [] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    MLNW_USE_TAC "a2" (SPEC `q:num`) [] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MLNW_USE_TAC "c2" (SPEC `q:num`) [] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MLNW_USE_TAC "lc" (SPEC `q:num`) [] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MLNW_USE_TAC "ch0" (SPEC `q:num`) [] THEN
    DISCH_TAC THEN
    MLNW_USE_TAC "ord" (SPEC `q:num`) [] THEN
    DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["ct"; "psi"] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; GSYM COMPLEX_POW_ADD] THEN
    CONJ_TAC THENL [MATCH_ACCEPT_TAC COMPLEX_MUL_SYM; ALL_TAC] THEN
    SUBGOAL_THEN `e + e = SUC nn` SUBST1_TAC THENL
     [UNDISCH_TAC `2 * e = nn + 1` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN
  ASM_SMT_TAC[DIVIDES_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* A combination of the dilations f(e z), e dividing (L1 v) / l, of a        *)
(* newform f of a level l dividing L1, v a prime not dividing L1, is         *)
(* h1(z) + h2(v z) with forms h1, h2 of level L1: the e prime to v give h1,  *)
(* the e = v e' give h2.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLNW_OLD_SPLIT = prove
 (`!k L1 v l (chi1:num->complex) (c':num->complex) (f:complex->complex)
    (a:num->complex).
        ~(L1 = 0) /\ prime v /\ ~(v divides L1) /\ l divides L1 /\
        dirichlet_character L1 chi1 /\ dirichlet_character l c' /\
        f IN hecke_newforms k l /\ f IN cusp_forms_character k l c' /\
        (!j. coprime(j,L1) ==> chi1 j = c' j)
        ==> ?h1 h2.
              h1 IN cusp_forms_character k L1 chi1 /\
              h2 IN cusp_forms_character k L1 chi1 /\
              !z. z IN upper_halfplane
                  ==> vsum {e | e divides (L1 * v) DIV l}
                           (\e. a e * f(Cx(&e) * z)) =
                      h1 z + h2 (Cx(&v) * z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(v = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO; PRIME_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [MLNW_DIVIDES]) THEN
  SUBGOAL_THEN `~(m1 = 0) /\ ~(v divides m1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[MULT_EQ_0]; ASM_MESON_TAC[DIVIDES_LMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((l * m1) * v) DIV l = v * m1` SUBST1_TAC THENL
   [SUBGOAL_THEN `(l * m1) * v:num = l * (v * m1)` SUBST1_TAC THENL
     [ARITH_TAC; ASM_SIMP_TAC[DIV_MULT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {e | e divides m1}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e divides m1
        ==> (\z. (f:complex->complex)(Cx(&e) * z)) IN
            cusp_forms_character k (l * m1) chi1`
  (LABEL_TAC "dil") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `l * m1:num`; `l:num`; `e:num`; `chi1:num->complex`;
      `c':num->complex`; `f:complex->complex`]
     HECKE_NEWFORMS_DILATION_CUSP_FORMS_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `e divides m1` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:num->complex.
        (\z. vsum {e | e divides m1}
                  (\e. b e * (f:complex->complex)(Cx(&e) * z))) IN
        cusp_forms_character k (l * m1) chi1`
  (LABEL_TAC "sum") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `l * m1:num`; `chi1:num->complex`;
      `\e z. (b:num->complex) e * (f:complex->complex)(Cx(&e) * z)`;
      `{e | e divides m1}`] CUSP_FORMS_CHARACTER_VSUM) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:int`; `l * m1:num`; `chi1:num->complex`; `(b:num->complex) e`;
      `\z. (f:complex->complex)(Cx(&e) * z)`] CUSP_FORMS_CHARACTER_CMUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "dil" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\z. vsum {e | e divides m1}
             (\e. (a:num->complex) e * (f:complex->complex)(Cx(&e) * z))` THEN
  EXISTS_TAC
   `\z. vsum {e | e divides m1}
             (\e. (a:num->complex) (v * e) *
                  (f:complex->complex)(Cx(&e) * z))` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sum" (ACCEPT_TAC o SPEC `a:num->complex`);
    USE_THEN "sum" (MP_TAC o SPEC `\e. (a:num->complex) (v * e)`) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{e | e divides v * m1} =
    {e | e divides m1} UNION IMAGE (\e. v * e) {e | e divides m1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `v divides e` THENL
       [DISJ2_TAC THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `e1:num` SUBST_ALL_TAC o
          GEN_REWRITE_RULE I [MLNW_DIVIDES]) THEN
        EXISTS_TAC `e1:num` THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `v * e1 divides v * m1` THEN
        ASM_SIMP_TAC[DIVIDES_LMUL2_EQ];
        DISJ1_TAC THEN
        SUBGOAL_THEN `coprime(e:num,v)` MP_TAC THENL
         [ASM_SMT_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
        UNDISCH_TAC `e divides v * m1` THEN CONV_TAC NUMBER_RULE];
      DISCH_THEN(DISJ_CASES_THEN2 MP_TAC
       (X_CHOOSE_THEN `e1:num` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (\e. v * e) {e | e divides m1}) /\
    DISJOINT {e | e divides m1} (IMAGE (\e. v * e) {e | e divides m1})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                IN_ELIM_THM] THEN
    X_GEN_TAC `e:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
     (X_CHOOSE_THEN `e1:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    DISCH_TAC THEN UNDISCH_TAC `~(v divides m1)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `v * e1 divides m1` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_UNION] THEN AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[EQ_MULT_LCANCEL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* OLD AT v. A common eigenfunction g of all Hecke operators of level L1 v   *)
(* (v a prime not dividing L1) with a character chi induced from chi1        *)
(* modulo L1, chi1 of odd order nn, whose eigenvalues at the primes outside  *)
(* sq are lam0(p) chi1(p)^((nn+1)/2) for a common eigenfunction g0 of a      *)
(* level n0 prime to v with trivial character, is g(z) = h1(z) + h2(v z)     *)
(* with forms h1, h2 of level L1 and character chi1: the newform of g has a  *)
(* level prime to v (MLNW_NEWFORM_LEVEL_TWIST), and g is a combination of    *)
(* its dilations (the library's theorem on the eigenfunctions).              *)
(* ------------------------------------------------------------------------- *)

let MLNW_OLD_FORM = prove
 (`!L1 v n0 (chi:num->complex) (chi1:num->complex) nn (g:complex->complex)
    (g0:complex->complex) (chi0:num->complex) (lam0:num->complex)
    (c:num->complex) (sq:num->bool).
        ~(L1 = 0) /\ ~(n0 = 0) /\ prime v /\ ~(v divides L1) /\
        ~(v divides n0) /\
        dirichlet_character (L1 * v) chi /\ dirichlet_character L1 chi1 /\
        (!j. coprime(j,L1 * v) ==> chi j = chi1 j) /\
        ODD nn /\ (!d. coprime(d,L1) ==> chi1 d pow nn = Cx(&1)) /\
        FINITE sq /\ (!p. prime p /\ p divides L1 * v ==> p IN sq) /\
        dirichlet_character n0 chi0 /\
        (!d. coprime(d,n0) ==> chi0 d = Cx(&1)) /\
        g0 IN cusp_forms_character (&2) n0 chi0 /\
        ~(!z. z IN upper_halfplane ==> g0 z = Cx(&0)) /\
        (!m z. ~(m = 0) /\ z IN upper_halfplane
               ==> hecke_operator_level n0 m (&2) g0 z = lam0 m * g0 z) /\
        (!p. prime p /\ ~(p IN sq)
             ==> lam0 p * chi1 p pow ((nn + 1) DIV 2) = c p) /\
        g IN cusp_forms_character (&2) (L1 * v) chi /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!m. ~(m = 0)
             ==> ?a. !z. z IN upper_halfplane
                         ==> hecke_operator_level (L1 * v) m (&2) g z =
                             a * g z) /\
        (!p z. prime p /\ ~(p IN sq) /\ z IN upper_halfplane
               ==> hecke_operator_level (L1 * v) p (&2) g z = c p * g z)
        ==> ?h1 h2.
              h1 IN cusp_forms_character (&2) L1 chi1 /\
              h2 IN cusp_forms_character (&2) L1 chi1 /\
              !z. z IN upper_halfplane ==> g z = h1 z + h2 (Cx(&v) * z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"chc";"";"ord";"";"sqp";"";"ch0";"";"";
           "ev0";"lc";"";"gnz";"evg";"evp"] (CONJUNCTS th))) THEN
  USE_THEN "evg" (X_CHOOSE_THEN `lam:num->complex` (LABEL_TAC "lam") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `~(L1 * v = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L1 * v:num`; `&2:int`; `1`; `chi:num->complex`; `g:complex->complex`;
    `lam:num->complex`]
   CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
    USE_THEN "lam" (MP_TAC o SPEC `m:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `c':num->complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cc")
   (CONJUNCTS_THEN2 (LABEL_TAC "af")
     (X_CHOOSE_THEN `a:num->complex` (LABEL_TAC "exp"))))))))))) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p IN sq)
        ==> (c':num->complex) p = chi1 p /\ qcoefficient (&1) f p = c p`
  (LABEL_TAC "fc") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(q,L1 * v) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ; PRIME_0]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    MLNW_USE_TAC "af" (SPEC `q:num`) [] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "gnz" MP_TAC THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
    MLNW_USE_TAC "lam" (SPEC `q:num`) [] THEN
    DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN
    MLNW_USE_TAC "evp" (SPECL [`q:num`; `z0:complex`]) [] THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `~((g:complex->complex) z0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L1:num`; `v:num`; `n0:num`; `chi1:num->complex`; `nn:num`;
    `g0:complex->complex`; `chi0:num->complex`; `lam0:num->complex`;
    `c:num->complex`; `sq:num->bool`; `l:num`; `f:complex->complex`;
    `c':num->complex`] MLNW_NEWFORM_LEVEL_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `l divides L1` ASSUME_TAC THENL
   [SUBGOAL_THEN `coprime(l:num,v)` MP_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
    UNDISCH_TAC `l divides L1 * v` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. coprime(j,L1) ==> (chi1:num->complex) j = c' j`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `v divides j` THENL
     [SUBGOAL_THEN `coprime(j + L1,L1 * v)` ASSUME_TAC THENL
       [REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
         [UNDISCH_TAC `coprime(j:num,L1)` THEN CONV_TAC NUMBER_RULE;
          ONCE_REWRITE_TAC[COPRIME_SYM] THEN
          ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
          ASM_SMT_TAC[DIVIDES_ADD_REVR]];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(chi1:num->complex) (j + L1)` THEN CONJ_TAC THENL
       [UNDISCH_TAC `dirichlet_character L1 (chi1:num->complex)` THEN
        SIMP_TAC[dirichlet_character];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(c':num->complex) (j + L1)` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `l:num` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `l divides L1` THEN
      CONV_TAC NUMBER_RULE;
      SUBGOAL_THEN `coprime(j,L1 * v)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[COPRIME_RMUL] THEN
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&2:int`; `L1:num`; `v:num`; `l:num`; `chi1:num->complex`;
    `c':num->complex`; `f:complex->complex`; `a:num->complex`]
   MLNW_OLD_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h1:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h2:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN USE_THEN "exp" (MP_TAC o SPEC `z:complex`) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* THE EIGEN-SYSTEM GOES DOWN TO THE LEVEL L1 (forms). If g = h1 + h2(v z)   *)
(* with h1, h2 of level L1 is an eigenfunction of the operators T_m of level *)
(* L1 v, m in a set ts of numbers prime to v, then some nonzero form of      *)
(* level L1 is an eigenfunction of the T_m of level L1 with the same         *)
(* eigenvalues: either h2(v z) is itself a form of level L1 (then g is), or  *)
(* the general lemma MLCHI_EIGENVECTOR_LIFT applies to the dilation map      *)
(* b |-> b(v z) from the forms of level L1 to those of level L1 v modulo     *)
(* the forms of level L1 (T_m commutes with the dilation and with the        *)
(* inclusion of the levels: the library's HECKE_OPERATOR_LEVEL_DILATION,     *)
(* HECKE_OPERATOR_LEVEL_MULTIPLE).                                           *)
(* ========================================================================= *)

let MLNW_DILATION_UPPER_HALFPLANE = prove
 (`!v z. ~(v = 0) /\ z IN upper_halfplane
         ==> Cx(&v) * z IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
  ASM_ARITH_TAC);;

let MLNW_LEVEL_LOWER_EIGENFORM = prove
 (`!L1 v (chi:num->complex) (chi1:num->complex) (ts:num->bool)
    (c:num->complex) (g:complex->complex) (h1:complex->complex)
    (h2:complex->complex).
        ~(L1 = 0) /\ prime v /\ ~(v divides L1) /\
        dirichlet_character (L1 * v) chi /\ dirichlet_character L1 chi1 /\
        (!j. coprime(j,L1 * v) ==> chi j = chi1 j) /\
        (!m. m IN ts ==> ~(m = 0) /\ coprime(m,v)) /\
        g IN cusp_forms_character (&2) (L1 * v) chi /\
        ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
        (!m z. m IN ts /\ z IN upper_halfplane
               ==> hecke_operator_level (L1 * v) m (&2) g z = c m * g z) /\
        h1 IN cusp_forms_character (&2) L1 chi1 /\
        h2 IN cusp_forms_character (&2) L1 chi1 /\
        (!z. z IN upper_halfplane ==> g z = h1 z + h2 (Cx(&v) * z))
        ==> ?h. h IN cusp_forms_character (&2) L1 chi1 /\
                ~(!z. z IN upper_halfplane ==> h z = Cx(&0)) /\
                !m z. m IN ts /\ z IN upper_halfplane
                      ==> hecke_operator_level L1 m (&2) h z = c m * h z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"chc";"ts";"";"gnz";"evg";"";"";"dec"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(v = 0) /\ ~(L1 * v = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN cusp_forms_character (&2) L1 chi1
        ==> f IN cusp_forms (&2) (congruence_subgroup_1 L1) /\
            f IN modular_forms (&2) (congruence_subgroup_1 L1) /\
            (!x w. x IN congruence_subgroup_1 L1 /\ w IN upper_halfplane
                   ==> modular_slash (&2) x f w = f w) /\
            f IN cusp_forms_character (&2) (L1 * v) chi`
  (LABEL_TAC "low") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT
     `p /\ (p ==> q /\ r) /\ s ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
      EXISTS_TAC `chi1:num->complex` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN SIMP_TAC[IN_CUSP_FORMS];
      MP_TAC(ISPECL [`&2:int`; `L1:num`; `L1 * v:num`; `chi1:num->complex`;
                     `chi:num->complex`] CUSP_FORMS_CHARACTER_MONO) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONV_TAC NUMBER_RULE;
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?f2. f2 IN cusp_forms_character (&2) L1 chi1 /\
         !z. z IN upper_halfplane
             ==> (h2:complex->complex) (Cx(&v) * z) = f2 z`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `f2:complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f2e"))) THEN
    EXISTS_TAC `\z. (h1:complex->complex) z + f2 z` THEN
    SUBGOAL_THEN
     `(\z. (h1:complex->complex) z + f2 z) IN
      cusp_forms_character (&2) L1 chi1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_CHARACTER_ADD THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN upper_halfplane ==> (g:complex->complex) z = h1 z + f2 z`
    (LABEL_TAC "geq") THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MLNW_USE_TAC "dec" (SPEC `z:complex`) [] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      USE_THEN "f2e" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "dec" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "gnz" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    MLNW_USE_TAC "ts" (SPEC `m:num`) [] THEN
    STRIP_TAC THEN
    MLNW_USE_TAC "low" (SPEC `\z. (h1:complex->complex) z + f2 z`) [] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L1:num`; `v:num`; `m:num`; `&2:int`;
      `\z. (h1:complex->complex) z + f2 z`; `z:complex`]
     HECKE_OPERATOR_LEVEL_MULTIPLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `hecke_operator_level (L1 * v) m (&2)
        (\z. (h1:complex->complex) z + f2 z) z =
      hecke_operator_level (L1 * v) m (&2) g z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "geq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MLNW_USE_TAC "evg" (SPECL [`m:num`; `z:complex`]) [] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    USE_THEN "geq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "nold" o check (is_neg o concl)) THEN
  ABBREV_TAC
   `s = {RESTRICTION upper_halfplane f | f |
         f IN cusp_forms_character (&2) L1 chi1}` THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> x IN cusp_forms_character (&2) L1 chi1 /\
            x IN EXTENSIONAL upper_halfplane`
  (LABEL_TAC "s0") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN cusp_forms_character (&2) L1 chi1
        ==> RESTRICTION upper_halfplane f IN s`
  (LABEL_TAC "s1") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule complex_ring
      (FST(cusp_forms_module (&2) (congruence_subgroup_1 L1)),
       SND(cusp_forms_module (&2) (congruence_subgroup_1 L1))) s /\
    submodule complex_ring
      (FST(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v))),
       SND(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v)))) s`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&2:int`; `L1:num`; `chi1:num->complex`]
      SUBMODULE_CUSP_FORMS_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> p ==> p /\ q`) THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN
    REWRITE_TAC[submodule; subgroup_of; CUSP_FORMS_MODULE] THEN
    MATCH_MP_TAC(TAUT
     `(a1 ==> a2) ==> ((a1 /\ b) /\ e ==> (a2 /\ b) /\ e)`) THEN
    MATCH_MP_TAC(SET_RULE
     `(c1:A->bool) SUBSET c2 ==> s SUBSET c1 ==> s SUBSET c2`) THEN
    MP_TAC(ISPECL [`&2:int`; `L1 * v:num`; `L1:num`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_1_MONO) THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module complex_ring
      (FST(cusp_forms_module (&2) (congruence_subgroup_1 L1)),
       SND(cusp_forms_module (&2) (congruence_subgroup_1 L1))) /\
    finitely_generated_module complex_ring
      (FST(cusp_forms_module (&2) (congruence_subgroup_1 L1)),
       SND(cusp_forms_module (&2) (congruence_subgroup_1 L1))) /\
    module complex_ring
      (FST(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v))),
       SND(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[PAIR; MODULE_CUSP_FORMS_MODULE] THEN
    MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
    MP_TAC(ISPECL [`&2:int`; `congruence_subgroup_1 L1`]
      CUSP_FORMS_MODULE_FINITE_DIMENSION) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. group_mul
            (FST(cusp_forms_module (&2) (congruence_subgroup_1 L1))) x y =
           RESTRICTION upper_halfplane (\z. x z + y z)) /\
    (!a x. SND(cusp_forms_module (&2) (congruence_subgroup_1 L1)) a x =
           RESTRICTION upper_halfplane (\z. a * x z)) /\
    group_id(FST(cusp_forms_module (&2) (congruence_subgroup_1 L1))) =
    RESTRICTION upper_halfplane (\z. Cx(&0)) /\
    (!x y. group_mul
            (FST(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v))))
            x y =
           RESTRICTION upper_halfplane (\z. x z + y z)) /\
    (!x. group_inv
            (FST(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v))))
            x =
           RESTRICTION upper_halfplane (\z. --(x z))) /\
    (!a x. SND(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v))) a x =
           RESTRICTION upper_halfplane (\z. a * x z)) /\
    group_carrier
     (FST(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v)))) =
    {RESTRICTION upper_halfplane f | f |
     f IN cusp_forms (&2) (congruence_subgroup_1 (L1 * v))}`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[CUSP_FORMS_MODULE]; ALL_TAC] THEN
  ABBREV_TAC
   `G1 = FST(cusp_forms_module (&2) (congruence_subgroup_1 L1))` THEN
  ABBREV_TAC
   `e1 = SND(cusp_forms_module (&2) (congruence_subgroup_1 L1))` THEN
  ABBREV_TAC
   `G2 = FST(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v)))` THEN
  ABBREV_TAC
   `e2 = SND(cusp_forms_module (&2) (congruence_subgroup_1 (L1 * v)))` THEN
  ABBREV_TAC
   `em = \b:complex->complex.
            RESTRICTION upper_halfplane (\z. b(Cx(&v) * z))` THEN
  ABBREV_TAC
   `tm = \m (f:complex->complex).
           RESTRICTION upper_halfplane (hecke_operator_level L1 m (&2) f)` THEN
  ABBREV_TAC
   `tq = \m (f:complex->complex).
            RESTRICTION upper_halfplane
              (hecke_operator_level (L1 * v) m (&2) f)` THEN
  SUBGOAL_THEN
   `!m:num. m IN ts
        ==> module_homomorphism complex_ring
              ((G1:(complex->complex)group,e1),(G1,e1)) (tm m) /\
            module_homomorphism complex_ring
              ((G2:(complex->complex)group,e2),(G2,e2)) (tq m)`
  (LABEL_TAC "hom") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MLNW_USE_TAC "ts" (SPEC `m:num`) [] THEN
    STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["G1"; "e1"; "G2"; "e2"; "tm"; "tq"] THEN
    REWRITE_TAC[PAIR] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_HECKE_OPERATOR_LEVEL_CUSP_FORMS THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `G2:(complex->complex)group`;
    `e2:complex->(complex->complex)->(complex->complex)`; `ts:num->bool`;
    `tq:num->(complex->complex)->(complex->complex)`; `c:num->complex`;
    `RESTRICTION upper_halfplane (g:complex->complex)`;
    `s:(complex->complex)->bool`] MLCHI_SPAN_EIGEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `g:complex->complex` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
      EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MLNW_USE_TAC "ts" (SPEC `m:num`) [] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "tq" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_RESTRICTION; RESTRICTION];
      ALL_TAC] THEN
    X_GEN_TAC `q:complex->complex` THEN DISCH_TAC THEN
    MLNW_USE_TAC "s0" (SPEC `q:complex->complex`) [] THEN STRIP_TAC THEN
    MLNW_USE_TAC "low" (SPEC `q:complex->complex`) [] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(tq:num->(complex->complex)->(complex->complex)) m q =
      RESTRICTION upper_halfplane (hecke_operator_level L1 m (&2) q)`
    SUBST1_TAC THENL
     [EXPAND_TAC "tq" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_MULTIPLE THEN ASM_REWRITE_TAC[];
      USE_THEN "s1" MATCH_MP_TAC THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `sw = module_span complex_ring
           (G2:(complex->complex)group,
            e2:complex->(complex->complex)->(complex->complex))
           (RESTRICTION upper_halfplane (g:complex->complex) INSERT s)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "act")))) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `G1:(complex->complex)group`;
    `e1:complex->(complex->complex)->(complex->complex)`;
    `G2:(complex->complex)group`;
    `e2:complex->(complex->complex)->(complex->complex)`;
    `ts:num->bool`; `tm:num->(complex->complex)->(complex->complex)`;
    `tq:num->(complex->complex)->(complex->complex)`; `c:num->complex`;
    `em:(complex->complex)->(complex->complex)`;
    `s:(complex->complex)->bool`; `sw:(complex->complex)->bool`;
    `s:(complex->complex)->bool`] MLCHI_EIGENVECTOR_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `\z. (x:complex->complex)(Cx(&v) * z)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CUSP_FORMS_CONGRUENCE_SUBGROUP_1_DILATION THEN
        ASM_REWRITE_TAC[] THEN
        MLNW_USE_TAC "s0" (SPEC `x:complex->complex`) [] THEN STRIP_TAC THEN
        USE_THEN "low" (MP_TAC o SPEC `x:complex->complex`) THEN
        ASM_SIMP_TAC[];
        EXPAND_TAC "em" THEN REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN EXPAND_TAC "em" THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; MLNW_DILATION_UPPER_HALFPLANE];
      MAP_EVERY X_GEN_TAC [`a:complex`; `x:complex->complex`] THEN
      STRIP_TAC THEN EXPAND_TAC "em" THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; MLNW_DILATION_UPPER_HALFPLANE];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      MAP_EVERY X_GEN_TAC [`m:num`; `x:complex->complex`] THEN STRIP_TAC THEN
      MLNW_USE_TAC "ts" (SPEC `m:num`) [] THEN
      STRIP_TAC THEN
      MLNW_USE_TAC "s0" (SPEC `x:complex->complex`) [] THEN STRIP_TAC THEN
      MLNW_USE_TAC "low" (SPEC `x:complex->complex`) [] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [EXPAND_TAC "tm" THEN USE_THEN "s1" MATCH_MP_TAC THEN
        MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY EXPAND_TAC ["em"; "tm"; "tq"] THEN
        REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; MLNW_DILATION_UPPER_HALFPLANE;
                     HECKE_OPERATOR_LEVEL_RESTRICTION] THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC HECKE_OPERATOR_LEVEL_DILATION THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`m:num`; `m':num`; `x:complex->complex`] THEN
      STRIP_TAC THEN
      USE_THEN "ts" (fun th ->
        MP_TAC(SPEC `m:num` th) THEN MP_TAC(SPEC `m':num` th)) THEN
      MLNW_ASM_REWRITE_BUT ["ts"] [] THEN REPEAT STRIP_TAC THEN
      MLNW_USE_TAC "s0" (SPEC `x:complex->complex`) [] THEN STRIP_TAC THEN
      MLNW_USE_TAC "low" (SPEC `x:complex->complex`) [] THEN STRIP_TAC THEN
      EXPAND_TAC "tm" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_RESTRICTION] THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_COMMUTE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION upper_halfplane (h2:complex->complex)` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(em:(complex->complex)->(complex->complex))
          (RESTRICTION upper_halfplane h2) =
        group_div G2 (RESTRICTION upper_halfplane (g:complex->complex))
                     (RESTRICTION upper_halfplane (h1:complex->complex))`
      SUBST1_TAC THENL
       [REWRITE_TAC[group_div] THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "em" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[RESTRICTION; MLNW_DILATION_UPPER_HALFPLANE] THEN
        CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC IN_SUBGROUP_DIV THEN REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[submodule];
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
          USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      DISCH_TAC THEN USE_THEN "nold" MP_TAC THEN REWRITE_TAC[] THEN
      EXISTS_TAC
       `(em:(complex->complex)->(complex->complex))
          (RESTRICTION upper_halfplane h2)` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "em" THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; MLNW_DILATION_UPPER_HALFPLANE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "ev")))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `h:complex->complex` THEN
  MLNW_USE_TAC "s0" (SPEC `h:complex->complex`) [] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(h = RESTRICTION upper_halfplane (\z:complex. Cx(&0)))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    MLNW_USE_TAC "ev" (SPEC `m:num`) [] THEN
    EXPAND_TAC "tm" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE EIGEN-SYSTEM GOES DOWN TO THE LEVEL L1 (classes over C). A nonzero    *)
(* parabolic class z of Gamma_H(L1 v) in the chi-part that is an eigenvector *)
(* of the T_m, m in ts (primes not dividing L1 v and divisors of L1), such   *)
(* that every common eigenform of level L1 v with these eigenvalues is       *)
(* "old at v" (g = h1 + h2(v z) with h1, h2 of level L1), gives a nonzero    *)
(* parabolic class of Gamma_H1(L1) in the chi1-part with the same            *)
(* eigenvalues of the T_m, m in ts: the eigenform of z (b9c's dictionary),   *)
(* the form h of MLNW_LEVEL_LOWER_EIGENFORM, and the period class of h,      *)
(* which is not zero by MLNW_PERIOD_INJECTIVE.                               *)
(* ========================================================================= *)

let MLNW_OLD_CLASS_COMPLEX = prove
 (`!L1 v (H:int->bool) (H1:int->bool) (chi:num->complex)
    (chi1:num->complex) (ts:num->bool) (c:num->complex)
    (z:int^2^2->complex).
        ~(L1 = 0) /\ prime v /\ ~(v divides L1) /\
        H subgroup_of unit_group(integer_mod_ring (L1 * v)) /\
        H1 subgroup_of unit_group(integer_mod_ring L1) /\
        dirichlet_character (L1 * v) chi /\
        (?n. ODD n /\ !d. coprime(d,L1 * v) ==> chi d pow n = Cx(&1)) /\
        (?m. m divides L1 * v /\
             (!w. prime w /\ w divides m ==> ~(w EXP 2 divides L1 * v)) /\
             (!d. coprime(d,L1 * v) /\ (d == 1) (mod m)
                  ==> chi d = Cx(&1))) /\
        dirichlet_character L1 chi1 /\
        (!j. coprime(j,L1 * v) ==> chi j = chi1 j) /\
        (!d. d IN H1 ==> chi1(num_of_int d) = Cx(&1)) /\
        (!m. m IN ts ==> prime m /\ ~(m divides L1 * v) \/ m divides L1) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h (L1 * v) H)
                                   (ring_module complex_ring) /\
        ~(z = group_id(FST(cohcarrier_h1 (L1 * v) H
                             (ring_module complex_ring)))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring (L1 * v)))
             ==> cohcarrier_diamond (L1 * v) H d z =
                 SND(cohcarrier_h1 (L1 * v) H (ring_module complex_ring))
                    (chi(num_of_int d)) z) /\
        (!m. m IN ts
             ==> cohcarrier_hecke_t (L1 * v) H m (ring_module complex_ring) z =
                 SND(cohcarrier_h1 (L1 * v) H (ring_module complex_ring))
                    (c m) z) /\
        (!g. g IN cusp_forms_character (&2) (L1 * v) chi /\
             ~(!w. w IN upper_halfplane ==> g w = Cx(&0)) /\
             (!m. ~(m = 0)
                  ==> ?a. !w. w IN upper_halfplane
                              ==> hecke_operator_level (L1 * v) m (&2) g w =
                                  a * g w) /\
             (!m w. m IN ts /\ w IN upper_halfplane
                    ==> hecke_operator_level (L1 * v) m (&2) g w = c m * g w)
             ==> ?h1 h2.
                   h1 IN cusp_forms_character (&2) L1 chi1 /\
                   h2 IN cusp_forms_character (&2) L1 chi1 /\
                   !w. w IN upper_halfplane
                       ==> g w = h1 w + h2 (Cx(&v) * w))
        ==> ?z1. z1 IN period_parabolic_homs (cohcarrier_gamma_h L1 H1)
                                             (ring_module complex_ring) /\
                 ~(z1 = group_id(FST(cohcarrier_h1 L1 H1
                                      (ring_module complex_ring)))) /\
                 (!d. coprime(d,L1)
                      ==> cohcarrier_diamond L1 H1 (&d rem &L1) z1 =
                          SND(cohcarrier_h1 L1 H1 (ring_module complex_ring))
                             (chi1 d) z1) /\
                 (!m. m IN ts
                      ==> cohcarrier_hecke_t L1 H1 m
                            (ring_module complex_ring) z1 =
                          SND(cohcarrier_h1 L1 H1 (ring_module complex_ring))
                             (c m) z1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"odd";"ram";"";"chc";"ch1";"ts";"";"";"dia";
           "ev";"old"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(v = 0) /\ ~(L1 * v = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN ts
        ==> ~(m = 0) /\ coprime(m,v) /\
            (prime m /\ ~(m divides L1 * v) \/ m divides L1 * v) /\
            (prime m /\ ~(m divides L1) \/ m divides L1)`
  (LABEL_TAC "ts1") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MLNW_USE_TAC "ts" (SPEC `m:num`) [] THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_0];
        MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(v divides L1 * v)` THEN REWRITE_TAC[] THEN
        CONV_TAC NUMBER_RULE;
        ASM_REWRITE_TAC[];
        DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~(m divides L1 * v)` THEN
        REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE];
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[DIVIDES_ZERO];
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN
        ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_SMT_TAC[DIVIDES_TRANS];
        DISJ2_TAC THEN UNDISCH_TAC `m divides L1` THEN
        CONV_TAC NUMBER_RULE;
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L1 * v:num`; `H:int->bool`; `chi:num->complex`; `ts:num->bool`;
    `z:int^2^2->complex`; `c:num->complex`] MLCHI_EIGENFORM_CHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`L1 * v:num`; `chi:num->complex`; `ts:num->bool`; `c:num->complex`;
    `f:complex->complex`] MLCHI_COMMON_EIGENFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "old" (MP_TAC o SPEC `g:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:complex->complex`
   (X_CHOOSE_THEN `h2:complex->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`L1:num`; `v:num`; `chi:num->complex`; `chi1:num->complex`;
    `ts:num->bool`; `c:num->complex`; `g:complex->complex`;
    `h1:complex->complex`; `h2:complex->complex`]
   MLNW_LEVEL_LOWER_EIGENFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "evh")))) THEN
  ABBREV_TAC `Gam = cohcarrier_gamma_h L1 (H1:int->bool)` THEN
  SUBGOAL_THEN
   `(Gam:int^2^2->bool) subgroup_of modular_group /\
    congruence_subgroup_1 L1 SUBSET Gam`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Gam" THEN
    MP_TAC(SPECL [`L1:num`; `H1:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `h IN cusp_forms (&2) (Gam:int^2^2->bool) /\
    h IN cusp_forms (&2) (congruence_subgroup_1 L1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "Gam" THEN
      MATCH_MP_TAC MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H THEN
      EXISTS_TAC `chi1:num->complex` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
      EXISTS_TAC `chi1:num->complex` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a x. SND(cohcarrier_h1 L1 H1 (ring_module complex_ring)) a x =
           RESTRICTION Gam (\y:int^2^2. a * x y)) /\
    group_id(FST(cohcarrier_h1 L1 H1 (ring_module complex_ring))) =
    RESTRICTION Gam (\y:int^2^2. Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Gam" THEN
    REWRITE_TAC[MLLIFT_H1_OPS; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `ml_period_hom (Gam:int^2^2->bool) h` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLCHP_PERIOD_HOM_PARABOLIC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ml_period_hom; RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN congruence_subgroup_1 L1 ==> eperiod h x = Cx(&0)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`congruence_subgroup_1 L1`; `h:complex->complex`]
      MLNW_PERIOD_INJECTIVE) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L1:num`; `H1:int->bool`; `chi1:num->complex`; `d:num`;
      `h:complex->complex`] MLCHP_PERIOD_HOM_DIAMOND_CHARACTER) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MLNW_USE_TAC "ts1" (SPEC `m:num`) [] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`L1:num`; `H1:int->bool`; `m:num`; `h:complex->complex`]
      MLCHI_PERIOD_HOM_HECKE_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `RESTRICTION upper_halfplane (hecke_operator_level L1 m (&2) h) =
      SND(cusp_forms_module (&2) (congruence_subgroup_1 L1)) (c m) h`
    SUBST1_TAC THENL
     [REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`L1:num`; `H1:int->bool`; `h:complex->complex`; `h:complex->complex`;
      `(c:num->complex) m`] MLCHI_PERIOD_HOM_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)]);;

(* ========================================================================= *)
(* EIGENCLASSES AND FIELDS. A system of eigenvalues of the T_l, l in s, and  *)
(* of the diamonds with values in a field k0 that occurs on a nonzero        *)
(* parabolic class over a field kf through j : k0 -> kf occurs over every    *)
(* field kg with a homomorphism j' : k0 -> kg (the descent to k0 of          *)
(* FLT/ml_aut_chi.ml, then the change of coefficients along j').             *)
(* ========================================================================= *)

let MLNW_CLASS_TRANSFER = prove
 (`!M (H:int->bool) (k0:A ring) (kf:B ring) (kg:C ring) (j:A->B) (j':A->C)
    (s:num->bool) (c0:num->A) (e0:int->A) (z:int^2^2->B).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        field k0 /\ field kg /\
        ring_homomorphism (k0,kf) j /\ ring_homomorphism (k0,kg) j' /\
        (!l. l IN s ==> ~(l = 0) /\ c0 l IN ring_carrier k0) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> e0 d IN ring_carrier k0) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                   (ring_module kf) /\
        ~(z = group_id(FST(cohcarrier_h1 M H (ring_module kf)))) /\
        (!l. l IN s
             ==> cohcarrier_hecke_t M H l (ring_module kf) z =
                 SND(cohcarrier_h1 M H (ring_module kf)) (j(c0 l)) z) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> cohcarrier_diamond M H d z =
                 SND(cohcarrier_h1 M H (ring_module kf)) (j(e0 d)) z)
        ==> ?z'. z' IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                             (ring_module kg) /\
                 ~(z' = group_id(FST(cohcarrier_h1 M H (ring_module kg)))) /\
                 (!l. l IN s
                      ==> cohcarrier_hecke_t M H l (ring_module kg) z' =
                          SND(cohcarrier_h1 M H (ring_module kg))
                             (j'(c0 l)) z') /\
                 (!d. d IN group_carrier(unit_group(integer_mod_ring M))
                      ==> cohcarrier_diamond M H d z' =
                          SND(cohcarrier_h1 M H (ring_module kg))
                             (j'(e0 d)) z')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"cs";"es";"";"";"eig";"dia"]
          (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`M:num`; `H:int->bool`; `k0:A ring`; `kf:B ring`; `j:A->B`;
    `s:num->bool`; `c0:num->A`; `e0:int->A`; `z:int^2^2->B`]
   MLCHI_EIGEN_DESCENT_DIA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "xe") (LABEL_TAC "xd"))))) THEN
  MP_TAC(ISPECL [`k0:A ring`; `M:num`; `H:int->bool`;
                 `ring_module (k0:A ring)`; `x:int^2^2->A`]
    MLCHI_PARABOLIC_HOMS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group (k0:A ring),ring_additive_group (kg:C ring))
     (j':A->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN ring_carrier (k0:A ring) /\ v IN ring_carrier k0 /\
          (j':A->C) u = j' v
          ==> u = v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:A ring`; `kg:C ring`; `j':A->C`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism];
    ALL_TAC] THEN
  EXISTS_TAC `cohcarrier_coeff_map M H (j':A->C) x` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k0:A ring`; `kg:C ring`]
      MLCHI_COEFF_MAP_PARABOLIC) THEN
    EXISTS_TAC `ring_module (k0:A ring)` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND];
    MATCH_MP_TAC(ISPEC `k0:A ring` MLLIFT_COEFF_MAP_NONZERO) THEN
    EXISTS_TAC `ring_module (k0:A ring)` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MLNW_USE_TAC "cs" (SPEC `l:num`) [] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k0:A ring`; `kg:C ring`] MLLIFT_EIGEN_ASCENT) THEN
    MAP_EVERY EXISTS_TAC [`ring_module (k0:A ring)`; `(c0:num->A) l`] THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                 RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `kg:C ring`; `j':A->C`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    MLNW_USE_TAC "es" (SPEC `d:int`) [] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `kg:C ring`; `M:num`; `H:int->bool`;
      `ring_module (k0:A ring)`; `ring_module (kg:C ring)`;
      `j':A->C`; `x:int^2^2->A`; `d:int`]
     MLCHI_COEFF_MAP_DIAMOND) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "xd" (MP_TAC o SPEC `d:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(ISPEC `k0:A ring` MLLIFT_COEFF_MAP_SMUL) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `kg:C ring`; `j':A->C`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE LOCALIZED MODULE IS NOT ZERO WHEN AN EIGENCLASS OVER A FIELD OF       *)
(* CHARACTERISTIC 0 HAS EIGENVALUES AT WHICH NO POLYNOMIAL OUTSIDE THE       *)
(* KERNEL OF th VANISHES. If the localized module of H^1(Gamma_H(M), r) at   *)
(* th were zero, one polynomial a outside the kernel would kill H^1 over r   *)
(* (the module is finitely generated over the polynomial ring); the classes  *)
(* over kx are combinations of the integral classes (the theorem on the      *)
(* classes that vanish on the elements of finite order), so a kills them,    *)
(* but it acts on the eigenclass by the scalar a(lam) <> 0.                  *)
(* ========================================================================= *)

(* A class over a field of characteristic 0 vanishes on the elements of     *)
(* finite order.                                                             *)

let MLNW_CLASS_FINITE_ORDER_ZERO = prove
 (`!(kx:W ring) M (H:int->bool) (z:int^2^2->W) g n.
        field kx /\ ring_char kx = 0 /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        z IN group_carrier(FST(cohcarrier_h1 M H (ring_module kx))) /\
        g IN cohcarrier_gamma_h M H /\ 0 < n /\
        group_pow (special_linear_group integer_ring) g n =
        group_id (special_linear_group integer_ring)
        ==> z g = ring_0 kx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`kx:W ring`; `M:num`; `H:int->bool`;
                 `ring_module (kx:W ring)`] MLLIFT_IN_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int^2^2->W`) THEN
  ASM_REWRITE_TAC[RING_MODULE_FST_SND] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h M H subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `g IN group_carrier(subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h M H))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:int^2^2->W) (group_id (special_linear_group integer_ring)) =
    ring_0 kx`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[SUBGROUP_GENERATED; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:int^2^2->W) g IN ring_carrier kx` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kx:W ring`; `M:num`; `H:int->bool`; `ring_additive_group (kx:W ring)`;
      `ring_mul (kx:W ring)`; `z:int^2^2->W`; `g:int^2^2`]
     COHCARRIER_H1_VALUES) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                    RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`g:int^2^2`; `n:num`] o
    MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL [`kx:W ring`; `ring_additive_group (kx:W ring)`;
                 `ring_mul (kx:W ring)`] MODULE_OF_NUM_SMUL) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `(z:int^2^2->W) g`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_OF_NUM] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < n ==> ~(n = 0)`]);;

(* A polynomial that kills the classes over r kills, with its coefficients   *)
(* mapped to a field kx of characteristic 0, every class over kx.            *)

let MLNW_CLASS_KILLED = prove
 (`!(r:R ring) (kx:W ring) (hh:R->W) M (H:int->bool) (sp:num->bool)
    (a:(num+int->num)->R) (z:int^2^2->W).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        field kx /\ ring_char kx = 0 /\ ring_homomorphism (r,kx) hh /\
        a IN ring_carrier(poly_ring r (cohcarrier_gens M sp)) /\
        (!y. y IN group_carrier(FST(cohcarrier_h1 M H (ring_module r)))
             ==> cohcarrier_heckedata_op_alg_hom r
                  (FST(cohcarrier_h1 M H (ring_module r)),
                   SND(cohcarrier_h1 M H (ring_module r)))
                  (cohcarrier_gens M sp)
                  (cohcarrier_op_family M H (ring_module r)) a y =
                 group_id(FST(cohcarrier_h1 M H (ring_module r)))) /\
        z IN group_carrier(FST(cohcarrier_h1 M H (ring_module kx)))
        ==> cohcarrier_heckedata_op_alg_hom kx
             (FST(cohcarrier_h1 M H (ring_module kx)),
              SND(cohcarrier_h1 M H (ring_module kx)))
             (cohcarrier_gens M sp)
             (cohcarrier_op_family M H (ring_module kx)) (hh o a) z =
            group_id(FST(cohcarrier_h1 M H (ring_module kx)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"kil";""] (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`kx:W ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Gk = FST(cohcarrier_h1 M H (ring_module (kx:W ring)))` THEN
  ABBREV_TAC `ek = SND(cohcarrier_h1 M H (ring_module (kx:W ring)))` THEN
  ABBREV_TAC `opk = cohcarrier_op_family M H (ring_module (kx:W ring))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ophom") (LABEL_TAC "opcom"))) THEN
  SUBGOAL_THEN `cohcarrier_h1 M H (ring_module (kx:W ring)) = (Gk,ek)`
  (LABEL_TAC "pk") THENL
   [MAP_EVERY EXPAND_TAC ["Gk"; "ek"] THEN REWRITE_TAC[PAIR]; ALL_TAC] THEN
  ABBREV_TAC `q = (hh:R->W) o (a:(num+int->num)->R)` THEN
  SUBGOAL_THEN
   `(q:(num+int->num)->W) IN
    ring_carrier(poly_ring kx (cohcarrier_gens M sp))`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = cohcarrier_heckedata_op_alg_hom (kx:W ring)
         (Gk:(int^2^2->W)group,ek) (cohcarrier_gens M sp) opk
         (q:(num+int->num)->W)` THEN
  SUBGOAL_THEN
   `module_homomorphism (kx:W ring) ((Gk:(int^2^2->W)group,ek),(Gk,ek))
     (P:(int^2^2->W)->(int^2^2->W))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kx:W ring`; `Gk:(int^2^2->W)group`;
      `ek:W->(int^2^2->W)->(int^2^2->W)`; `cohcarrier_gens M sp`;
      `opk:num+int->(int^2^2->W)->(int^2^2->W)`]
     COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o SPEC `q:(num+int->num)->W` o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`kx:W ring`; `Gk:(int^2^2->W)group`;
      `ek:W->(int^2^2->W)->(int^2^2->W)`;
      `IMAGE (opk:num+int->(int^2^2->W)->(int^2^2->W))
             (cohcarrier_gens M sp)`] MODULE_BICOMMUTANT_FAMILY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN USE_THEN "opcom" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kx:W ring`; `M:num`; `H:int->bool`; `z:int^2^2->W`]
    COHCARRIER_MEM_SPAN_INT_OF_FORALL_IS_OF_FIN_ORDER_APPLY_EQ_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:int^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC MLNW_CLASS_FINITE_ORDER_ZERO THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `H:int->bool`; `n:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE
   `!c. (s:A->bool) SUBSET {w | w IN c /\ (f:A->B) w IN {i}}
        ==> z IN s ==> f z = i`) THEN
  EXISTS_TAC `group_carrier(Gk:(int^2^2->W)group)` THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC
     [`Gk:(int^2^2->W)group`; `ek:W->(int^2^2->W)->(int^2^2->W)`] THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `w:int^2^2->W` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:int^2^2->int` (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (FST(ring_module integer_ring),FST(ring_module (r:R ring)))
     (ring_of_int r) /\
    group_homomorphism
     (FST(ring_module (r:R ring)),FST(ring_module (kx:W ring))) (hh:R->W)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MODULE_FST_SND] THEN CONJ_TAC THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  ABBREV_TAC
   `yr = cohcarrier_coeff_map M H (ring_of_int (r:R ring))
           (y:int^2^2->int)` THEN
  SUBGOAL_THEN
   `(yr:int^2^2->R) IN
    group_carrier(FST(cohcarrier_h1 M H (ring_module r)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "yr" THEN
    MATCH_MP_TAC(ISPECL [`integer_ring`; `r:R ring`]
      MLLIFT_COEFF_MAP_IN_H1) THEN
    EXISTS_TAC `ring_module integer_ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (cohcarrier_gamma_h M H)
      (\g. ring_of_int (kx:W ring) ((y:int^2^2->int) g)) =
    cohcarrier_coeff_map M H (hh:R->W) yr`
  SUBST1_TAC THENL
   [EXPAND_TAC "yr" THEN
    REWRITE_TAC[cohcarrier_coeff_map; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[o_THM; RESTRICTION] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]
      RING_HOMOMORPHISM_RING_OF_INT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `kx:W ring`; `hh:R->W`; `M:num`; `H:int->bool`;
    `sp:num->bool`; `a:(num+int->num)->R`; `yr:int^2^2->R`]
   MLLIFT_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MLNW_USE_TAC "kil" (SPEC `yr:int^2^2->R`) [] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `kx:W ring`; `M:num`; `H:int->bool`;
    `ring_module (r:R ring)`; `ring_module (kx:W ring)`; `hh:R->W`]
   MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  SIMP_TAC[group_homomorphism]);;

(* The localized module is not zero. *)

let MLNW_LOCALIZED_NONZERO = prove
 (`!(r:R ring) M (H:int->bool) (sp:num->bool) (k:K ring) (alg:R->K)
    (th:num+int->K) (kx:W ring) (hh:R->W) (lam:num+int->W) (z:int^2^2->W).
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        field k /\ ring_homomorphism (r,k) alg /\
        (!t. th t IN ring_carrier k) /\ noetherian_ring r /\
        field kx /\ ring_char kx = 0 /\ ring_homomorphism (r,kx) hh /\
        z IN group_carrier(FST(cohcarrier_h1 M H (ring_module kx))) /\
        ~(z = group_id(FST(cohcarrier_h1 M H (ring_module kx)))) /\
        (!t. t IN cohcarrier_gens M sp
             ==> lam t IN ring_carrier kx /\
                 cohcarrier_op_family M H (ring_module kx) t z =
                 SND(cohcarrier_h1 M H (ring_module kx)) (lam t) z) /\
        (!p. p IN ring_carrier(poly_ring r (cohcarrier_gens M sp)) /\
             ~(poly_extend (r,k) alg th p = ring_0 k)
             ==> ~(poly_extend (r,kx) hh lam p = ring_0 kx))
        ==> ~(group_carrier(FST(cohcarrier_ml_at r M H sp k alg th)) =
              {group_id(FST(cohcarrier_ml_at r M H sp k alg th))})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"";"";"";"";"eig";"unit"]
          (CONJUNCTS th))) THEN
  REWRITE_TAC[GSYM trivial_group] THEN
  PURE_REWRITE_TAC[cohcarrier_ml_at; cohcarrier_heckedata_ml] THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[]) THEN
  MP_TAC(ISPECL [`kx:W ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
    MLLIFT_HECKEDATA_HYPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[]) THEN
  MP_TAC(ISPECL
   [`poly_ring (r:R ring) (cohcarrier_gens M sp)`;
    `ring_carrier(poly_ring (r:R ring) (cohcarrier_gens M sp)) DIFF
     cohcarrier_heckedata_mtheta r (cohcarrier_gens M sp) (k:K ring) alg th`;
    `cohcarrier_heckedata_module (r:R ring)
      (FST(cohcarrier_h1 M H (ring_module r)),
       SND(cohcarrier_h1 M H (ring_module r)))
      (cohcarrier_gens M sp)
      (cohcarrier_op_family M H (ring_module r))`]
   TRIVIAL_MODULE_LOCALIZATION_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MULTSYS_NONPRIME THEN
      MATCH_MP_TAC COHCARRIER_HECKEDATA_MTHETA_PRIME THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_COHCARRIER_HECKEDATA_MODULE THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`; `sp:num->bool`]
        MLLIFT_HECKEDATA_FINITELY_GENERATED) THEN
      ASM_REWRITE_TAC[cohcarrier_heckedata_module]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cohcarrier_heckedata_module; module_annihilator; IN_ELIM_THM;
              IN_DIFF; cohcarrier_heckedata_mtheta; ring_kernel] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(num+int->num)->R` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(poly_extend (r:R ring,k:K ring) alg th (a:(num+int->num)->R) =
      ring_0 k)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(poly_extend (r:R ring,kx:W ring) hh lam (a:(num+int->num)->R) =
      ring_0 kx)`
  ASSUME_TAC THENL
   [USE_THEN "unit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `kx:W ring`; `hh:R->W`; `M:num`; `H:int->bool`;
    `sp:num->bool`; `a:(num+int->num)->R`; `z:int^2^2->W`]
   MLNW_CLASS_KILLED) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`kx:W ring`; `FST(cohcarrier_h1 M H (ring_module (kx:W ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (kx:W ring)))`;
    `cohcarrier_gens M sp`;
    `cohcarrier_op_family M H (ring_module (kx:W ring))`;
    `lam:num+int->W`; `z:int^2^2->W`] MLLIFT_HECKEDATA_EIGENVECTOR)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(hh:R->W) o (a:(num+int->num)->R)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `kx:W ring`; `kx:W ring`; `hh:R->W`; `I:W->W`;
    `lam:num+int->W`; `a:(num+int->num)->R`] POLY_EXTEND_COMPOSE_COEFFS) THEN
  ASM_REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I; I_O_ID] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kx:W ring`; `FST(cohcarrier_h1 M H (ring_module (kx:W ring)))`;
    `SND(cohcarrier_h1 M H (ring_module (kx:W ring)))`;
    `poly_extend (r:R ring,kx:W ring) hh lam (a:(num+int->num)->R)`;
    `z:int^2^2->W`]
   FIELD_MODULE_SMUL_EQ_ID) THEN
  ASM_REWRITE_TAC[POLY_EXTEND]);;

(* ========================================================================= *)
(* POLYNOMIALS AT A POINT OF A LOCAL RING OF OPERATORS. tt a ring with a     *)
(* residue map pF onto k (so tt is local), an algebra over r by hco, with    *)
(* elements hopv g of residues thv g; xi a homomorphism of tt into a field   *)
(* kx. A polynomial p over r in the variables g with p(thv) <> 0 in k has    *)
(* p(xi(hopv)) <> 0 in kx: the element p(hopv) of tt has the residue         *)
(* p(thv), so it is a unit, and xi maps units to units.                      *)
(* ========================================================================= *)

let MLNW_POINT_EVAL = prove
 (`!(r:R ring) (tt:E ring) (k:K ring) (kx:W ring) (alg:R->K) (pF:E->K)
    (xi:E->W) (hco:R->E) (hopv:G->E) (thv:G->K) (gens:G->bool).
        residue_map (tt,k) pF /\ ring_homomorphism (r,tt) hco /\
        ring_homomorphism (tt,kx) xi /\ field kx /\
        (!c. c IN ring_carrier r ==> pF(hco c) = alg c) /\
        (!g. g IN gens ==> hopv g IN ring_carrier tt /\ pF(hopv g) = thv g)
        ==> !p. p IN ring_carrier(poly_ring r gens) /\
                ~(poly_extend (r,k) alg thv p = ring_0 k)
                ==> ~(poly_extend (r,kx) (xi o hco) (xi o hopv) p =
                      ring_0 kx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `p:(G->num)->R` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residue_map]) THEN
  SUBGOAL_THEN `ring_homomorphism (tt:E ring,k:K ring) pF` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (hopv:G->E) gens SUBSET ring_carrier tt` ASSUME_TAC
  THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u = poly_extend (r:R ring,tt:E ring) hco (hopv:G->E) p` THEN
  SUBGOAL_THEN `(u:E) IN ring_carrier tt` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
  SUBGOAL_THEN `(pF:E->K) u = poly_extend (r:R ring,k) alg (thv:G->K) p`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPECL
     [`r:R ring`; `tt:E ring`; `k:K ring`; `hco:R->E`; `gens:G->bool`;
      `hopv:G->E`; `pF:E->K`; `p:(G->num)->R`]
     POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC POLY_EXTEND_EQ THEN EXISTS_TAC `gens:G->bool` THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `g:G` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `tt:E ring` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[o_THM];
      ASM_SIMP_TAC[o_THM];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (tt:E ring) u` ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `ring_kernel (tt:E ring,k:K ring) pF =
      {x | x IN ring_carrier tt /\ ~ring_unit tt x}`) THEN
    REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `u:E`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (r,kx) ((xi:E->W) o (hco:R->E)) (xi o (hopv:G->E)) p =
    xi (u:E)`
  SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC POLY_EXTEND_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `gens:G->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`tt:E ring`; `kx:W ring`; `xi:E->W`; `u:E`]
    RING_UNIT_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[FIELD_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* A Dirichlet character modulo L1 v (v a prime not dividing L1) that is 1   *)
(* at the residues = 1 modulo L1 is induced by a character modulo L1 (its    *)
(* conductor divides L1).                                                    *)
(* ------------------------------------------------------------------------- *)

let MLNW_CHARACTER_DESCENT = prove
 (`!L1 v (chi:num->complex).
        ~(L1 = 0) /\ prime v /\ ~(v divides L1) /\
        dirichlet_character (L1 * v) chi /\
        (!a. coprime(a,L1 * v) /\ (a == 1) (mod L1) ==> chi a = Cx(&1))
        ==> ?chi1. dirichlet_character L1 chi1 /\
                   (!j. coprime(j,L1 * v) ==> chi j = chi1 j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "triv"))))) THEN
  SUBGOAL_THEN `~(v = 0) /\ ~(L1 * v = 0) /\ coprime(L1,v) /\ 2 <= v`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN
    ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ; COPRIME_SYM; PRIME_GE_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L1 * v:num`; `chi:num->complex`]
    PRIMITIVE_CHARACTER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `c':num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
     (LABEL_TAC "ind"))))) THEN
  REWRITE_TAC[primitive_character] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prim")) THEN
  SUBGOAL_THEN `r divides L1` ASSUME_TAC THENL
   [ASM_CASES_TAC `v divides r` THENL
     [ALL_TAC;
      SUBGOAL_THEN `coprime(r:num,v)` MP_TAC THENL
       [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]; ALL_TAC] THEN
      UNDISCH_TAC `r divides L1 * v` THEN CONV_TAC NUMBER_RULE] THEN
    UNDISCH_TAC `v divides r` THEN
    GEN_REWRITE_TAC LAND_CONV [MLNW_DIVIDES] THEN
    DISCH_THEN(X_CHOOSE_THEN `r':num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `r' divides L1` ASSUME_TAC THENL
     [MP_TAC(SPECL [`r':num`; `L1:num`; `v:num`] DIVIDES_LMUL2_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `v * r' divides L1 * v` THEN REWRITE_TAC[MULT_AC];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(r' = 0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `v * 0 divides L1 * v` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(r':num = v * r')` ASSUME_TAC THENL
     [MP_TAC(SPECL [`1`; `v:num`; `r':num`] LT_MULT_RCANCEL) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      SUBGOAL_THEN `1 < v` (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC `2 <= v` THEN ARITH_TAC; ALL_TAC] THEN
      MATCH_ACCEPT_TAC LT_IMP_NE;
      ALL_TAC] THEN
    REMOVE_THEN "prim" (MP_TAC o SPEC `r':num`) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`v:num`; `L1:num`; `a:num`; `1`]
      CHINESE_REMAINDER_USUAL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[COPRIME_SYM]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:num == a) (mod (v * r'))` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(x:num == a) (mod v)`; `(x == 1) (mod L1)`; `(a == 1) (mod r')`;
        `r' divides L1`; `coprime(L1:num,v)`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(x,L1 * v)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(x:num == a) (mod v)`; `(x == 1) (mod L1)`;
        `coprime(a,v * r')`] THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    USE_THEN "triv" (MP_TAC o SPEC `x:num`) THEN
    USE_THEN "ind" (MP_TAC o SPEC `x:num`) THEN
    MLNW_ASM_REWRITE_BUT ["triv"; "ind"] [] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`v * r':num`; `c':num->complex`; `x:num`; `a:num`]
      DIRICHLET_CHARACTER_CONG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\j. if coprime(j,L1) then (c':num->complex) j else Cx(&0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
    EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(j:num,L1)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `coprime(j,L1 * v)` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "ind" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE EIGEN-SYSTEM GOES DOWN TO THE LEVEL L1 (classes over a field of       *)
(* characteristic 0).                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The twist is undone: if cd is a character of the units modulo L with      *)
(* values of odd order n that is 1 on H, and d d u lies in H, then           *)
(* cd(d) cd(u)^((n+1)/2) = 1.                                                *)
(* ------------------------------------------------------------------------- *)

let MLNW_TWIST_IDENTITY = prove
 (`!(kx:W ring) L (H:int->bool) (cd:int->W) n d u.
        ODD n /\
        (!e. e IN group_carrier(unit_group(integer_mod_ring L))
             ==> cd e IN ring_carrier kx /\
                 ring_pow kx (cd e) n = ring_1 kx) /\
        (!e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                e' IN group_carrier(unit_group(integer_mod_ring L))
                ==> cd(ring_mul (integer_mod_ring L) e e') =
                    ring_mul kx (cd e) (cd e')) /\
        (!e. e IN H ==> cd e = ring_1 kx) /\
        d IN group_carrier(unit_group(integer_mod_ring L)) /\
        u IN group_carrier(unit_group(integer_mod_ring L)) /\
        ring_mul (integer_mod_ring L)
          (ring_mul (integer_mod_ring L) d d) u IN H
        ==> ring_mul kx (cd d) (ring_pow kx (cd u) ((n + 1) DIV 2)) =
            ring_1 kx`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"cc";"cm";"ch";"";"";"hh"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `?e. (n + 1) DIV 2 = e /\ e * 2 = n + 1`
  (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [ODD_EXISTS]) THEN
    EXISTS_TAC `m + 1` THEN CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(cd:int->W) d IN ring_carrier kx /\ cd u IN ring_carrier kx /\
    ring_pow kx (cd d) n = ring_1 kx /\ ring_pow kx (cd u) n = ring_1 kx`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul kx (ring_mul kx ((cd:int->W) d) (cd d)) (cd u) = ring_1 kx`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (integer_mod_ring L) d d IN
      group_carrier(unit_group(integer_mod_ring L))`
    ASSUME_TAC THENL
     [UNDISCH_TAC `d IN group_carrier(unit_group(integer_mod_ring L))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[RING_UNIT_MUL];
      ALL_TAC] THEN
    USE_THEN "cm" (MP_TAC o SPECL
     [`ring_mul (integer_mod_ring L) d d`; `u:int`]) THEN
    REMOVE_THEN "cm" (MP_TAC o SPECL [`d:int`; `d:int`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ch" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow kx (ring_pow kx ((cd:int->W) u) e) n = ring_1 kx /\
    ring_pow kx (ring_pow kx (cd u) e) 2 = cd u`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
      ASM_SIMP_TAC[RING_POW_POW; RING_POW_ADD; RING_POW_1; RING_MUL_LID]];
    ALL_TAC] THEN
  MATCH_MP_TAC MLRPB_RING_ODD_POW_1 THEN EXISTS_TAC `n:num` THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_MUL_POW] THEN
  ASM_SIMP_TAC[RING_POW_2; RING_MUL_LID; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* In a field kx of characteristic 0 the elements algebraic over the prime   *)
(* field form a field that embeds in the complex numbers, and it contains    *)
(* the roots of unity of kx and the eigenvalues of the Hecke operators on    *)
(* the classes with coefficients in kx (the pieces of the proof of           *)
(* MLRPB_EIGENFORM_CORE of FLT/ml_aut_repchi_form.ml, as one statement).     *)
(* ------------------------------------------------------------------------- *)

let MLNW_ALGEBRAIC_SUBFIELD = prove
 (`!(kx:W ring).
        field kx /\ ring_char kx = 0
        ==> ?s0 (j':W->complex).
              field(subring_generated kx s0) /\
              ring_homomorphism (subring_generated kx s0,kx) I /\
              ring_homomorphism (subring_generated kx s0,complex_ring) j' /\
              (!u n. u IN ring_carrier kx /\ ~(n = 0) /\
                     ring_pow kx u n = ring_1 kx
                     ==> u IN ring_carrier(subring_generated kx s0)) /\
              (!M (H:int->bool) l c (z:int^2^2->W).
                     ~(M = 0) /\
                     H subgroup_of unit_group(integer_mod_ring M) /\
                     ~(l = 0) /\ c IN ring_carrier kx /\
                     z IN group_carrier
                           (FST(cohcarrier_h1 M H (ring_module kx))) /\
                     ~(z = group_id
                            (FST(cohcarrier_h1 M H (ring_module kx)))) /\
                     cohcarrier_hecke_t M H l (ring_module kx) z =
                     SND(cohcarrier_h1 M H (ring_module kx)) c z
                     ==> c IN ring_carrier(subring_generated kx s0))`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (subfield_generated (kx:W ring) {},kx) I`
  (LABEL_TAC "fe") THENL
   [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subfield_generated (kx:W ring) {},kx) I`
  ASSUME_TAC THENL
   [USE_THEN "fe" MP_TAC THEN
    SIMP_TAC[field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPEC `kx:W ring` MLRPB_ALGEBRAIC_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j':W->complex`) THEN
  USE_THEN "fe" (ASSUME_TAC o MATCH_MP FIELD_ALGEBRAIC_OVER) THEN
  MAP_EVERY EXISTS_TAC
   [`{y:W | algebraic_over (subfield_generated kx {},kx) I y}`;
    `j':W->complex`] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier
              (subring_generated (kx:W ring)
                {y | algebraic_over (subfield_generated kx {},kx) I y}) <=>
        algebraic_over (subfield_generated kx {},kx) I y`
  (LABEL_TAC "k0c") THENL
   [USE_THEN "fe" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
                   (MATCH_MP SUBRING_OF_ALGEBRAIC_OVER th)]) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I];
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`u:W`; `n:num`] THEN STRIP_TAC THEN
    USE_THEN "k0c" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`I:W->W`; `subfield_generated (kx:W ring) {}`; `kx:W ring`;
      `u:W`; `n:num`] ALGEBRAIC_OVER_POW_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_1 THEN USE_THEN "fe" ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "k0c" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fe" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC th)]) THEN
    MATCH_MP_TAC MLRPB_HECKE_EIGENVALUE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`M:num`; `H:int->bool`; `l:num`; `z:int^2^2->W`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]]);;

(* ------------------------------------------------------------------------- *)
(* A nonzero parabolic class of Gamma_0(n0) over C that is an eigenvector of *)
(* the T_l, l in a set s of primes not dividing n0, gives a common           *)
(* eigenfunction g0 of all the Hecke operators of level n0 with the trivial  *)
(* character whose eigenvalues at s are those of the class.                  *)
(* ------------------------------------------------------------------------- *)

let MLNW_GAMMA0_EIGENFORM = prove
 (`!n0 (s:num->bool) (cy:num->complex) (y:int^2^2->complex).
        ~(n0 = 0) /\
        (!l. l IN s ==> prime l /\ ~(l divides n0)) /\
        y IN period_parabolic_homs
              (cohcarrier_gamma_h n0
                (group_carrier(unit_group(integer_mod_ring n0))))
              (ring_module complex_ring) /\
        ~(y = group_id(FST(cohcarrier_h1 n0
                 (group_carrier(unit_group(integer_mod_ring n0)))
                 (ring_module complex_ring)))) /\
        (!l. l IN s
             ==> cohcarrier_hecke_t n0
                   (group_carrier(unit_group(integer_mod_ring n0))) l
                   (ring_module complex_ring) y =
                 SND(cohcarrier_h1 n0
                      (group_carrier(unit_group(integer_mod_ring n0)))
                      (ring_module complex_ring)) (cy l) y)
        ==> ?g0 lam0.
              g0 IN cusp_forms_character (&2) n0 (chi_0 n0) /\
              ~(!z. z IN upper_halfplane ==> g0 z = Cx(&0)) /\
              (!m z. ~(m = 0) /\ z IN upper_halfplane
                     ==> hecke_operator_level n0 m (&2) g0 z =
                         lam0 m * g0 z) /\
              (!l. l IN s ==> lam0 l = cy l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"sp";"";"";"ev"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(y:int^2^2->complex) IN
    group_carrier(FST(cohcarrier_h1 n0
      (group_carrier(unit_group(integer_mod_ring n0)))
      (ring_module complex_ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `n0:num`;
      `group_carrier(unit_group(integer_mod_ring n0))`;
      `ring_module complex_ring`; `y:int^2^2->complex`]
     MLCHI_PARABOLIC_HOMS_GEN) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n0:num`; `group_carrier(unit_group(integer_mod_ring n0))`;
    `chi_0 n0`; `s:num->bool`; `y:int^2^2->complex`; `cy:num->complex`]
   MLCHI_EIGENFORM_CHI) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; DIRICHLET_CHARACTER_CHI_0] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `1` THEN REWRITE_TAC[ARITH; chi_0] THEN
      SIMP_TAC[COMPLEX_POW_1];
      EXISTS_TAC `1` THEN REWRITE_TAC[DIVIDES_1; chi_0] THEN CONJ_TAC THENL
       [MESON_TAC[DIVIDES_ONE; PRIME_1]; SIMP_TAC[]];
      ASM_MESON_TAC[];
      X_GEN_TAC `d:int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`complex_ring`; `n0:num`; `FST(ring_module complex_ring)`;
        `SND(ring_module complex_ring)`; `d:int`; `y:int^2^2->complex`]
       COHCARRIER_DIAMOND_TOP) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `coprime(num_of_int d,n0)` ASSUME_TAC THENL
       [MP_TAC(SPECL [`n0:num`; `d:int`] MLCHI_IN_UNITS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[chi_0] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`complex_ring`;
        `cohcarrier_h1 n0 (group_carrier(unit_group(integer_mod_ring n0)))
           (ring_module complex_ring)`] MODULE_1_SMUL_GEN) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
        REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`n0:num`; `chi_0 n0`; `s:num->bool`; `cy:num->complex`;
    `f:complex->complex`] MLCHI_COMMON_EIGENFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gnz")
     (CONJUNCTS_THEN2 (LABEL_TAC "com") (LABEL_TAC "evs"))))) THEN
  USE_THEN "com" (X_CHOOSE_THEN `lam:num->complex` (LABEL_TAC "lam") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MAP_EVERY EXISTS_TAC [`g0:complex->complex`; `lam:num->complex`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "gnz" ACCEPT_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "gnz" (MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:complex` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "lam" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w0:complex`) THEN
    REMOVE_THEN "evs" (MP_TAC o SPECL [`l:num`; `w0:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* The complex side as one statement: a class z of level L1 v in the         *)
(* chi-part and a class y of Gamma_0(n0), v not dividing n0, whose           *)
(* eigenvalues at the primes l outside sp not dividing L1 v are related by   *)
(* cy(l) chi1(l)^((nn+1)/2) = c(l), give a class z1 of level L1 in the       *)
(* chi1-part with the eigenvalues of z (MLNW_GAMMA0_EIGENFORM,               *)
(* MLNW_OLD_FORM, MLNW_OLD_CLASS_COMPLEX).                                   *)
(* ------------------------------------------------------------------------- *)

let MLNW_COMPLEX_CORE = prove
 (`!L1 v (H:int->bool) (H1:int->bool) (chi:num->complex)
    (chi1:num->complex) nn (sp:num->bool) n0 (c:num->complex)
    (cy:num->complex) (z:int^2^2->complex) (y:int^2^2->complex).
        ~(L1 = 0) /\ prime v /\ ~(v divides L1) /\ FINITE sp /\
        H subgroup_of unit_group(integer_mod_ring (L1 * v)) /\
        H1 subgroup_of unit_group(integer_mod_ring L1) /\
        dirichlet_character (L1 * v) chi /\
        ODD nn /\ (!d. coprime(d,L1 * v) ==> chi d pow nn = Cx(&1)) /\
        (?m. m divides L1 * v /\
             (!w. prime w /\ w divides m ==> ~(w EXP 2 divides L1 * v)) /\
             (!d. coprime(d,L1 * v) /\ (d == 1) (mod m)
                  ==> chi d = Cx(&1))) /\
        dirichlet_character L1 chi1 /\
        (!j. coprime(j,L1 * v) ==> chi j = chi1 j) /\
        (!d. coprime(d,L1) ==> chi1 d pow nn = Cx(&1)) /\
        (!d. d IN H1 ==> chi1(num_of_int d) = Cx(&1)) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h (L1 * v) H)
                                   (ring_module complex_ring) /\
        ~(z = group_id(FST(cohcarrier_h1 (L1 * v) H
                             (ring_module complex_ring)))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring (L1 * v)))
             ==> cohcarrier_diamond (L1 * v) H d z =
                 SND(cohcarrier_h1 (L1 * v) H (ring_module complex_ring))
                    (chi(num_of_int d)) z) /\
        (!l. prime l /\ (~(l IN sp) /\ ~(l divides L1 * v) \/ l divides L1)
             ==> cohcarrier_hecke_t (L1 * v) H l (ring_module complex_ring) z =
                 SND(cohcarrier_h1 (L1 * v) H (ring_module complex_ring))
                    (c l) z) /\
        ~(n0 = 0) /\ ~(v divides n0) /\
        (!q. prime q /\ q divides n0 ==> q divides L1 * v) /\
        y IN period_parabolic_homs
              (cohcarrier_gamma_h n0
                (group_carrier(unit_group(integer_mod_ring n0))))
              (ring_module complex_ring) /\
        ~(y = group_id(FST(cohcarrier_h1 n0
                 (group_carrier(unit_group(integer_mod_ring n0)))
                 (ring_module complex_ring)))) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides L1 * v)
             ==> cohcarrier_hecke_t n0
                   (group_carrier(unit_group(integer_mod_ring n0))) l
                   (ring_module complex_ring) y =
                 SND(cohcarrier_h1 n0
                      (group_carrier(unit_group(integer_mod_ring n0)))
                      (ring_module complex_ring)) (cy l) y) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides L1 * v)
             ==> cy l * chi1 l pow ((nn + 1) DIV 2) = c l)
        ==> ?z1. z1 IN period_parabolic_homs (cohcarrier_gamma_h L1 H1)
                                             (ring_module complex_ring) /\
                 ~(z1 = group_id(FST(cohcarrier_h1 L1 H1
                                      (ring_module complex_ring)))) /\
                 (!d. coprime(d,L1)
                      ==> cohcarrier_diamond L1 H1 (&d rem &L1) z1 =
                          SND(cohcarrier_h1 L1 H1 (ring_module complex_ring))
                             (chi1 d) z1) /\
                 (!m. prime m /\
                      (~(m IN sp) /\ ~(m divides L1 * v) \/ m divides L1)
                      ==> cohcarrier_hecke_t L1 H1 m
                            (ring_module complex_ring) z1 =
                          SND(cohcarrier_h1 L1 H1 (ring_module complex_ring))
                             (c m) z1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"";"odd";"ram";"";"chc";"ord";"ch1";"";"";
           "dia";"ev";"";"";"n0p";"";"";"evy";"rel"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(L1 * v = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM] (ISPECL
   [`n0:num`; `{l | prime l /\ ~(l IN sp) /\ ~(l divides L1 * v)}`;
    `cy:num->complex`; `y:int^2^2->complex`] MLNW_GAMMA0_EIGENFORM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MLNW_USE_TAC "n0p" (SPEC `l:num`) [];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:complex->complex`
   (X_CHOOSE_THEN `lam0:num->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "g0nz")
       (CONJUNCTS_THEN2 (LABEL_TAC "g0ev") (LABEL_TAC "lamy")))))) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM] (ISPECL
   [`L1:num`; `v:num`; `H:int->bool`; `H1:int->bool`; `chi:num->complex`;
    `chi1:num->complex`;
    `{l | prime l /\ (~(l IN sp) /\ ~(l divides L1 * v) \/ l divides L1)}`;
    `c:num->complex`; `z:int^2^2->complex`] MLNW_OLD_CLASS_COMPLEX)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `nn:num` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:complex->complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`L1:num`; `v:num`; `n0:num`; `chi:num->complex`; `chi1:num->complex`;
    `nn:num`; `g:complex->complex`; `g0:complex->complex`; `chi_0 n0`;
    `lam0:num->complex`; `c:num->complex`;
    `sp UNION {q | prime q /\ q divides L1 * v}`] MLNW_OLD_FORM) THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0; IN_UNION; IN_ELIM_THM;
                  FINITE_UNION] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{q | q divides L1 * v}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    SIMP_TAC[];
    REWRITE_TAC[chi_0] THEN SIMP_TAC[];
    X_GEN_TAC `q:num` THEN ASM_CASES_TAC `prime q` THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`q:num`; `w:complex`] THEN
    ASM_CASES_TAC `prime q` THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE CLASS OF LEVEL L1 OVER A FIELD kx OF CHARACTERISTIC 0. A nonzero      *)
(* class z of Gamma_H(L1 v) over kx, an eigenvector of the T_l (l a prime    *)
(* outside sp not dividing L1 v, or a prime dividing L1) with eigenvalues    *)
(* ct(l) and of the diamonds with the character cd (of odd order, trivial on *)
(* H and on the units = 1 modulo L1), non-Eisenstein at a prime l0, together *)
(* with a nonzero parabolic class y of Gamma_0(n0), v not dividing n0, with  *)
(* the twisted eigenvalues cd(d) ct(l) (d d l in H), gives a nonzero class   *)
(* z1 of Gamma_H1(L1) over kx with the eigenvalues ct(l) and the diamonds    *)
(* cd(lift): dl lifts the residues prime to L1 to residues prime to L1 v,    *)
(* and cd(lift d1) = 1 for d1 in H1. Proof: the field k0 of the algebraic    *)
(* elements of kx with j' : k0 -> C, the classes over C, MLNW_COMPLEX_CORE,  *)
(* and back to kx.                                                           *)
(* ========================================================================= *)

let MLNW_FIELD_CLASS = prove
 (`!L1 v (H:int->bool) (H1:int->bool) (sp:num->bool) (vq:num->bool)
    (kx:W ring) (ct:num->W) (cd:int->W) (dl:num->num) nn l0 n0
    (z:int^2^2->W) (y:int^2^2->W).
        ~(L1 = 0) /\ prime v /\ ~(v divides L1) /\ FINITE sp /\
        H subgroup_of unit_group(integer_mod_ring (L1 * v)) /\
        H1 subgroup_of unit_group(integer_mod_ring L1) /\
        ODD nn /\
        (!u. u IN group_carrier(unit_group(integer_mod_ring (L1 * v)))
             ==> (u pow nn) rem &(L1 * v) IN H) /\
        FINITE vq /\
        (!w. w IN vq
             ==> prime w /\ w divides L1 * v /\ ~(w EXP 2 divides L1 * v)) /\
        (!u. u IN group_carrier(unit_group(integer_mod_ring (L1 * v))) /\
             (!w. w IN vq ==> (u == &1) (mod &w))
             ==> u IN H) /\
        field kx /\ ring_char kx = 0 /\
        (!l. prime l /\ (~(l IN sp) /\ ~(l divides L1 * v) \/ l divides L1)
             ==> ct l IN ring_carrier kx) /\
        (!e. e IN group_carrier(unit_group(integer_mod_ring (L1 * v)))
             ==> cd e IN ring_carrier kx) /\
        (!e e'. e IN group_carrier(unit_group(integer_mod_ring (L1 * v))) /\
                e' IN group_carrier(unit_group(integer_mod_ring (L1 * v)))
                ==> cd(ring_mul (integer_mod_ring (L1 * v)) e e') =
                    ring_mul kx (cd e) (cd e')) /\
        (!e. e IN H ==> cd e = ring_1 kx) /\
        (!e. e IN group_carrier(unit_group(integer_mod_ring (L1 * v))) /\
             (e == &1) (mod &L1)
             ==> cd e = ring_1 kx) /\
        (!d. coprime(d,L1)
             ==> (dl d == d) (mod L1) /\ coprime(dl d,L1 * v)) /\
        (!d1. d1 IN H1
              ==> cd(&(dl(num_of_int d1)) rem &(L1 * v)) = ring_1 kx) /\
        prime l0 /\ ~(l0 IN sp) /\ ~(l0 divides L1 * v) /\
        (l0 == 1) (mod (L1 * v)) /\
        ~(ct l0 = ring_of_num kx (l0 + 1)) /\
        z IN group_carrier(FST(cohcarrier_h1 (L1 * v) H (ring_module kx))) /\
        ~(z = group_id(FST(cohcarrier_h1 (L1 * v) H (ring_module kx)))) /\
        (!l. prime l /\ (~(l IN sp) /\ ~(l divides L1 * v) \/ l divides L1)
             ==> cohcarrier_hecke_t (L1 * v) H l (ring_module kx) z =
                 SND(cohcarrier_h1 (L1 * v) H (ring_module kx)) (ct l) z) /\
        (!e. e IN group_carrier(unit_group(integer_mod_ring (L1 * v)))
             ==> cohcarrier_diamond (L1 * v) H e z =
                 SND(cohcarrier_h1 (L1 * v) H (ring_module kx)) (cd e) z) /\
        ~(n0 = 0) /\ ~(v divides n0) /\
        (!q. prime q /\ q divides n0 ==> q divides L1 * v) /\
        y IN period_parabolic_homs
              (cohcarrier_gamma_h n0
                (group_carrier(unit_group(integer_mod_ring n0))))
              (ring_module kx) /\
        ~(y = group_id(FST(cohcarrier_h1 n0
                 (group_carrier(unit_group(integer_mod_ring n0)))
                 (ring_module kx)))) /\
        (!l d. prime l /\ ~(l IN sp) /\ ~(l divides L1 * v) /\
               d IN group_carrier(unit_group(integer_mod_ring (L1 * v))) /\
               ring_mul (integer_mod_ring (L1 * v))
                 (ring_mul (integer_mod_ring (L1 * v)) d d)
                 (&l rem &(L1 * v)) IN H
               ==> cohcarrier_hecke_t n0
                     (group_carrier(unit_group(integer_mod_ring n0))) l
                     (ring_module kx) y =
                   SND(cohcarrier_h1 n0
                        (group_carrier(unit_group(integer_mod_ring n0)))
                        (ring_module kx)) (ring_mul kx (cd d) (ct l)) y)
        ==> ?z1. z1 IN group_carrier
                        (FST(cohcarrier_h1 L1 H1 (ring_module kx))) /\
                 ~(z1 = group_id(FST(cohcarrier_h1 L1 H1 (ring_module kx)))) /\
                 (!l. prime l /\
                      (~(l IN sp) /\ ~(l divides L1 * v) \/ l divides L1)
                      ==> cohcarrier_hecke_t L1 H1 l (ring_module kx) z1 =
                          SND(cohcarrier_h1 L1 H1 (ring_module kx))
                             (ct l) z1) /\
                 (!d1. d1 IN group_carrier(unit_group(integer_mod_ring L1))
                       ==> cohcarrier_diamond L1 H1 d1 z1 =
                           SND(cohcarrier_h1 L1 H1 (ring_module kx))
                              (cd(&(dl(num_of_int d1)) rem &(L1 * v))) z1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (s,t) -> if s = "" then ASSUME_TAC t else LABEL_TAC s t)
     (zip ["";"";"";"";"";"";"";"hp";"";"vq";"h1";"";"";"ctc";"cdc";"cdm";
           "cdh";"cdv";"dlp";"hh1";"";"";"";"";"";"";"";"zt";"zd";"";"";
           "n0p";"";"";"yt"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(L1 * v = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(nn = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:int^2^2->W) IN
    period_parabolic_homs (cohcarrier_gamma_h (L1 * v) H) (ring_module kx)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPB_PARABOLIC_OF_EIGENVALUE THEN
    MAP_EVERY EXISTS_TAC [`(ct:num->W) l0`; `l0:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "ctc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "zt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:int^2^2->W) IN
    group_carrier(FST(cohcarrier_h1 n0
      (group_carrier(unit_group(integer_mod_ring n0))) (ring_module kx)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`kx:W ring`; `n0:num`;
      `group_carrier(unit_group(integer_mod_ring n0))`;
      `ring_module (kx:W ring)`; `y:int^2^2->W`]
     MLCHI_PARABOLIC_HOMS_GEN) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `kx:W ring` MLNW_ALGEBRAIC_SUBFIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:W->bool` (X_CHOOSE_THEN `j':W->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ru")
       (LABEL_TAC "evk"))))))) THEN
  ABBREV_TAC `k0 = subring_generated (kx:W ring) s0` THEN
  SUBGOAL_THEN `ring_1 (kx:W ring) IN ring_carrier k0` (LABEL_TAC "k01") THENL
   [MP_TAC(ISPEC `k0:W ring` RING_1) THEN EXPAND_TAC "k0" THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j':W->complex)(ring_1 kx) = Cx(&1)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:W ring`; `complex_ring`; `j':W->complex`]
      RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN EXPAND_TAC "k0" THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier k0 /\ b IN ring_carrier k0
          ==> ring_mul kx a b IN ring_carrier (k0:W ring) /\
              (j':W->complex)(ring_mul kx a b) = j' a * j' b`
  (LABEL_TAC "k0m") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul (kx:W ring) = ring_mul k0` SUBST1_TAC THENL
     [EXPAND_TAC "k0" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k0:W ring`; `complex_ring`; `j':W->complex`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u n. u IN ring_carrier k0
          ==> ring_pow kx u n IN ring_carrier (k0:W ring) /\
              (j':W->complex)(ring_pow kx u n) = j' u pow n`
  (LABEL_TAC "jpow") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow (kx:W ring) = ring_pow k0` SUBST1_TAC THENL
     [EXPAND_TAC "k0" THEN REWRITE_TAC[RING_POW_SUBRING_GENERATED];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW] THEN
    MP_TAC(ISPECL [`k0:W ring`; `complex_ring`; `j':W->complex`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_POW] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L1 * v:num`; `H:int->bool`; `vq:num->bool`; `kx:W ring`; `kx:W ring`;
    `I:W->W`; `cd:int->W`; `nn:num`] MLRPB_CORE_CHARACTER) THEN
  REWRITE_TAC[I_THM; MLLIFT_RING_HOMOMORPHISM_I] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:int->W` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (CONJUNCTS_THEN2 (LABEL_TAC "e2")
   (CONJUNCTS_THEN2 (LABEL_TAC "uc") (CONJUNCTS_THEN2 (LABEL_TAC "ed")
     (LABEL_TAC "tr"))))))) THEN
  SUBGOAL_THEN `!x. (ee:int->W) x IN ring_carrier kx` (LABEL_TAC "eec") THENL
   [UNDISCH_TAC `mlcht_character kx (L1 * v) (ee:int->W)` THEN
    REWRITE_TAC[mlcht_character] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN group_carrier(unit_group(integer_mod_ring (L1 * v)))
        ==> ring_pow kx ((cd:int->W) e) nn = ring_1 kx`
  (LABEL_TAC "cdn") THENL
   [X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    USE_THEN "ed" (MP_TAC o SPEC `e:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "e2" MATCH_MP_TAC THEN
    USE_THEN "uc" (MP_TAC o SPEC `e:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. (ee:int->W) x IN ring_carrier k0` (LABEL_TAC "eek") THENL
   [X_GEN_TAC `x:int` THEN ASM_CASES_TAC `coprime(x:int,&(L1 * v))` THENL
     [USE_THEN "ru" MATCH_MP_TAC THEN EXISTS_TAC `nn:num` THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "e2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(ee:int->W) x = ring_0 kx` SUBST1_TAC THENL
       [UNDISCH_TAC `mlcht_character kx (L1 * v) (ee:int->W)` THEN
        REWRITE_TAC[mlcht_character] THEN ASM_SIMP_TAC[];
        MP_TAC(ISPEC `k0:W ring` RING_0) THEN EXPAND_TAC "k0" THEN
        REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN group_carrier(unit_group(integer_mod_ring (L1 * v)))
        ==> (cd:int->W) e IN ring_carrier k0`
  (LABEL_TAC "cdk") THENL
   [X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    USE_THEN "ru" MATCH_MP_TAC THEN EXISTS_TAC `nn:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ (~(l IN sp) /\ ~(l divides L1 * v) \/ l divides L1)
        ==> (ct:num->W) l IN ring_carrier k0`
  (LABEL_TAC "ctk") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "evk" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`L1 * v:num`; `H:int->bool`; `l:num`; `z:int^2^2->W`] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kx:W ring`; `s0:W->bool`; `j':W->complex`; `L1 * v:num`; `ee:int->W`;
    `nn:num`; `vq:num->bool`] MLRPB_COMPLEX_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `chi = \d:num. (j':W->complex)((ee:int->W)(&d))` THEN
  SUBGOAL_THEN
   `!d. (j':W->complex)((ee:int->W)(&d)) = (chi:num->complex) d`
  (LABEL_TAC "chd") THENL
   [EXPAND_TAC "chi" THEN REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "chd" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (K ALL_TAC) (LABEL_TAC "ram"))) THEN
  SUBGOAL_THEN
   `!d. coprime(d,L1 * v) ==> (chi:num->complex) d pow nn = Cx(&1)`
  (LABEL_TAC "oddn") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "chd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "jpow" (MP_TAC o SPECL [`(ee:int->W)(&d)`; `nn:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    SUBGOAL_THEN `ring_pow kx ((ee:int->W)(&d)) nn = ring_1 kx`
    SUBST1_TAC THENL
     [USE_THEN "e2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM num_coprime];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. coprime(d,L1 * v)
        ==> &d rem &(L1 * v) IN
            group_carrier(unit_group(integer_mod_ring (L1 * v))) /\
            (chi:num->complex) d = j'((cd:int->W)(&d rem &(L1 * v)))`
  (LABEL_TAC "chv") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(&d:int,&(L1 * v))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM num_coprime]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[MLCHI_IN_UNITS; INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ;
                   INT_OF_NUM_LT; LE_1; INT_COPRIME_LREM];
      USE_THEN "chd" (fun th -> REWRITE_TAC[GSYM th]) THEN AP_TERM_TAC THEN
      USE_THEN "e1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L1:num`; `v:num`; `chi:num->complex`]
    MLNW_CHARACTER_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    USE_THEN "chv" (MP_TAC o SPEC `a:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN `(cd:int->W)(&a rem &(L1 * v)) = ring_1 kx`
    SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    USE_THEN "cdv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`&a:int`; `&(L1 * v):int`] INT_REM_MOD_SELF) THEN
    SPEC_TAC(`&a rem &(L1 * v):int`,`x:int`) THEN GEN_TAC THEN
    UNDISCH_TAC `(a == 1) (mod L1)` THEN
    REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi1:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chc"))) THEN
  SUBGOAL_THEN
   `!d1. d1 IN group_carrier(unit_group(integer_mod_ring L1))
         ==> coprime(num_of_int d1,L1) /\ &(num_of_int d1):int = d1`
  (LABEL_TAC "u1") THENL
   [X_GEN_TAC `d1:int` THEN ASM_SIMP_TAC[MLCHI_IN_UNITS] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. coprime(d,L1)
        ==> coprime(dl d,L1 * v) /\
            (chi1:num->complex) d = chi((dl:num->num) d) /\
            chi1 d = j'((cd:int->W)(&(dl d) rem &(L1 * v))) /\
            &(dl d) rem &(L1 * v) IN
            group_carrier(unit_group(integer_mod_ring (L1 * v)))`
  (LABEL_TAC "c1v") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "dlp" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(chi1:num->complex) d = chi((dl:num->num) d)`
    ASSUME_TAC THENL
     [USE_THEN "chc" (MP_TAC o SPEC `(dl:num->num) d`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L1:num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `((dl:num->num) d == d) (mod L1)` THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    USE_THEN "chv" (MP_TAC o SPEC `(dl:num->num) d`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. coprime(d,L1) ==> (chi1:num->complex) d pow nn = Cx(&1)`
  (LABEL_TAC "ord") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "c1v" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN SUBST1_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
    USE_THEN "oddn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d1. d1 IN H1 ==> (chi1:num->complex)(num_of_int d1) = Cx(&1)`
  (LABEL_TAC "ch1") THENL
   [X_GEN_TAC `d1:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `d1 IN group_carrier(unit_group(integer_mod_ring L1))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    USE_THEN "u1" (MP_TAC o SPEC `d1:int`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "c1v" (MP_TAC o SPEC `num_of_int d1`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    USE_THEN "hh1" (MP_TAC o SPEC `d1:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; I_THM] (ISPECL
   [`L1 * v:num`; `H:int->bool`; `k0:W ring`; `kx:W ring`; `complex_ring`;
    `I:W->W`; `j':W->complex`;
    `{l | prime l /\ (~(l IN sp) /\ ~(l divides L1 * v) \/ l divides L1)}`;
    `ct:num->W`; `cd:int->W`; `z:int^2^2->W`] MLNW_CLASS_TRANSFER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN X_GEN_TAC `l:num` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_0];
      USE_THEN "ctk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zc:int^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "zct") (LABEL_TAC "zcd"))))) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) /\ ~(l divides L1 * v)
        ==> ?d. d IN group_carrier(unit_group(integer_mod_ring (L1 * v))) /\
                &l rem &(L1 * v) IN
                group_carrier(unit_group(integer_mod_ring (L1 * v))) /\
                ring_mul (integer_mod_ring (L1 * v))
                  (ring_mul (integer_mod_ring (L1 * v)) d d)
                  (&l rem &(L1 * v)) IN H`
  (X_CHOOSE_THEN `ds:num->int` (LABEL_TAC "ds") o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&l rem &(L1 * v) IN
      group_carrier(unit_group(integer_mod_ring (L1 * v)))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `coprime(&l:int,&(L1 * v))` MP_TAC THENL
       [REWRITE_TAC[GSYM num_coprime] THEN
        ASM_SMT_TAC[PRIME_COPRIME_EQ];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MLCHI_IN_UNITS; INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ;
                   INT_OF_NUM_LT; LE_1; INT_COPRIME_LREM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLRPB_SQRT_CLASS THEN EXISTS_TAC `nn:num` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "hp" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; I_THM] (ISPECL
   [`n0:num`; `group_carrier(unit_group(integer_mod_ring n0))`;
    `k0:W ring`; `kx:W ring`; `complex_ring`; `I:W->W`; `j':W->complex`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides L1 * v)}`;
    `\l. ring_mul kx ((cd:int->W)(ds l)) ((ct:num->W) l)`;
    `\d:int. ring_1 (kx:W ring)`; `y:int^2^2->W`] MLNW_CLASS_TRANSFER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; CARRIER_SUBGROUP_OF] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
      USE_THEN "k0m" (MP_TAC o SPECL
       [`(cd:int->W)(ds(l:num))`; `(ct:num->W) l`]) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
       [USE_THEN "cdk" MATCH_MP_TAC THEN
        USE_THEN "ds" (MP_TAC o SPEC `l:num`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        USE_THEN "ctk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      USE_THEN "yt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ds" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `d:int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`kx:W ring`; `n0:num`; `FST(ring_module (kx:W ring))`;
        `SND(ring_module (kx:W ring))`; `d:int`; `y:int^2^2->W`]
       COHCARRIER_DIAMOND_TOP) THEN
      ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`kx:W ring`;
        `cohcarrier_h1 n0 (group_carrier(unit_group(integer_mod_ring n0)))
           (ring_module (kx:W ring))`] MODULE_1_SMUL_GEN) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC MODULE_COHCARRIER_H1 THEN
        REWRITE_TAC[CARRIER_SUBGROUP_OF; MODULE_RING_MODULE];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `yc:int^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "yct") (K ALL_TAC))))) THEN
  MP_TAC(ISPECL
   [`L1:num`; `v:num`; `H:int->bool`; `H1:int->bool`; `chi:num->complex`;
    `chi1:num->complex`; `nn:num`; `sp:num->bool`; `n0:num`;
    `\l. (j':W->complex)((ct:num->W) l)`;
    `\l. (j':W->complex)(ring_mul kx ((cd:int->W)(ds l)) ((ct:num->W) l))`;
    `zc:int^2^2->complex`; `yc:int^2^2->complex`] MLNW_COMPLEX_CORE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `e:int` THEN DISCH_TAC THEN
      USE_THEN "zcd" (MP_TAC o SPEC `e:int`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "chd" (fun th -> REWRITE_TAC[GSYM th]) THEN AP_TERM_TAC THEN
      MP_TAC(SPECL [`L1 * v:num`; `e:int`] MLCHI_IN_UNITS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "ed" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "ds" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `coprime(l,L1 * v)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(chi1:num->complex) l = j'((cd:int->W)(&l rem &(L1 * v)))`
    SUBST1_TAC THENL
     [USE_THEN "chc" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "chv" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(cd:int->W)(ds(l:num)) IN ring_carrier k0 /\
      cd(&l rem &(L1 * v)) IN ring_carrier k0 /\
      (ct:num->W) l IN ring_carrier k0`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "cdk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "cdk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "ctk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kx:W ring`; `L1 * v:num`; `H:int->bool`; `cd:int->W`; `nn:num`;
      `(ds:num->int) l`; `&l rem &(L1 * v):int`] MLNW_TWIST_IDENTITY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `a = (cd:int->W)(ds(l:num))` THEN
    ABBREV_TAC `b = (cd:int->W)(&l rem &(L1 * v))` THEN
    ABBREV_TAC `t = (ct:num->W) l` THEN DISCH_TAC THEN
    USE_THEN "jpow" (MP_TAC o SPECL [`b:W`; `(nn + 1) DIV 2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "k0m" (MP_TAC o SPECL
     [`a:W`; `ring_pow kx (b:W) ((nn + 1) DIV 2)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "k0m" (MP_TAC o SPECL [`a:W`; `t:W`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(j':W->complex) b pow ((nn + 1) DIV 2)`,`pw:complex`) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1c:int^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "z1d") (LABEL_TAC "z1t"))))) THEN
  MP_TAC(REWRITE_RULE[IN_ELIM_THM; I_THM] (ISPECL
   [`L1:num`; `H1:int->bool`; `k0:W ring`; `complex_ring`; `kx:W ring`;
    `j':W->complex`; `I:W->W`;
    `{l | prime l /\ (~(l IN sp) /\ ~(l divides L1 * v) \/ l divides L1)}`;
    `ct:num->W`;
    `\d1:int. (cd:int->W)(&((dl:num->num)(num_of_int d1)) rem &(L1 * v))`;
    `z1c:int^2^2->complex`] MLNW_CLASS_TRANSFER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_0];
        USE_THEN "ctk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `d1:int` THEN DISCH_TAC THEN
      USE_THEN "cdk" MATCH_MP_TAC THEN
      USE_THEN "u1" (MP_TAC o SPEC `d1:int`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      USE_THEN "c1v" (MP_TAC o SPEC `num_of_int d1`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `d1:int` THEN DISCH_TAC THEN
      USE_THEN "u1" (MP_TAC o SPEC `d1:int`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "z1d" (MP_TAC o SPEC `num_of_int d1`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "c1v" (MP_TAC o SPEC `num_of_int d1`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      SUBGOAL_THEN `&(num_of_int d1) rem &L1 = d1` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[INT_REM_EQ_SELF; INT_ABS_NUM] THEN DISJ2_TAC THEN
        MP_TAC(SPECL [`L1:num`; `d1:int`] MLCHI_IN_UNITS) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:int^2^2->W`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "zt1") (LABEL_TAC "zd1"))))) THEN
  EXISTS_TAC `z1:int^2^2->W` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`kx:W ring`; `L1:num`; `H1:int->bool`; `ring_module (kx:W ring)`;
    `z1:int^2^2->W`] MLCHI_PARABOLIC_HOMS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* THE TAYLOR-WILES LEVEL: NOTATION. The statements are long: they are built *)
(* from pieces of text and parsed by mlnw_parse under the numeral priority   *)
(* of the natural numbers (the letters of FLT/ml_aut_repchi_ring.ml and      *)
(* ml_aut_repchi_form.ml). L = cohcarrier_tw_level N Q is the level, H the   *)
(* group cohcarrier_tw_units p L (Tp UNION Q), th the system ia_tw_theta;    *)
(* L1, H1 are the level and the group of the data (N DIV v, Tp DELETE v).    *)
(* X is the type of the elements of the module of the level, X -> X that of  *)
(* the elements of its Hecke ring. A NOTATION is (tt, hop, hco, hopf, hcof,  *)
(* ty): the texts of the Hecke ring, of the operator of a generator t and of *)
(* a scalar c, of these two as functions, and of the type of the operators.  *)
(* mlnw_conc is the concrete notation; in mlnw_abs they are variables tt,    *)
(* hop, hco of a type E.                                                     *)
(* ========================================================================= *)

let mlnw_parse s =
  let itf = !the_interface and tie = !type_invention_error in
  (prioritize_num(); type_invention_error := true;
   let tm = try parse_term s
            with e -> (the_interface := itf; type_invention_error := tie;
                       raise e) in
   the_interface := itf; type_invention_error := tie; tm);;

let mlnw_x = "((int^2^2->R)#((num+int->num)->R)->bool)";;
let mlnw_e = "(" ^ mlnw_x ^ "->" ^ mlnw_x ^ ")";;
let mlnw_lv = "(cohcarrier_tw_level N Q)";;
let mlnw_un =
  "(group_carrier(unit_group(integer_mod_ring " ^ mlnw_lv ^ ")))";;
let mlnw_hq = "(cohcarrier_tw_units p " ^ mlnw_lv ^ " (Tp UNION Q))";;
let mlnw_th = "(ia_tw_theta (thetabar:num+int->K) Q (al:num->K))";;
let mlnw_ml =
  "(cohcarrier_tw_ml (r:R ring) p N (Tp:num->bool) Q sp (k:K ring) " ^
  "(alg:R->K) " ^ mlnw_th ^ ")";;
let mlnw_fr =
  "(cohcarrier_ml_at_frac (r:R ring) " ^ mlnw_lv ^
  " sp (k:K ring) (alg:R->K) " ^ mlnw_th ^ ")";;
let mlnw_gens = "(cohcarrier_gens " ^ mlnw_lv ^ " sp)";;
let mlnw_gs =
  "({(INL lg:num+int) | lg | prime lg /\\ ~(lg IN sp) /\\ ~(lg divides " ^
  mlnw_lv ^ ")} UNION {(INR dg:num+int) | dg | dg IN " ^ mlnw_un ^
  "} UNION {(INL qg:num+int) | qg | qg IN Q})";;
let mlnw_m3 x y z =
  "(ring_mul (integer_mod_ring " ^ mlnw_lv ^ ") (ring_mul (integer_mod_ring "
  ^ mlnw_lv ^ ") (" ^ x ^ ") (" ^ y ^ ")) (" ^ z ^ "))";;
let mlnw_m2 x y =
  "(ring_mul (integer_mod_ring " ^ mlnw_lv ^ ") (" ^ x ^ ") (" ^ y ^ "))";;
let mlnw_cl u = "(&" ^ u ^ " rem &" ^ mlnw_lv ^ ")";;
(* the level, its units and the group of the data (N DIV v, Tp DELETE v) *)
let mlnw_lv1 = "(cohcarrier_tw_level (N DIV v) Q)";;
let mlnw_hq1 =
  "(cohcarrier_tw_units p " ^ mlnw_lv1 ^ " ((Tp DELETE v) UNION Q))";;
let mlnw_mlow =
  "(cohcarrier_tw_ml (r:R ring) p (N DIV v) (Tp DELETE v) Q sp " ^
  "(k:K ring) (alg:R->K) " ^ mlnw_th ^ ")";;

let mlnw_conc =
  let hop t =
    "(RESTRICTION (group_carrier(FST " ^ mlnw_ml ^ ")) (SND " ^ mlnw_ml ^
    " (" ^ mlnw_fr ^ " (poly_var r (" ^ t ^ ")))))"
  and hco c =
    "(RESTRICTION (group_carrier(FST " ^ mlnw_ml ^ ")) (SND " ^ mlnw_ml ^
    " (" ^ mlnw_fr ^ " (poly_const r (" ^ c ^ ")))))" in
  "(cohcarrier_tw_hecke_ring (r:R ring) p N (Tp:num->bool) Q sp " ^
  "(k:K ring) (alg:R->K) " ^ mlnw_th ^ ")",
  hop,hco,"(\\t. " ^ hop "t" ^ ")","(\\c. " ^ hco "c" ^ ")",mlnw_e;;

let mlnw_abs =
  "(tt:E ring)",
  (fun t -> "((hop:num+int->E) (" ^ t ^ "))"),
  (fun c -> "((hco:R->E) (" ^ c ^ "))"),
  "(hop:num+int->E)","(hco:R->E)","E";;

(* ------------------------------------------------------------------------- *)
(* The setting: the first 30 conjuncts of the setting of the files           *)
(* FLT/ml_aut_repchi_ring.ml and ml_aut_repchi_form.ml (NOT here: p IN       *)
(* sp, the primes of N in sp, p not in Tp), and its binders.                 *)
(* ------------------------------------------------------------------------- *)

let mlnw_q0 = "(subfield_generated (qb:A ring) {},qb)";;
let mlnw_gq = "(galois_group (subfield_generated (qb:A ring) {},qb) I)";;

let mlnw_setting =
  "prime p /\\ ~(p = 2) /\\ field (k:K ring) /\\ FINITE(ring_carrier k) /\\ " ^
  "ring_char k = p /\\ ring_homomorphism ((r:R ring),k) (alg:R->K) /\\ " ^
  "IMAGE alg (ring_carrier r) = ring_carrier k /\\ " ^
  "ia2_ca_hyp r /\\ DVR r /\\ ring_char r = 0 /\\ " ^
  "~ring_unit r (ring_of_num r p) /\\ " ^
  "(!t. (thetabar:num+int->K) t IN ring_carrier k) /\\ " ^
  "(!d. thetabar (INR d) = ring_1 k) /\\ " ^
  "qbar_setting (qb:A ring) /\\ FINITE (Sg:(A->bool)->bool) /\\ " ^
  "FINITE (sp:num->bool) /\\ " ^
  "residual_galois_rep " ^ mlnw_q0 ^ " I k (rb:(A->A)->K^2^2) /\\ " ^
  "galois_rep_absolutely_irreducible " ^ mlnw_q0 ^ " I k rb /\\ " ^
  "(!s. s IN group_carrier " ^ mlnw_gq ^ " " ^
  "==> ?x y. x IN ring_carrier k /\\ y IN ring_carrier k /\\ " ^
  "ring_matrix_trace k (rb s) = ring_add k x y /\\ " ^
  "ring_matrix_det k (rb s) = ring_mul k x y) /\\ " ^
  "(!u. u subgroup_of " ^ mlnw_gq ^ " /\\ " ^
  "{left_coset " ^ mlnw_gq ^ " s u | s | s IN group_carrier " ^ mlnw_gq ^
  "} HAS_SIZE 2 " ^
  "==> absolutely_irreducible_group_module k (subgroup_generated " ^
  mlnw_gq ^ " u) (free_module k {i | i < dimindex(:2)}) " ^
  "(matrix_action k rb)) /\\ " ^
  "~(N = 0) /\\ " ^
  "(!v. v IN (Tp:num->bool) ==> prime v /\\ v divides N /\\ " ^
  "~((v * v) divides N)) /\\ " ^
  "(!l. prime l /\\ l divides N * p " ^
  "==> ideal_generated (ring_of_integers (subfield_generated qb {})) " ^
  "{ring_of_num qb l} IN Sg) /\\ " ^
  "ia_theta_frob qb rb k sp thetabar /\\ " ^
  "(!l. prime l /\\ l IN sp " ^
  "==> ideal_generated (ring_of_integers (subfield_generated qb {})) " ^
  "{ring_of_num qb l} IN Sg) /\\ " ^
  "1 <= n /\\ tw_set qb k rb Sg p n Q /\\ " ^
  "ia_tw_alpha k thetabar Q (al:num->K) /\\ " ^
  "ia_modular_level r N sp k alg thetabar /\\ " ^
  "ml_non_eisenstein k sp thetabar";;

let mlnw_binders =
  "(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N " ^
  "(Tp:num->bool) (Q:num->bool) (sp:num->bool) (k:K ring) (alg:R->K) " ^
  "(thetabar:num+int->K) n (al:num->K)";;

(* The facts of the setting that the proofs use (the conclusions of          *)
(* MLREP_SETTING_BASIC and MLRPB_SETTING_FACTS of the two files, which do    *)
(* not depend on the last three conjuncts of their setting).                 *)

let mlnw_setting_facts =
  "DVR r /\\ field k /\\ ring_homomorphism (r,k) alg /\\ ~(p = 0) /\\ " ^
  "~ring_unit r (ring_of_num r p) /\\ noetherian_ring r /\\ FINITE sp /\\ " ^
  "~(" ^ mlnw_lv ^ " = 0) /\\ " ^
  mlnw_hq ^ " subgroup_of unit_group(integer_mod_ring " ^ mlnw_lv ^
  ") /\\ ODD(p EXP " ^ mlnw_lv ^ ") /\\ " ^
  "(!u. u IN " ^ mlnw_un ^ " ==> (u pow (p EXP " ^ mlnw_lv ^
  ")) rem &" ^ mlnw_lv ^ " IN " ^ mlnw_hq ^ ") /\\ " ^
  "FINITE(Tp UNION Q) /\\ " ^
  "(!w. w IN Tp UNION Q ==> prime w /\\ w divides " ^ mlnw_lv ^
  " /\\ ~(w EXP 2 divides " ^ mlnw_lv ^ ")) /\\ " ^
  "(!u. u IN " ^ mlnw_un ^
  " /\\ (!w. w IN Tp UNION Q ==> (u == &1) (mod &w)) ==> u IN " ^
  mlnw_hq ^ ") /\\ " ^
  "(!w. w IN Tp UNION Q ==> w divides " ^ mlnw_lv ^ ") /\\ " ^
  "(!t. " ^ mlnw_th ^ " t IN ring_carrier k) /\\ " ^
  "(!d. " ^ mlnw_th ^ " (INR d) = ring_1 k) /\\ " ^
  "residue_map (r,k) alg /\\ " ^
  "adically_complete r (ring_kernel (r,k) alg) /\\ " ^
  "~trivial_group(FST " ^ mlnw_ml ^ ") /\\ " ^
  "(!m0. ~(m0 = 0) ==> ?l. prime l /\\ ~(l IN sp) /\\ ~(l IN Q) /\\ " ^
  "~(l divides " ^ mlnw_lv ^ ") /\\ (l == 1) (mod m0) /\\ " ^
  "(l == 1) (mod " ^ mlnw_lv ^ ") /\\ ~(" ^ mlnw_th ^
  " (INL l) = ring_of_num k (l + 1)))";;

let MLNW_SETTING_FACTS = prove
 (mlnw_parse
   ("!" ^ mlnw_binders ^ ". " ^ mlnw_setting ^ " ==> " ^ mlnw_setting_facts),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`; `N:num`; `Tp:num->bool`]
   ML_IAC_RA82_TW_SIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_REFL] THEN ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `thetabar:num+int->K`; `Q:num->bool`;
                 `al:num->K`] ML_IAC_RA82_THETA_CARRIER) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ia2_ca_hyp]) THEN
  SUBGOAL_THEN `residue_map (r:R ring,k:K ring) alg` ASSUME_TAC THENL
   [MATCH_MP_TAC MLREP_RESIDUE_MAP_LOCAL THEN
    ASM_REWRITE_TAC[ring_epimorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel (r:R ring,k:K ring) alg =
    {a | a | a IN ring_carrier r /\ ~ring_unit r a}`
  (LABEL_TAC "ker") THENL
   [UNDISCH_TAC `residue_map (r:R ring,k:K ring) alg` THEN
    SIMP_TAC[residue_map];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adically_complete (r:R ring) (ring_kernel (r,k:K ring) alg)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ker" (K ALL_TAC) THEN
  SUBGOAL_THEN (mlnw_parse ("~trivial_group(FST " ^ mlnw_ml ^ ")"))
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
      `p:num`; `N:num`; `Tp:num->bool`; `sp:num->bool`; `k:K ring`;
      `alg:R->K`; `thetabar:num+int->K`; `n:num`; `Q:num->bool`; `al:num->K`]
     MLREP_TW_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IA_TW_COINV_HYP_DISCHARGE;
      CONJ_TAC THENL [MATCH_MP_TAC IA_TW_QOLD_HYP_DISCHARGE; ALL_TAC]] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`] MLRPB_TW_SET_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `Tp:num->bool`; `Q:num->bool`; `(:num)`]
    MLRPB_TW_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNIV]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "vq") (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`p:num`; `cohcarrier_tw_level N Q`; `(Tp:num->bool) UNION Q`]
   MLRPB_TW_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "vq" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hp") (LABEL_TAC "h1")))) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `sp:num->bool`; `thetabar:num+int->K`; `Q:num->bool`;
    `al:num->K`; `cohcarrier_tw_level N Q`] MLRPB_NON_EISENSTEIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    USE_THEN "vq" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "ne")] THEN
  SUBGOAL_THEN (mlnw_parse ("!d. " ^ mlnw_th ^ " (INR d) = ring_1 k"))
  ASSUME_TAC THENL [ASM_REWRITE_TAC[MLREP_TW_THETA]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The lift of the residues: for a prime v not dividing L1 there is a map dl *)
(* of the residues prime to L1 to residues prime to L1 v (dl d = d modulo    *)
(* L1, dl d = 1 modulo v) that carries the group of the units of a set V1 of *)
(* primes modulo L1 into the group of a set V modulo L1 v, when the primes   *)
(* of V other than v lie in V1 and divide L1.                                *)
(* ------------------------------------------------------------------------- *)

let MLNW_UNITS_LIFT = prove
 (`!p L1 v (V:num->bool) (V1:num->bool).
        ~(L1 = 0) /\ prime v /\ ~(v divides L1) /\
        (!w. w IN V /\ ~(w = v) ==> w IN V1 /\ w divides L1)
        ==> ?dl. (!d. coprime(d,L1)
                      ==> (dl d == d) (mod L1) /\ coprime(dl d,L1 * v)) /\
                 (!d1. d1 IN cohcarrier_tw_units p L1 V1
                       ==> &(dl(num_of_int d1)) rem &(L1 * v) IN
                           cohcarrier_tw_units p (L1 * v) V)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vv")))) THEN
  SUBGOAL_THEN `~(v = 0) /\ ~(L1 * v = 0) /\ coprime(L1,v)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN
    ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ; COPRIME_SYM];
    ALL_TAC] THEN
  MP_TAC(GEN `d:num`
   (SPECL [`L1:num`; `v:num`; `d:num`; `1`] CHINESE_REMAINDER_USUAL)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `dl:num->num` THEN
  DISCH_THEN(LABEL_TAC "dl") THEN
  SUBGOAL_THEN
   `!d. coprime(d,L1)
        ==> ((dl:num->num) d == d) (mod L1) /\ coprime(dl d,L1 * v)`
  (LABEL_TAC "dlp") THENL
   [X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    USE_THEN "dl" (MP_TAC o SPEC `d:num`) THEN
    UNDISCH_TAC `coprime(d:num,L1)` THEN
    SPEC_TAC(`(dl:num->num) d`,`x:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "dlp" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `d1:int` THEN
  REWRITE_TAC[cohcarrier_tw_units; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h1c")) THEN
  MP_TAC(SPECL [`L1:num`; `d1:int`] MLCHI_IN_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `m = num_of_int d1` THEN
  SUBGOAL_THEN `&m:int = d1` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(m:num,L1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[num_coprime]; ALL_TAC] THEN
  ABBREV_TAC `x = (dl:num->num) m` THEN
  SUBGOAL_THEN
   `(&x:int == d1) (mod &L1) /\ (&x:int == &1) (mod &v) /\
    coprime(&x:int,&(L1 * v))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dlp" (MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "dl" (MP_TAC o SPEC `m:num`) THEN
    ASM_REWRITE_TAC[num_congruent; num_coprime] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e = &x rem &(L1 * v)` THEN
  SUBGOAL_THEN `(e:int == &x) (mod (&L1 * &v))` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[INT_OF_NUM_MUL; INT_REM_MOD_SELF];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "e" THEN
    ASM_SIMP_TAC[MLCHI_IN_UNITS; INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ;
                 INT_OF_NUM_LT; LE_1; INT_COPRIME_LREM];
    ALL_TAC] THEN
  X_GEN_TAC `w:num` THEN DISCH_TAC THEN ASM_CASES_TAC `w:num = v` THENL
   [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[COPRIME_1; INT_POW_1] THEN
    MAP_EVERY UNDISCH_TAC
     [`(e:int == &x) (mod (&L1 * &v))`; `(&x:int == &1) (mod &v)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  USE_THEN "vv" (MP_TAC o SPEC `w:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "h1c" (MP_TAC o SPEC `w:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_CONG_TRANS THEN
  EXISTS_TAC `(d1:int) pow c` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_CONG_POW THEN
  MAP_EVERY UNDISCH_TAC
   [`(e:int == &x) (mod (&L1 * &v))`; `(&x:int == d1) (mod &L1)`;
    `(w:num) divides L1`] THEN
  REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The level L1 of the data (N DIV v, Tp DELETE v) for a prime v that        *)
(* divides N exactly once: L = L1 v, v does not divide L1, the group H1, the *)
(* diamonds at v, and the lift of the residues with H1 -> H.                 *)
(* ------------------------------------------------------------------------- *)

let MLNW_LABELS_TAC labs th =
  MAP_EVERY (fun (s,t) ->
    if s = "" then ASSUME_TAC t else if s = "-" then ALL_TAC
    else LABEL_TAC s t) (zip labs (CONJUNCTS th));;

let mlnw_fact_labels =
  ["";"";"";"";"";"";"";"";"";"";"hp";"";"vq";"h1";"vl";"thk";"thd";"";"";
   "";"ne"];;

let mlnw_level_facts =
  mlnw_lv ^ " = " ^ mlnw_lv1 ^ " * v /\\ " ^
  "~(" ^ mlnw_lv1 ^ " = 0) /\\ ~(v divides " ^ mlnw_lv1 ^ ") /\\ " ^
  mlnw_hq1 ^ " subgroup_of unit_group(integer_mod_ring " ^ mlnw_lv1 ^
  ") /\\ " ^
  "(!e. e IN cohcarrier_tw_diamonds_at " ^ mlnw_lv ^ " {v} <=> " ^
  "e IN " ^ mlnw_un ^ " /\\ (e == &1) (mod &" ^ mlnw_lv1 ^ ")) /\\ " ^
  "(?dl. (!d. coprime(d," ^ mlnw_lv1 ^ ") ==> (dl d == d) (mod " ^
  mlnw_lv1 ^ ") /\\ coprime(dl d," ^ mlnw_lv ^ ")) /\\ " ^
  "(!d1. d1 IN " ^ mlnw_hq1 ^ " ==> &(dl(num_of_int d1)) rem &" ^
  mlnw_lv ^ " IN " ^ mlnw_hq ^ "))";;

let MLNW_LEVEL_FACTS = prove
 (mlnw_parse
   ("!" ^ mlnw_binders ^ " v. " ^ mlnw_setting ^
    " /\\ prime v /\\ v divides N /\\ ~(v EXP 2 divides N) ==> " ^
    mlnw_level_facts),
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ss,vs = chop_list 30 (CONJUNCTS th) in
    LABEL_TAC "tpc" (el 21 ss) THEN
    MAP_EVERY ASSUME_TAC
     [el 0 ss; el 1 ss; el 20 ss; el 22 ss; el 26 ss] THEN
    MAP_EVERY ASSUME_TAC vs THEN
    MLNW_LABELS_TAC mlnw_fact_labels
     (MATCH_MP MLNW_SETTING_FACTS (end_itlist CONJ ss))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`] MLRPB_TW_SET_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `N DIV v * v = N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N DIV v = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `N DIV v * v = N` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N DIV v) divides N` ASSUME_TAC THENL
   [UNDISCH_TAC `N DIV v * v = N` THEN SPEC_TAC(`N DIV v`,`a:num`) THEN
    GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`; `N DIV v`;
    `(Tp:num->bool) DELETE v`] ML_IAC_RA82_TW_SIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_DELETE] THEN X_GEN_TAC `w:num` THEN STRIP_TAC THEN
    USE_THEN "tpc" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`w:num`; `N DIV v`; `v:num`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_PRIME_PRIME];
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "v1l")))] THEN
  SUBGOAL_THEN
   `cohcarrier_tw_level (N DIV v) Q * v = cohcarrier_tw_level N Q`
  (LABEL_TAC "leq") THENL
   [REWRITE_TAC[cohcarrier_tw_level] THEN
    UNDISCH_TAC `N DIV v * v = N` THEN SPEC_TAC(`N DIV v`,`a:num`) THEN
    GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((v:num) IN Q)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(v divides cohcarrier_tw_level (N DIV v) Q)`
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_level] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`v:num`; `N DIV v`; `nproduct Q I`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(v EXP 2 divides N)` THEN
      REWRITE_TAC[EXP_2] THEN UNDISCH_TAC `N DIV v * v = N` THEN
      UNDISCH_TAC `v divides N DIV v` THEN
      SPEC_TAC(`N DIV v`,`a:num`) THEN GEN_TAC THEN DISCH_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN POP_ASSUM MP_TAC THEN
      CONV_TAC NUMBER_RULE;
      DISCH_TAC THEN
      MP_TAC(SPEC `Q:num->bool` MLRPB_PRIME_DIVIDES_NPRODUCT) THEN
      REWRITE_TAC[GSYM I_DEF; NOT_IMP; NOT_FORALL_THM] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `w:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_tw_units p (cohcarrier_tw_level (N DIV v) Q)
      ((Tp DELETE v) UNION Q) subgroup_of
    unit_group(integer_mod_ring (cohcarrier_tw_level (N DIV v) Q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
    USE_THEN "v1l" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_tw_level N Q DIV v = cohcarrier_tw_level (N DIV v) Q`
  ASSUME_TAC THENL
   [USE_THEN "leq" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[ADD_CLAUSES; LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) {v} <=>
        e IN group_carrier
              (unit_group(integer_mod_ring (cohcarrier_tw_level N Q))) /\
        (e == &1) (mod &(cohcarrier_tw_level (N DIV v) Q))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM; NPRODUCT_SING;
                    I_THM];
    ALL_TAC] THEN
  USE_THEN "leq" (fun leq -> MP_TAC(REWRITE_RULE[leq] (ISPECL
   [`p:num`; `cohcarrier_tw_level (N DIV v) Q`; `v:num`;
    `(Tp:num->bool) UNION Q`; `((Tp:num->bool) DELETE v) UNION Q`]
   MLNW_UNITS_LIFT))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION; IN_DELETE] THEN X_GEN_TAC `w:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "v1l" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION; IN_DELETE];
    DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "leq" (ACCEPT_TAC o SYM);
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE HECKE RING OF THE LEVEL ON THE 30 CONJUNCTS. The facts on the Hecke   *)
(* ring TT that the proofs use, in a notation: its generators lie in it, the *)
(* scalars form a finite algebra, the residue map with the values alg and    *)
(* th, the diamonds multiply and those of H are 1 (MLREP_RING_AT and         *)
(* MLREP_DIAMONDS_AT of FLT/ml_aut_repchi_ring.ml at the level L and         *)
(* the group H); and the instance of MLREP_POINT_EIGENCLASS                  *)
(* (FLT/ml_aut_repchi_class.ml) at ALL the generators.                       *)
(* ========================================================================= *)

let mlnw_ring_concl (tt,hop,hco,hopf,hcof,ty) =
  "(!t. t IN " ^ mlnw_gens ^ " ==> " ^ hop "t" ^ " IN ring_carrier " ^
  tt ^ ") /\\ " ^
  "ring_homomorphism (r," ^ tt ^ ") " ^ hcof ^ " /\\ " ^
  "finite_algebra (r," ^ tt ^ ") " ^ hcof ^ " /\\ " ^
  "(?pF. residue_map (" ^ tt ^ ",k) (pF:" ^ ty ^ "->K) /\\ " ^
  "(!c. c IN ring_carrier r ==> pF " ^ hco "c" ^ " = alg c) /\\ " ^
  "(!t. t IN " ^ mlnw_gens ^ " ==> pF " ^ hop "t" ^ " = " ^ mlnw_th ^
  " t)) /\\ " ^
  "(!d d'. d IN " ^ mlnw_un ^ " /\\ d' IN " ^ mlnw_un ^ " ==> " ^
  hop ("INR " ^ mlnw_m2 "d" "d'") ^ " = ring_mul " ^ tt ^ " " ^
  hop "INR d" ^ " " ^ hop "INR d'" ^ ") /\\ " ^
  "(!d. d IN " ^ mlnw_hq ^ " ==> " ^ hop "INR d" ^ " = ring_1 " ^ tt ^ ")";;

let mlnw_h_eigen (tt,hop,hco,hopf,hcof,ty) =
  let h1 = "(cohcarrier_h1 " ^ mlnw_lv ^ " " ^ mlnw_hq ^
           " (ring_module (kx:W ring)))" in
  "(!(kx:W ring) (x':" ^ ty ^ "->W). " ^
  "DVR r /\\ field k /\\ ring_homomorphism (r,k) alg /\\ " ^
  "~(" ^ mlnw_lv ^ " = 0) /\\ " ^
  "(!v. v IN Tp UNION Q ==> v divides " ^ mlnw_lv ^ ") /\\ " ^
  "(!t. t IN cohcarrier_gens " ^ mlnw_lv ^ " sp ==> " ^ mlnw_th ^
  " t IN ring_carrier k) /\\ " ^
  mlnw_gens ^ " SUBSET cohcarrier_gens " ^ mlnw_lv ^ " sp /\\ field kx /\\ " ^
  "ring_homomorphism (subring_generated " ^ tt ^ " (IMAGE " ^ hopf ^ " " ^
  mlnw_gens ^ " UNION IMAGE " ^ hcof ^ " (ring_carrier r)),kx) x' /\\ " ^
  "(!c. c IN ring_carrier r /\\ x' " ^ hco "c" ^ " = ring_0 kx " ^
  "==> c = ring_0 r) " ^
  "==> ?z. z IN group_carrier(FST " ^ h1 ^ ") /\\ " ^
  "~(z = group_id(FST " ^ h1 ^ ")) /\\ " ^
  "(!t. t IN " ^ mlnw_gens ^ " ==> cohcarrier_op_family " ^ mlnw_lv ^
  " " ^ mlnw_hq ^ " (ring_module kx) t z = SND " ^ h1 ^ " (x' " ^
  hop "t" ^ ") z))";;

(* An abstract theorem made concrete: the Hecke ring and operators for      *)
(* tt, hop, hco.                                                            *)
let mlnw_concrete th =
  let (tt,_,_,hopf,hcof,ty) = mlnw_conc in
  let ety = parse_type ty in
  let ith = INST_TYPE [ety,`:E`] (SPEC_ALL th) in
  CONV_RULE(DEPTH_CONV BETA_CONV)
   (INST [mlnw_parse tt,mk_var("tt",mk_type("ring",[ety]));
          mlnw_parse hopf,mk_var("hop",mk_fun_ty `:num+int` ety);
          mlnw_parse hcof,mk_var("hco",mk_fun_ty `:R` ety)] ith);;

let mlnw_lv_tm = mlnw_parse mlnw_lv
and mlnw_hq_tm = mlnw_parse mlnw_hq
and mlnw_th_tm = mlnw_parse mlnw_th
and mlnw_gens_tm = mlnw_parse mlnw_gens;;

let mlnw_eigenclass_inst =
  ISPECL
   [`r:R ring`; `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`;
    `sp:num->bool`; `k:K ring`; `alg:R->K`; mlnw_th_tm; mlnw_gens_tm]
   MLREP_POINT_EIGENCLASS;;

let MLNW_RING_TT = prove
 (mlnw_parse
   ("!" ^ mlnw_binders ^ ". " ^ mlnw_setting ^ " ==> " ^
    mlnw_ring_concl mlnw_conc),
  let args = [`r:R ring`; mlnw_lv_tm; mlnw_hq_tm; `sp:num->bool`;
              `k:K ring`; `alg:R->K`; mlnw_th_tm] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLNW_LABELS_TAC mlnw_fact_labels o
             MATCH_MP MLNW_SETTING_FACTS) THEN
  RULE_ASSUM_TAC(PURE_REWRITE_RULE[cohcarrier_tw_ml]) THEN
  PURE_REWRITE_TAC[cohcarrier_tw_ml; cohcarrier_tw_hecke_ring] THEN
  MP_TAC(ISPECL args MLREP_RING_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1") (CONJUNCTS_THEN2
   (LABEL_TAC "g2") (CONJUNCTS_THEN2 (LABEL_TAC "self") (LABEL_TAC "gen"))))
  THEN
  MP_TAC(ISPECL args MLREP_DIAMONDS_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "g1" (fun g1 ->
    USE_THEN "gen" (MP_TAC o SPEC
      (rand(snd(dest_imp(snd(dest_forall(concl g1)))))))) THEN
  USE_THEN "self" (fun th -> PURE_REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_REFL] THEN USE_THEN "g2" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MAP_EVERY ASSUME_TAC o CONJUNCTS)
   (CONJUNCTS_THEN2 (LABEL_TAC "ptr") (LABEL_TAC "stt"))) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
    USE_THEN "stt" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    USE_THEN "g1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "ptr" (fun pth (asl,w) ->
      let pv = fst(dest_exists w) in
      X_CHOOSE_THEN pv (fun th ->
        EXISTS_TAC pv THEN
        ACCEPT_TAC(end_itlist CONJ (butlast(CONJUNCTS th)))) pth (asl,w));
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The common start of the two abstract theorems. In a goal with the facts   *)
(* of the setting, a field kx of characteristic 0, a homomorphism xi of the  *)
(* ring tt into kx and the facts on tt under the labels gtt, sc, res, dm,    *)
(* dh, eig: xi is injective on the scalars (label sci), its eigenclass z of  *)
(* all the generators (label zop), the residue map pF (labels pfc, pv), and  *)
(* the system of the point (MLRPB_POINT_SYSTEM: labels xc, xm, xh1, xne).    *)
(* ------------------------------------------------------------------------- *)

let MLNW_POINT_START_TAC =
  SUBGOAL_THEN `~(ring_1 (kx:W ring) = ring_0 kx)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_NONTRIVIAL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (r:R ring,kx:W ring) ((xi:E->W) o (hco:R->E))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `tt:E ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier (r:R ring) /\
        (xi:E->W) ((hco:R->E) c) = ring_0 kx
        ==> c = ring_0 r`
  (LABEL_TAC "sci") THENL
   [MP_TAC(ISPECL
     [`r:R ring`; `kx:W ring`; `(xi:E->W) o (hco:R->E)`; `p:num`]
     MLRPB_DVR_HOMOMORPHISM_INJECTIVE) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "eig" (MP_TAC o SPECL [`kx:W ring`; `xi:E->W`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:int^2^2->W`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "zop")))) THEN
  USE_THEN "res" (X_CHOOSE_THEN `pF:E->K` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pfc") (LABEL_TAC "pv")))) THEN
  MP_TAC(ISPECL
   [`tt:E ring`; `ring_carrier (tt:E ring)`; `k:K ring`; `kx:W ring`;
    `pF:E->K`; `xi:E->W`; `hop:num+int->E`; mlnw_th_tm; mlnw_lv_tm;
    mlnw_hq_tm; mlnw_gens_tm] MLRPB_POINT_SYSTEM) THEN
  REWRITE_TAC[SUBRING_GENERATED_RING_CARRIER] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MLREP_IN_GENS]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (CONJUNCTS_THEN2
   (LABEL_TAC "xm") (CONJUNCTS_THEN2 (LABEL_TAC "xh1") (LABEL_TAC "xne"))));;

(* ========================================================================= *)
(* THE OLD CASE, abstract form (tt, hop, hco variables; the facts of         *)
(* MLNW_RING_TT and the instance of MLREP_POINT_EIGENCLASS as antecedents):  *)
(* a homomorphism xi of tt into a field kx of characteristic 0 that is 1 on  *)
(* the diamonds at v, together with a nonzero parabolic class y1 of          *)
(* Gamma_0(n0), v not dividing n0, with the twisted eigenvalues of xi,       *)
(* forces the module of the data (N DIV v, Tp DELETE v) to be nonzero:       *)
(* MLNW_FIELD_CLASS gives an eigenclass of the lower level, and the residue  *)
(* map of tt shows that its system is the localized one (MLNW_POINT_EVAL,    *)
(* MLNW_LOCALIZED_NONZERO).                                                  *)
(* ========================================================================= *)

let mlnw_un0 = "(group_carrier(unit_group(integer_mod_ring n0)))";;
let mlnw_hq1_tm = mlnw_parse mlnw_hq1;;

let mlnw_old_hyps (tt,hop,hco,hopf,hcof,ty) =
  "prime v /\\ v divides N /\\ ~(v EXP 2 divides N) /\\ v IN sp /\\ " ^
  "field (kx:W ring) /\\ ring_char kx = 0 /\\ " ^
  "ring_homomorphism (" ^ tt ^ ",kx) (xi:" ^ ty ^ "->W) /\\ " ^
  "(!d. d IN cohcarrier_tw_diamonds_at " ^ mlnw_lv ^ " {v} ==> xi " ^
  hop "INR d" ^ " = ring_1 kx) /\\ " ^
  "~(n0 = 0) /\\ ~(v divides n0) /\\ " ^
  "(!q. prime q /\\ q divides n0 ==> q divides " ^ mlnw_lv ^ ") /\\ " ^
  "(y1:int^2^2->W) IN period_parabolic_homs (cohcarrier_gamma_h n0 " ^
  mlnw_un0 ^ ") (ring_module kx) /\\ " ^
  "~(y1 = group_id(FST(cohcarrier_h1 n0 " ^ mlnw_un0 ^
  " (ring_module kx)))) /\\ " ^
  "(!l d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlnw_lv ^ ") /\\ " ^
  "d IN " ^ mlnw_un ^ " /\\ " ^ mlnw_m3 "d" "d" (mlnw_cl "l") ^ " IN " ^
  mlnw_hq ^
  " ==> cohcarrier_hecke_t n0 " ^ mlnw_un0 ^ " l (ring_module kx) y1 = " ^
  "SND(cohcarrier_h1 n0 " ^ mlnw_un0 ^ " (ring_module kx)) " ^
  "(ring_mul kx (xi " ^ hop "INR d" ^ ") (xi " ^ hop "INL l" ^ ")) y1)";;

let mlnw_old_stmt nt =
  let (_,_,_,_,_,ty) = nt in
  "!" ^ mlnw_binders ^ " v (kx:W ring) (xi:" ^ ty ^ "->W) n0 " ^
  "(y1:int^2^2->W) (tt:E ring) (hop:num+int->E) (hco:R->E). " ^
  mlnw_setting ^ " ==> " ^ mlnw_old_hyps nt ^ " /\\ " ^
  mlnw_ring_concl nt ^ " /\\ " ^ mlnw_h_eigen nt ^
  " ==> ~(group_carrier(FST " ^ mlnw_mlow ^ ") = {group_id(FST " ^
  mlnw_mlow ^ ")})";;

(* The antecedents "setting" and "point with the facts": the setting under  *)
(* the label set and its facts, the level facts (labels leq, dia, dlp, hh1) *)
(* with the lift dl, then the setting dropped.                              *)
let MLNW_LEVEL_START_TAC =
  USE_THEN "set" (MLNW_LABELS_TAC mlnw_fact_labels o
                  MATCH_MP MLNW_SETTING_FACTS) THEN
  USE_THEN "set" (fun th ->
    MP_TAC(MATCH_MP MLNW_LEVEL_FACTS (end_itlist CONJ
     (CONJUNCTS th @
      [ASSUME `prime(v:num)`; ASSUME `(v:num) divides N`;
       ASSUME `~((v:num) EXP 2 divides N)`])))) THEN
  REMOVE_THEN "set" (K ALL_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "leq" o SYM)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dia")
       (X_CHOOSE_THEN `dl:num->num`
         (CONJUNCTS_THEN2 (LABEL_TAC "dlp") (LABEL_TAC "hh1"))))))));;

let MLNW_OLD_ABSTRACT = prove
 (mlnw_parse (mlnw_old_stmt mlnw_abs),
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  DISCH_THEN(MLNW_LABELS_TAC
   ["";"";"";"";"";"";"";"xdv";"";"";"n0p";"";"";"yt";
    "gtt";"sc";"-";"res";"dm";"dh";"eig"]) THEN
  MLNW_LEVEL_START_TAC THEN MLNW_POINT_START_TAC THEN
  USE_THEN "ne" (MP_TAC o SPEC `1`) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~((xi:E->W)((hop:num+int->E)(INL l0)) = ring_of_num kx (l0 + 1))`
  ASSUME_TAC THENL
   [USE_THEN "xne" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GENS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l divides cohcarrier_tw_level (N DIV v) Q
        ==> l divides cohcarrier_tw_level N Q`
  (LABEL_TAC "l1l") THENL
   [USE_THEN "leq" (SUBST1_TAC o SYM) THEN
    SPEC_TAC(`cohcarrier_tw_level (N DIV v) Q`,`a:num`) THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\
        (~(l IN sp) /\ ~(l divides cohcarrier_tw_level (N DIV v) Q) \/
         l divides cohcarrier_tw_level (N DIV v) Q)
        ==> prime l /\
            (~(l IN sp) /\ ~(l divides cohcarrier_tw_level N Q) \/
             l divides cohcarrier_tw_level (N DIV v) Q)`
  (LABEL_TAC "g1g") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`l:num`; `cohcarrier_tw_level (N DIV v) Q`; `v:num`]
      PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\
        (~(l IN sp) /\ ~(l divides cohcarrier_tw_level (N DIV v) Q) \/
         l divides cohcarrier_tw_level (N DIV v) Q)
        ==> (INL l:num+int) IN cohcarrier_gens (cohcarrier_tw_level N Q) sp`
  (LABEL_TAC "gin1") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "g1g" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[MLREP_IN_GENS] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d1. d1 IN group_carrier(unit_group(integer_mod_ring
                 (cohcarrier_tw_level (N DIV v) Q)))
         ==> &((dl:num->num)(num_of_int d1)) rem &(cohcarrier_tw_level N Q)
             IN group_carrier(unit_group(integer_mod_ring
                 (cohcarrier_tw_level N Q)))`
  (LABEL_TAC "lu") THENL
   [X_GEN_TAC `d1:int` THEN ASM_SIMP_TAC[MLCHI_IN_UNITS] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `coprime(&((dl:num->num)(num_of_int d1)):int,
              &(cohcarrier_tw_level N Q))`
    MP_TAC THENL
     [REWRITE_TAC[GSYM num_coprime] THEN
      USE_THEN "dlp" (MP_TAC o SPEC `num_of_int d1`) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[num_coprime; INT_OF_NUM_OF_INT]; SIMP_TAC[]];
      ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_EQ; INT_OF_NUM_LT;
                   LE_1; INT_COPRIME_LREM]];
    ALL_TAC] THEN
  USE_THEN "leq" (fun leq -> MP_TAC(REWRITE_RULE[leq] (ISPECL
   [`cohcarrier_tw_level (N DIV v) Q`; `v:num`; mlnw_hq_tm; mlnw_hq1_tm;
    `sp:num->bool`; `(Tp:num->bool) UNION Q`; `kx:W ring`;
    `\l. (xi:E->W)((hop:num+int->E)(INL l))`;
    `\e. (xi:E->W)((hop:num+int->E)(INR e))`;
    `dl:num->num`; `p EXP (cohcarrier_tw_level N Q)`; `l0:num`; `n0:num`;
    `z:int^2^2->W`; `y1:int^2^2->W`] MLNW_FIELD_CLASS))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      USE_THEN "xc" MATCH_MP_TAC THEN ASM_SIMP_TAC[MLREP_IN_GENS];
      X_GEN_TAC `e:int` THEN DISCH_TAC THEN
      USE_THEN "xc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GENS];
      X_GEN_TAC `e:int` THEN STRIP_TAC THEN
      USE_THEN "xdv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `d1:int` THEN DISCH_TAC THEN
      USE_THEN "xh1" MATCH_MP_TAC THEN USE_THEN "hh1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      USE_THEN "zop" (MP_TAC o SPEC `INL l:num+int`) THEN
      (ANTS_TAC THENL
        [ASM_SIMP_TAC[MLREP_IN_GENS];
         REWRITE_TAC[COHCARRIER_OP_FAMILY]]);
      X_GEN_TAC `e:int` THEN DISCH_TAC THEN
      USE_THEN "zop" (MP_TAC o SPEC `INR e:num+int`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[MLREP_IN_GENS];
        REWRITE_TAC[COHCARRIER_OP_FAMILY]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:int^2^2->W`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "z1t") (LABEL_TAC "z1d"))))) THEN
  ABBREV_TAC
   `hv = \g:num+int.
           (hop:num+int->E)
           (if ?l. g = INL l then g
            else INR(&((dl:num->num)(num_of_int(OUTR g))) rem
                     &(cohcarrier_tw_level N Q)))` THEN
  SUBGOAL_THEN
   `(!l. (hv:num+int->E)(INL l) = hop(INL l)) /\
    (!d. hv(INR d) =
         hop(INR(&((dl:num->num)(num_of_int d)) rem
                 &(cohcarrier_tw_level N Q))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "hvl") (LABEL_TAC "hvr")) THENL
   [EXPAND_TAC "hv" THEN CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[distinctness "sum"; GSYM(distinctness "sum"); OUTR]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `tt:E ring`; `k:K ring`; `kx:W ring`; `alg:R->K`;
    `pF:E->K`; `xi:E->W`; `hco:R->E`; `hv:num+int->E`; mlnw_th_tm;
    `cohcarrier_gens (cohcarrier_tw_level (N DIV v) Q) sp`]
   MLNW_POINT_EVAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_SUM_THM; MLREP_IN_GENS] THEN CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "gtt" MATCH_MP_TAC; USE_THEN "pv" MATCH_MP_TAC] THEN
      USE_THEN "gin1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `d:int` THEN DISCH_TAC THEN
      USE_THEN "lu" (MP_TAC o SPEC `d:int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      ASM_SIMP_TAC[MLREP_IN_GENS]];
    DISCH_THEN(LABEL_TAC "unit")] THEN
  PURE_REWRITE_TAC[cohcarrier_tw_ml] THEN
  MATCH_MP_TAC(ISPECL
   [`r:R ring`; `cohcarrier_tw_level (N DIV v) Q`; mlnw_hq1_tm;
    `sp:num->bool`; `k:K ring`; `alg:R->K`; mlnw_th_tm; `kx:W ring`;
    `(xi:E->W) o (hco:R->E)`; `(xi:E->W) o (hv:num+int->E)`;
    `z1:int^2^2->W`] MLNW_LOCALIZED_NONZERO) THEN
  ASM_REWRITE_TAC[FORALL_SUM_THM; MLREP_IN_GENS; o_THM;
                  COHCARRIER_OP_FAMILY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "xc" MATCH_MP_TAC THEN USE_THEN "gin1" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "z1t" MATCH_MP_TAC THEN USE_THEN "g1g" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "xc" MATCH_MP_TAC THEN REWRITE_TAC[MLREP_IN_GENS] THEN
      USE_THEN "lu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "z1d" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* THE MAIN THEOREM, abstract form. A homomorphism xi of tt into a field kx  *)
(* that is 1 on the diamonds at v and whose values at the T_l (l a prime     *)
(* outside sp not dividing the level) and at the diamonds come through a     *)
(* monomorphism jx : a -> kx from elements xa(.) of an integral domain a of  *)
(* characteristic 0: if the module of the data (N DIV v, Tp DELETE v) is     *)
(* zero, then the twisted values are the coefficients of a normalized        *)
(* newform of a level M with v || M and the primes of M dividing the level.  *)
(* MLRPB_TWIST_CORE (away from sp and the primes of the level), then         *)
(* MLPT_POINT_OLD_OR_NEW at v: the new case is the statement, the old case   *)
(* contradicts MLNW_OLD_ABSTRACT (MLPT_EIGENCLASS_OF_POINT).                 *)
(* ========================================================================= *)

let mlnw_newform_at_v vv (_,hop,_,_,_,_) xa =
  "(?M (f:complex->complex) (io:complex->P). " ^
  "~(M = 0) /\\ newform M 2 f /\\ qcoefficient (&1) f 1 = Cx(&1) /\\ " ^
  vv ^ " divides M /\\ ~(" ^ vv ^ " EXP 2 divides M) /\\ " ^
  "(!q. prime q /\\ q divides M ==> q divides " ^ mlnw_lv ^ ") /\\ " ^
  "ring_homomorphism (subring_generated complex_ring " ^
  "{qcoefficient (&1) f qg | qg | prime qg /\\ ~(qg divides M) /\\ " ^
  "~(qg IN (sp UNION {qd | prime qd /\\ qd divides " ^ mlnw_lv ^
  "}))},a) io /\\ " ^
  "(!l d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlnw_lv ^ ") /\\ " ^
  "d IN " ^ mlnw_un ^ " /\\ " ^ mlnw_m3 "d" "d" (mlnw_cl "l") ^ " IN " ^
  mlnw_hq ^
  " ==> io (qcoefficient (&1) f l) = ring_mul a (" ^ xa ^ " " ^ hop "INR d" ^
  ") (" ^ xa ^ " " ^ hop "INL l" ^ ")))";;

let mlnw_newform_at nt xa = mlnw_newform_at_v "v" nt xa;;

let mlnw_main_hyps (tt,hop,hco,hopf,hcof,ty) =
  "prime v /\\ v divides N /\\ ~(v EXP 2 divides N) /\\ v IN sp /\\ " ^
  "integral_domain (a:P ring) /\\ ring_char a = 0 /\\ " ^
  "field (kx:W ring) /\\ ring_monomorphism (a,kx) (jx:P->W) /\\ " ^
  "ring_homomorphism (" ^ tt ^ ",kx) (xi:" ^ ty ^ "->W) /\\ " ^
  "(!l. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlnw_lv ^ ") ==> " ^
  "(xa:" ^ ty ^ "->P) " ^ hop "INL l" ^ " IN ring_carrier a /\\ " ^
  "jx (xa " ^ hop "INL l" ^ ") = xi " ^ hop "INL l" ^ ") /\\ " ^
  "(!e. e IN " ^ mlnw_un ^ " ==> xa " ^ hop "INR e" ^
  " IN ring_carrier a /\\ " ^
  "jx (xa " ^ hop "INR e" ^ ") = xi " ^ hop "INR e" ^ ") /\\ " ^
  "(!d. d IN cohcarrier_tw_diamonds_at " ^ mlnw_lv ^ " {v} ==> xi " ^
  hop "INR d" ^ " = ring_1 kx) /\\ " ^
  "group_carrier(FST " ^ mlnw_mlow ^ ") = {group_id(FST " ^ mlnw_mlow ^
  ")}";;

let mlnw_main_stmt nt =
  let (_,_,_,_,_,ty) = nt in
  "!" ^ mlnw_binders ^ " v (a:P ring) (kx:W ring) (jx:P->W) (xi:" ^ ty ^
  "->W) (xa:" ^ ty ^ "->P) (tt:E ring) (hop:num+int->E) (hco:R->E). " ^
  mlnw_setting ^ " ==> " ^ mlnw_main_hyps nt ^ " /\\ " ^
  mlnw_ring_concl nt ^ " /\\ " ^ mlnw_h_eigen nt ^
  " ==> " ^ mlnw_newform_at nt "xa";;

let mlnw_hopa t = let (_,h,_,_,_,_) = mlnw_abs in h t;;

let MLNW_MAIN_ABSTRACT = prove
 (mlnw_parse (mlnw_main_stmt mlnw_abs),
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  DISCH_THEN(MLNW_LABELS_TAC
   ["";"";"";"";"";"";"";"";"";"xal";"xae";"xdv";"mz";
    "gtt";"sc";"";"res";"dm";"dh";"eig"]) THEN
  USE_THEN "set" (fun th -> LABEL_TAC "old" (MATCH_MP
   (ISPECL
     [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
      `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`; `sp:num->bool`;
      `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`; `al:num->K`;
      `v:num`; `kx:W ring`; `xi:E->W`] MLNW_OLD_ABSTRACT) th)) THEN
  MLNW_LEVEL_START_TAC THEN REMOVE_THEN "dia" (K ALL_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(LABEL_TAC "inj" o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `ring_char (kx:W ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:P ring`; `kx:W ring`; `jx:P->W`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(jx:P->W)(ring_1 a) = ring_1 kx /\
    (!m. jx(ring_of_num a m) = ring_of_num kx m) /\
    (!x y. x IN ring_carrier a /\ y IN ring_carrier a
           ==> jx(ring_mul a x y) = ring_mul kx (jx x) (jx y))`
  (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "jnum") (LABEL_TAC "jmul"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1;
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_OF_NUM;
      MATCH_MP_TAC RING_HOMOMORPHISM_MUL] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MLNW_POINT_START_TAC THEN
  SUBGOAL_THEN
   (mlnw_parse ("!e e'. e IN " ^ mlnw_un ^ " /\\ e' IN " ^ mlnw_un ^
                " ==> " ^ mlnw_m2 "e" "e'" ^ " IN " ^ mlnw_un))
  (LABEL_TAC "umul") THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[RING_UNIT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mlnw_parse ("!e. e IN " ^ mlnw_hq ^ " ==> e IN " ^ mlnw_un))
  (LABEL_TAC "hun") THENL
   [MP_TAC(ISPECL
     [`unit_group(integer_mod_ring (cohcarrier_tw_level N Q))`;
      mlnw_hq_tm] SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mlnw_parse
     ("!e e'. e IN " ^ mlnw_un ^ " /\\ e' IN " ^ mlnw_un ^
      " ==> (xa:E->P) " ^ mlnw_hopa ("INR " ^ mlnw_m2 "e" "e'") ^
      " = ring_mul (a:P ring) (xa " ^ mlnw_hopa "INR e" ^ ") (xa " ^
      mlnw_hopa "INR e'" ^ ")"))
  (LABEL_TAC "cdm") THENL
   [MAP_EVERY X_GEN_TAC [`e:int`; `e':int`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    USE_THEN "umul" (MP_TAC o SPECL [`e:int`; `e':int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mlnw_parse
     ("!e. e IN " ^ mlnw_hq ^ " ==> (xa:E->P) " ^ mlnw_hopa "INR e" ^
      " = ring_1 (a:P ring)"))
  (LABEL_TAC "cdh") THENL
   [X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    USE_THEN "hun" (MP_TAC o SPEC `e:int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mlnw_parse
     ("!m0. ~(m0 = 0) ==> ?l. prime l /\\ " ^
      "~(l IN sp \\/ prime l /\\ l divides " ^ mlnw_lv ^ ") /\\ " ^
      "(l == 1) (mod m0) /\\ ~((xa:E->P) " ^ mlnw_hopa "INL l" ^
      " = ring_of_num (a:P ring) (l + 1))"))
  (LABEL_TAC "nea") THENL
   [X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
    USE_THEN "ne" (MP_TAC o SPEC `m0:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MLNW_USE_TAC "xne" (SPEC `l:num`) [MLREP_IN_GENS] THEN
    USE_THEN "xal" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   [mlnw_lv_tm; mlnw_hq_tm;
    `sp UNION {qd | prime qd /\ qd divides cohcarrier_tw_level N Q}`;
    `(Tp:num->bool) UNION Q`; `a:P ring`; `kx:W ring`; `jx:P->W`;
    `\l:num. (xa:E->P)((hop:num+int->E)(INL l))`;
    `\e:int. (xa:E->P)((hop:num+int->E)(INR e))`;
    `z:int^2^2->W`; `p EXP (cohcarrier_tw_level N Q)`]
   MLRPB_TWIST_CORE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      X_GEN_TAC `l:num` THEN ASM_CASES_TAC `prime l` THEN
      ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
      USE_THEN "xal" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      X_GEN_TAC `e:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `l:num` THEN ASM_CASES_TAC `prime l` THEN
      ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
      USE_THEN "xal" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      USE_THEN "zop" (MP_TAC o SPEC `INL l:num+int`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[MLREP_IN_GENS];
        REWRITE_TAC[COHCARRIER_OP_FAMILY]];
      X_GEN_TAC `e:int` THEN DISCH_TAC THEN
      USE_THEN "xae" (MP_TAC o SPEC `e:int`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      USE_THEN "zop" (MP_TAC o SPEC `INR e:num+int`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[MLREP_IN_GENS];
        REWRITE_TAC[COHCARRIER_OP_FAMILY]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vp:num->bool` (X_CHOOSE_THEN
   `y:((complex->complex)->complex->complex)->P`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vpc")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yv")))))) THEN
  SUBGOAL_THEN `~((v:num) IN vp)` ASSUME_TAC THENL
   [DISCH_TAC THEN USE_THEN "vpc" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(c:int) IN cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) {v}`
    ASSUME_TAC THENL
     [REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM; NPRODUCT_SING;
                  I_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `~((xa:E->P)((hop:num+int->E)(INR c)) = ring_1 (a:P ring))` THEN
    REWRITE_TAC[] THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(vp:num->bool) /\
    (!w. w IN vp ==> prime w /\ w divides cohcarrier_tw_level N Q)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vpp")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(Tp:num->bool) UNION Q` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:num` THEN DISCH_TAC THEN
      USE_THEN "vq" (MP_TAC o SPEC `w:num`) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      UNDISCH_TAC `(vp:num->bool) SUBSET Tp UNION Q` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `vp:num->bool` MLRPB_PRIME_DIVIDES_NPRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    USE_THEN "vpp" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "vpd")] THEN
  ABBREV_TAC
   `n0 = cohcarrier_tw_level (N DIV v) Q * nproduct vp (\w:num. w)` THEN
  SUBGOAL_THEN `~(n0 = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\w:num. w`; `vp:num->bool`] NPRODUCT_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
    X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    USE_THEN "vpp" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v divides n0)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL
     [`v:num`; `cohcarrier_tw_level (N DIV v) Q`; `nproduct vp (\w:num. w)`]
     PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MLNW_USE_TAC "vpd" (SPEC `v:num`) [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `n0 * v = cohcarrier_tw_level N Q * nproduct vp (\w:num. w)`
  (LABEL_TAC "n0v") THENL
   [EXPAND_TAC "n0" THEN USE_THEN "leq" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(cohcarrier_tw_level N Q * nproduct vp (\w:num. w) = 0)`
  ASSUME_TAC THENL
   [USE_THEN "n0v" (SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_EQ_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\
        q divides cohcarrier_tw_level N Q * nproduct vp (\w:num. w)
        ==> q divides cohcarrier_tw_level N Q`
  (LABEL_TAC "sql") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`q:num`; `cohcarrier_tw_level N Q`; `nproduct vp (\w:num. w)`]
     PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "vpp" (MP_TAC o SPEC `q:num`) THEN
    ANTS_TAC THENL
     [USE_THEN "vpd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime q /\ q divides n0 ==> q divides cohcarrier_tw_level N Q`
  (LABEL_TAC "p5") THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "sql" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "n0v" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "n0v" (fun n0v -> MP_TAC(REWRITE_RULE[n0v] (ISPECL
   [`n0:num`; `v:num`;
    `sp UNION {qd | prime qd /\ qd divides cohcarrier_tw_level N Q}`;
    `a:P ring`; `y:((complex->complex)->complex->complex)->P`]
   MLPT_POINT_OLD_OR_NEW))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN DISJ2_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "sql" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
   (X_CHOOSE_THEN `e:complex->P` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
   (CONJUNCTS_THEN2 (LABEL_TAC "ev") MP_TAC))))))))) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x':((complex->complex)->complex->complex)->P`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xy")))))) THENL
   [MAP_EVERY EXISTS_TAC
     [`M0:num`; `f0:complex->complex`; `e:complex->P`] THEN
    REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `0 divides cohcarrier_tw_level N Q * nproduct vp (\w:num. w)` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      USE_THEN "sql" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
      USE_THEN "ev" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "yv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n0:num`;
    `sp UNION {qd | prime qd /\ qd divides cohcarrier_tw_level N Q}`;
    `kx:W ring`;
    `(jx:P->W) o (x':((complex->complex)->complex->complex)->P)`]
   MLPT_EIGENCLASS_OF_POINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN DISJ2_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "p5" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `a:P ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:int^2^2->W`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "y1t")))) THEN
  USE_THEN "old" (MP_TAC o SPECL
   [`n0:num`; `y1:int^2^2->W`; `tt:E ring`; `hop:num+int->E`;
    `hco:R->E`]) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `d:int`] THEN STRIP_TAC THEN
  USE_THEN "y1t" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "xy" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "yv" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "xal" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "xae" (MP_TAC o SPEC `d:int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "jmul" (MP_TAC o SPECL
   [`(xa:E->P)((hop:num+int->E)(INR d))`;
    `(xa:E->P)((hop:num+int->E)(INL l))`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE THREE STATEMENTS: AUXILIARY FACTS.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The product of a finite set of primes dividing n divides n, and the       *)
(* diamonds at one prime v of a finite set V of primes dividing the level    *)
(* are among the diamonds at V.                                              *)
(* ------------------------------------------------------------------------- *)

let MLNW_NPRODUCT_DIVIDES = prove
 (`!n s. FINITE s
         ==> (!w. w IN s ==> prime w /\ w divides n)
             ==> nproduct s I divides n`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NPRODUCT_CLAUSES; DIVIDES_1] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; I_THM] THEN
  REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `coprime(x,nproduct s I)` MP_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
    MP_TAC(SPEC `s:num->bool` MLRPB_PRIME_DIVIDES_NPRODUCT) THEN
    ASM_REWRITE_TAC[NOT_IMP] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:num`) THEN ASM_REWRITE_TAC[GSYM I_DEF];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`x divides n`; `nproduct s I divides n`] THEN
  SPEC_TAC(`nproduct s I`,`b:num`) THEN CONV_TAC NUMBER_RULE);;

let MLNW_DIAMONDS_AT_MONO = prove
 (`!L (V:num->bool) v d.
        ~(L = 0) /\ FINITE V /\ (!w. w IN V ==> prime w /\ w divides L) /\
        v IN V /\ d IN cohcarrier_tw_diamonds_at L {v}
        ==> d IN cohcarrier_tw_diamonds_at L V`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_tw_diamonds_at; IN_ELIM_THM; NPRODUCT_SING;
              I_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`L:num`; `V:num->bool`] MLNW_NPRODUCT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [MLNW_DIVIDES] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`I:num->num`; `V:num->bool`; `v:num`] NPRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  ABBREV_TAC `b = nproduct (V DELETE v) I` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `~(v = 0) /\ ~(b = 0) /\ ~(a = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~((v * b) * a = 0)` THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM; GSYM CONJ_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((v * b) * a) DIV (v * b) = a /\ ((v * b) * a) DIV v = b * a`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST_ALL_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; LT_NZ; MULT_EQ_0] THEN
    REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  UNDISCH_TAC `((d:int) == &1) (mod &(b * a))` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The data (N DIV v, Tp DELETE v) satisfy the hypotheses of the lemmas: the *)
(* three hypotheses on the Taylor-Wiles modules (the DISCHARGE theorems) and *)
(* the side conditions of ML_IAC_RA82_TW_SIDE.                               *)
(* ------------------------------------------------------------------------- *)

let mlnw_lower_facts =
  "ia_tw_free_hyp qb rb Sg r p (N DIV v) (Tp DELETE v) sp k alg thetabar " ^
  "/\\ ia_tw_coinv_hyp qb rb Sg r p (N DIV v) (Tp DELETE v) sp k alg " ^
  "thetabar /\\ " ^
  "ia_tw_qold_hyp qb rb Sg r p (N DIV v) (Tp DELETE v) sp k alg thetabar " ^
  "/\\ ~(N DIV v = 0) /\\ (!w. w IN Tp DELETE v ==> w divides N DIV v) " ^
  "/\\ DISJOINT (Tp DELETE v) Q /\\ ~(" ^ mlnw_lv1 ^ " = 0) /\\ " ^
  "(!w. w IN (Tp DELETE v) UNION Q ==> w divides " ^ mlnw_lv1 ^ ")";;

let MLNW_LOWER_HYPS = prove
 (mlnw_parse
   ("!" ^ mlnw_binders ^ " v. " ^ mlnw_setting ^
    " /\\ prime v /\\ v divides N /\\ ~(v EXP 2 divides N) ==> " ^
    mlnw_lower_facts),
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "tpc" (el 21 cs) THEN LABEL_TAC "sgc" (el 22 cs) THEN
    MAP_EVERY ASSUME_TAC cs) THEN
  SUBGOAL_THEN `N DIV v * v = N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N DIV v = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `N DIV v * v = N` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N DIV v) divides N` ASSUME_TAC THENL
   [UNDISCH_TAC `N DIV v * v = N` THEN SPEC_TAC(`N DIV v`,`a:num`) THEN
    GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN Tp DELETE v
        ==> prime w /\ w divides N DIV v /\ ~((w * w) divides N DIV v)`
  (LABEL_TAC "tp1") THENL
   [X_GEN_TAC `w:num` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    USE_THEN "tpc" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`w:num`; `N DIV v`; `v:num`] PRIME_DIVPROD) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC MP_TAC) THEN
      ASM_SIMP_TAC[DIVIDES_PRIME_PRIME];
      DISCH_TAC THEN UNDISCH_TAC `~((w * w) divides N)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_TRANS THEN
      EXISTS_TAC `N DIV v` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ l divides N DIV v * p
        ==> ideal_generated
             (ring_of_integers (subfield_generated (qb:A ring) {}))
             {ring_of_num qb l} IN (Sg:(A->bool)->bool)`
  (LABEL_TAC "sg1") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "sgc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `N DIV v * p` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_MUL2 THEN
    ASM_REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`; `N DIV v`;
    `(Tp:num->bool) DELETE v`] ML_IAC_RA82_TW_SIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    USE_THEN "tp1" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IA_TW_FREE_HYP_DISCHARGE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC IA_TW_COINV_HYP_DISCHARGE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC IA_TW_QOLD_HYP_DISCHARGE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    USE_THEN "tp1" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* ML_TW_NEW_AT: the general statement. In the setting (30 conjuncts), for a *)
(* prime v of sp that divides N exactly once: if the Taylor-Wiles module of  *)
(* the data (N DIV v, Tp DELETE v) is zero, then every point x of the Hecke  *)
(* ring of the level N that is 1 on the diamonds at v carries a normalized   *)
(* newform of a level M with v || M whose coefficients are the twisted       *)
(* traces of x.                                                              *)
(* ========================================================================= *)

let mlnw_point_tt_at vv dset =
  let (tt,hop,_,_,_,ty) = mlnw_conc in
  "DVR (a:P ring) /\\ maximal_ideal a j /\\ adically_complete a j /\\ " ^
  "FINITE(ring_carrier(quotient_ring a j)) /\\ ring_char a = 0 /\\ " ^
  "ring_of_num a p IN j /\\ ring_homomorphism (" ^ tt ^ ",a) (x:" ^ ty ^
  "->P) /\\ (!d. d IN cohcarrier_tw_diamonds_at " ^ mlnw_lv ^ " " ^ dset ^
  " ==> x " ^ hop "INR d" ^ " = ring_1 a)";;

let mlnw_tw_new_at_stmt =
  "!" ^ mlnw_binders ^ " v (a:P ring) j (x:" ^ mlnw_e ^ "->P). " ^
  mlnw_setting ^ " /\\ prime v /\\ v divides N /\\ " ^
  "~(v EXP 2 divides N) /\\ v IN sp /\\ " ^ mlnw_point_tt_at "v" "{v}" ^
  " /\\ group_carrier(FST " ^ mlnw_mlow ^ ") = {group_id(FST " ^ mlnw_mlow ^
  ")} ==> " ^ mlnw_newform_at mlnw_conc "x";;

(* The main theorem in the concrete notation, at the fraction field of a.   *)
let mlnw_x_tm = mk_var("x",mk_fun_ty (parse_type mlnw_e) `:P`);;
let mlnw_tt_tm = let (tt,_,_,_,_,_) = mlnw_conc in mlnw_parse tt;;

let mlnw_main_dvr =
  let ety = parse_type mlnw_e in
  let th = INST_TYPE [`:P#P->bool`,`:W`] (mlnw_concrete MLNW_MAIN_ABSTRACT) in
  let jv = `jx:P->P#P->bool` in
  PURE_REWRITE_RULE[o_THM]
   (INST [list_mk_icomb "o" [jv; mlnw_x_tm],
          mk_var("xi",mk_fun_ty ety `:P#P->bool`);
          mlnw_x_tm,mk_var("xa",mk_fun_ty ety `:P`)] th);;

let mlnw_eigenclass_dvr = INST_TYPE [`:P#P->bool`,`:W`] mlnw_eigenclass_inst;;

let ML_TW_NEW_AT = prove
 (mlnw_parse mlnw_tw_new_at_stmt,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ss,ps = chop_list 30 (CONJUNCTS th) in
    LABEL_TAC "set" (end_itlist CONJ ss) THEN
    MLNW_LABELS_TAC ["";"";"";"";"";"-";"-";"-";"";"-";"";"xdv";"mz"]
     (end_itlist CONJ ps)) THEN
  SUBGOAL_THEN `integral_domain (a:P ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC PID_IMP_INTEGRAL_DOMAIN THEN
    UNDISCH_TAC `DVR (a:P ring)` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (fraction_ring (a:P ring)) /\
    ring_monomorphism (a,fraction_ring a)
      (ring_fractionate a {c | ring_regular a c})`
  MP_TAC THENL
   [ASM_REWRITE_TAC[FRACTION_FIELD; RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  SPEC_TAC(`ring_fractionate (a:P ring) {c | ring_regular a c}`,
           `jx:P->P#P->bool`) THEN
  SPEC_TAC(`fraction_ring (a:P ring)`,`kx:(P#P->bool) ring`) THEN
  MAP_EVERY X_GEN_TAC [`kx:(P#P->bool) ring`; `jx:P->P#P->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   (mlnw_parse
     (let (tt,_,_,_,_,ty) = mlnw_conc in
      "ring_homomorphism (" ^ tt ^ ",(kx:(P#P->bool) ring)) " ^
      "((jx:P->P#P->bool) o (x:" ^ ty ^ "->P))"))
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `a:P ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC mlnw_main_dvr THEN
  ANTS_TAC THENL [USE_THEN "set" ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  USE_THEN "set" (MLNW_LABELS_TAC ["gtt";"sc";"";"res";"dm";"dh"] o
                  MATCH_MP MLNW_RING_TT) THEN
  ASSUME_TAC mlnw_eigenclass_dvr THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC mlnw_tt_tm THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gtt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GENS];
    X_GEN_TAC `e:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC mlnw_tt_tm THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "gtt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[MLREP_IN_GENS];
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    USE_THEN "xdv" (MP_TAC o SPEC `d:int`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* ML_TW_POINT_NEW_AT: the instance at a prime v0 of Tp that lies in sp, in  *)
(* the form of the area at a prime other than p: if the module M1 of the     *)
(* data (N DIV v0, Tp DELETE v0) with the trivial character is zero, then    *)
(* every point of the Hecke ring of the level N on which the diamonds at Tp  *)
(* are 1 carries a newform new at v0. The module of the lower data is zero   *)
(* with M1 (it is free over the group ring: ML_IAC_RA81_TW_FREE_ZERO), and   *)
(* the diamonds at v0 are among those at Tp (MLNW_DIAMONDS_AT_MONO).         *)
(* ========================================================================= *)

let mlnw_m1 =
  "(cohcarrier_tw_char_quotient (r:R ring) p (N DIV v0) (Tp DELETE v0) Q sp" ^
  " (k:K ring) (alg:R->K) " ^ mlnw_th ^
  " (cohcarrier_tw_diamonds_at (cohcarrier_tw_level (N DIV v0) Q)" ^
  " (Tp DELETE v0)) (\\d. ring_1 r))";;

let mlnw_tw_point_new_at_stmt =
  "!" ^ mlnw_binders ^ " v0. " ^ mlnw_setting ^ " /\\ " ^
  "v0 IN Tp /\\ v0 IN sp /\\ " ^
  "group_carrier(FST " ^ mlnw_m1 ^ ") = {group_id(FST " ^ mlnw_m1 ^ ")} " ^
  "==> (!(a:P ring) j (x:" ^ mlnw_e ^ "->P). " ^
  mlnw_point_tt_at "v0" "Tp" ^ " ==> " ^
  mlnw_newform_at_v "v0" mlnw_conc "x" ^ ")";;

let ML_TW_POINT_NEW_AT = prove
 (mlnw_parse mlnw_tw_point_new_at_stmt,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ss,ps = chop_list 30 (CONJUNCTS th) in
    LABEL_TAC "set" (end_itlist CONJ ss) THEN
    LABEL_TAC "tpc" (el 21 ss) THEN
    MLNW_LABELS_TAC ["";"";"m1"] (end_itlist CONJ ps)) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLNW_LABELS_TAC ["";"";"";"";"";"";"";"xdt"]) THEN
  USE_THEN "tpc" (MP_TAC o SPEC `v0:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM EXP_2] THEN STRIP_TAC THEN
  USE_THEN "set" (MLNW_LABELS_TAC mlnw_fact_labels o
                  MATCH_MP MLNW_SETTING_FACTS) THEN
  USE_THEN "set" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP MLNW_LOWER_HYPS (end_itlist CONJ
     (CONJUNCTS th @
      [ASSUME `prime(v0:num)`; ASSUME `(v0:num) divides N`;
       ASSUME `~((v0:num) EXP 2 divides N)`])))) THEN
  REMOVE_THEN "m1" (ASSUME_TAC o REWRITE_RULE[GSYM trivial_group]) THEN
  USE_THEN "set" STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_tw_free (r:R ring) p (N DIV v0) (Tp DELETE v0) Q sp
      (k:K ring) (alg:R->K) (ia_tw_theta (thetabar:num+int->K) Q (al:num->K))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [ia_tw_free_hyp]) THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
    `p:num`; `N:num`; `Tp:num->bool`; `Q:num->bool`; `sp:num->bool`;
    `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`; `al:num->K`;
    `v0:num`; `a:P ring`; `j:P->bool`; mlnw_x_tm] ML_TW_NEW_AT) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN USE_THEN "xdt" MATCH_MP_TAC THEN
    MATCH_MP_TAC MLNW_DIAMONDS_AT_MONO THEN EXISTS_TAC `v0:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `FINITE((Tp:num->bool) UNION Q)` THEN
      SIMP_TAC[FINITE_UNION];
      X_GEN_TAC `w:num` THEN DISCH_TAC THEN
      USE_THEN "vq" (MP_TAC o SPEC `w:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_UNION]; SIMP_TAC[]]];
    REWRITE_TAC[GSYM trivial_group] THEN
    MATCH_MP_TAC(ISPECL
     [`r:R ring`; `p:num`; `N DIV v0`; `(Tp:num->bool) DELETE v0`;
      `Q:num->bool`; `sp:num->bool`; `k:K ring`; `alg:R->K`; mlnw_th_tm;
      `(Tp:num->bool) DELETE v0`] ML_IAC_RA81_TW_FREE_ZERO) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE INSTANCE AT p: POINTS OF A SUBRING. Two general lemmas on rings: a    *)
(* prime ideal is the kernel of a homomorphism into a field, and a point x   *)
(* (into an integral domain a) of a subring of a ring tt that is a finite    *)
(* algebra over r extends to a homomorphism xi of tt into a field kx, with a *)
(* monomorphism jx of the image of x into kx such that jx o x = xi on the    *)
(* subring (lying over).                                                     *)
(* ========================================================================= *)

let MLNW_PRIME_IDEAL_FIELD_POINT = prove
 (`!(s:B ring) q.
        prime_ideal s q
        ==> ?(kx:((B->bool)#(B->bool)->bool) ring) xi.
              field kx /\ ring_homomorphism (s,kx) xi /\
              (!y. y IN ring_carrier s ==> (xi y = ring_0 kx <=> y IN q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (s:B ring) q` ASSUME_TAC THENL
   [ASM_MESON_TAC[prime_ideal; proper_ideal]; ALL_TAC] THEN
  ABBREV_TAC `qr = quotient_ring (s:B ring) q` THEN
  SUBGOAL_THEN `integral_domain (qr:(B->bool) ring)` ASSUME_TAC THENL
   [EXPAND_TAC "qr" THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_QUOTIENT_RING];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`fraction_ring (qr:(B->bool) ring)`;
    `ring_fractionate (qr:(B->bool) ring) {c | ring_regular qr c} o
     ring_coset (s:B ring) q`] THEN
  ASM_REWRITE_TAC[FRACTION_FIELD] THEN
  MP_TAC(ISPEC `qr:(B->bool) ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fi")) THEN
  SUBGOAL_THEN `ring_homomorphism (s:B ring,qr) (ring_coset s q)`
  ASSUME_TAC THENL
   [EXPAND_TAC "qr" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `qr:(B->bool) ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `(y:B) IN q <=> ring_coset s q y = ring_0 (qr:(B->bool) ring)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`s:B ring`; `q:B->bool`] RING_KERNEL_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
    ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN USE_THEN "fi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let MLNW_POINT_EXTENSION = prove
 (`!(r:R ring) (tt:E ring) (a:P ring) (hco:R->E) (s:E->bool) (x:E->P).
        ring_homomorphism (r,tt) hco /\ finite_algebra (r,tt) hco /\
        ring_homomorphism (r,subring_generated tt s) hco /\
        integral_domain a /\
        ring_homomorphism (subring_generated tt s,a) x
        ==> ?(kx:((E->bool)#(E->bool)->bool) ring) xi jx.
              field kx /\ ring_homomorphism (tt,kx) xi /\
              ring_monomorphism
               (subring_generated a
                 (IMAGE x (ring_carrier(subring_generated tt s))),kx) jx /\
              (!t. t IN ring_carrier(subring_generated tt s)
                   ==> jx(x t) = xi t)`,
  REPEAT GEN_TAC THEN ABBREV_TAC `tr = subring_generated (tt:E ring) s` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (tr:E ring,tt) I` ASSUME_TAC THENL
   [EXPAND_TAC "tr" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[MLLIFT_RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier (tr:E ring) ==> t IN ring_carrier tt`
  (LABEL_TAC "trt") THENL
   [EXPAND_TAC "tr" THEN
    REWRITE_TAC[GSYM SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier tt ==> integral_element (tr:E ring,tt) I y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:E` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:R ring`; `tt:E ring`; `tr:E ring`; `tt:E ring`; `hco:R->E`;
      `I:E->E`; `hco:R->E`; `I:E->E`; `y:E`]
     INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[I_THM; MLLIFT_RING_HOMOMORPHISM_I] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:R ring`; `tt:E ring`; `hco:R->E`]
      FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION) THEN
    ASM_REWRITE_TAC[integral_extension] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr:E ring`; `tt:E ring`; `I:E->E`; `ring_kernel (tr:E ring,a:P ring) x`]
   INTEGRAL_EXTENSION_LYING_OVER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRIME_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:E` THEN REWRITE_TAC[I_THM; ring_kernel; IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`tr:E ring`; `a:P ring`; `x:E->P`]
        RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "tr" THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:E->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qk"))) THEN
  MP_TAC(ISPECL [`tt:E ring`; `q:E->bool`] MLNW_PRIME_IDEAL_FIELD_POINT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `kx:((E->bool)#(E->bool)->bool) ring` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `xi:E->(E->bool)#(E->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "xiq"))) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier (tr:E ring)
        ==> ((x:E->P) t = ring_0 a <=>
             (xi:E->(E->bool)#(E->bool)->bool) t = ring_0 kx)`
  (LABEL_TAC "trk") THENL
   [X_GEN_TAC `t:E` THEN DISCH_TAC THEN
    USE_THEN "qk" (MP_TAC o SPEC `t:E` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `a' = subring_generated (a:P ring) (IMAGE (x:E->P) (ring_carrier tr))` THEN
  SUBGOAL_THEN
   `ring_carrier (a':P ring) = IMAGE (x:E->P) (ring_carrier tr)`
  (LABEL_TAC "acar") THENL
   [MP_TAC(ISPECL
     [`tr:E ring`; `a:P ring`; `x:E->P`; `ring_carrier (tr:E ring)`]
     SUBRING_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; SUBRING_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_epimorphism (tr:E ring,a':P ring) x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_epimorphism] THEN EXPAND_TAC "a'" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr:E ring`; `a':P ring`; `kx:((E->bool)#(E->bool)->bool) ring`;
    `x:E->P`; `xi:E->(E->bool)#(E->bool)->bool`]
   RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "tr" THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `t:E` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "trk" (MP_TAC o SPEC `t:E`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      UNDISCH_TAC `(x:E->P) t = ring_0 a'` THEN EXPAND_TAC "a'" THEN
      REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `jx:P->(E->bool)#(E->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jxx"))) THEN
  EXISTS_TAC `jx:P->(E->bool)#(E->bool)->bool` THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `t:E` THEN DISCH_TAC THEN
  MLNW_USE_TAC "jxx" (SPEC `t:E`) [] THEN DISCH_THEN SUBST1_TAC THEN
  MLNW_USE_TAC "trk" (SPEC `t:E`) [] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXPAND_TAC "a'" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]);;

(* ========================================================================= *)
(* ML_IA_PN: the instance at v = p for the points of the trace ring. In the  *)
(* setting (33 conjuncts: p in sp, the primes of N in sp, p not in Tp), if   *)
(* p divides N exactly once and the module of level N DIV p is zero, then    *)
(* every point x of the trace ring carries a newform new at p (the piece     *)
(* NEWP of the split of ML_REP_CHI). The point is extended to the Hecke ring *)
(* by MLNW_POINT_EXTENSION; the main theorem is used at the image a' of x;   *)
(* the diamonds at p lie in H since p is not in Tp UNION Q; the module of    *)
(* the data (N DIV p, Tp DELETE p) is zero by ML_IAC_RA81_STEPC_F0, _QOLD,   *)
(* _F of FLT/ml_q_iacore.ml.                                                 *)
(* ========================================================================= *)

let mlnw_sgen =
  let (_,_,_,hopf,hcof,_) = mlnw_conc in
  "(IMAGE " ^ hopf ^ " " ^ mlnw_gs ^ " UNION IMAGE " ^ hcof ^
  " (ring_carrier r))";;
let mlnw_tr =
  let (tt,_,_,_,_,_) = mlnw_conc in
  "(subring_generated " ^ tt ^ " " ^ mlnw_sgen ^ ")";;

let mlnw_ia_pn_stmt =
  let (tt,hop,_,_,_,ty) = mlnw_conc in
  "!" ^ mlnw_binders ^ ". " ^ mlnw_setting ^
  " /\\ p IN sp /\\ (!q. prime q /\\ q divides N ==> q IN sp)" ^
  " /\\ ~(p IN Tp) /\\ p divides N /\\ ~(p EXP 2 divides N) /\\ " ^
  "~ia_modular_level r (N DIV p) sp k alg thetabar ==> " ^
  "(!(a:P ring) j (x:" ^ ty ^ "->P). " ^
  "DVR (a:P ring) /\\ maximal_ideal a j /\\ adically_complete a j /\\ " ^
  "FINITE(ring_carrier(quotient_ring a j)) /\\ ring_char a = 0 /\\ " ^
  "ring_of_num a p IN j /\\ " ^
  "ring_homomorphism (" ^ mlnw_tr ^ ",a) (x:" ^ ty ^ "->P)" ^
  " ==> ?M (f:complex->complex) (io:complex->P). " ^
  "~(M = 0) /\\ newform M 2 f /\\ qcoefficient (&1) f 1 = Cx(&1) /\\ " ^
  "p divides M /\\ ~(p EXP 2 divides M) /\\ " ^
  "(!q. prime q /\\ q divides M ==> q IN sp UNION Q) /\\ " ^
  "ring_homomorphism (subring_generated complex_ring " ^
  "{qcoefficient (&1) f qg | qg | prime qg /\\ ~(qg divides M) /\\ " ^
  "~(qg IN (sp UNION Q) DIFF {p})},a) io /\\ " ^
  "(!l d. prime l /\\ ~(l IN sp) /\\ ~(l divides " ^ mlnw_lv ^ ") /\\ " ^
  "d IN " ^ mlnw_un ^ " /\\ " ^ mlnw_m3 "d" "d" (mlnw_cl "l") ^ " IN " ^
  mlnw_hq ^
  " ==> io (qcoefficient (&1) f l) = ring_mul a (x " ^ hop "INR d" ^
  ") (x " ^ hop "INL l" ^ ")))";;

(* The terms of the proof: the type E of the operators, the type of the     *)
(* field of MLNW_POINT_EXTENSION, the trace ring, the image a' of the       *)
(* point, and the main theorem at v = p, a = a', xa = x.                    *)
let mlnw_ety = parse_type mlnw_e;;
let mlnw_wpn =
  mk_fun_ty
   (mk_type("prod",[mk_fun_ty mlnw_ety bool_ty; mk_fun_ty mlnw_ety bool_ty]))
   bool_ty;;
let mlnw_tr_tm = mlnw_parse mlnw_tr
and mlnw_sgen_tm = mlnw_parse mlnw_sgen
and mlnw_gs_tm = mlnw_parse mlnw_gs
and mlnw_hopf_tm = (let (_,_,_,hopf,_,_) = mlnw_conc in mlnw_parse hopf)
and mlnw_hcof_tm = (let (_,_,_,_,hcof,_) = mlnw_conc in mlnw_parse hcof);;
let mlnw_apn_tm =
  mlnw_parse ("(subring_generated (a:P ring) (IMAGE (x:" ^ mlnw_e ^
              "->P) (ring_carrier " ^ mlnw_tr ^ ")))");;
let mlnw_kx_pn = mk_var("kx",mk_type("ring",[mlnw_wpn]))
and mlnw_xi_pn = mk_var("xi",mk_fun_ty mlnw_ety mlnw_wpn)
and mlnw_jx_pn = mk_var("jx",mk_fun_ty `:P` mlnw_wpn);;

let mlnw_main_pn =
  INST [mlnw_apn_tm,`a:P ring`; mlnw_x_tm,mk_var("xa",mk_fun_ty mlnw_ety `:P`);
        `p:num`,`v:num`]
   (INST_TYPE [mlnw_wpn,`:W`] (mlnw_concrete MLNW_MAIN_ABSTRACT));;

let mlnw_wpn_s = "((" ^ mlnw_e ^ "->bool)#(" ^ mlnw_e ^ "->bool)->bool)";;
let mlnw_apn =
  "(subring_generated (a:P ring) (IMAGE (x:" ^ mlnw_e ^
  "->P) (ring_carrier " ^ mlnw_tr ^ ")))";;
let mlnw_hopc t = let (_,h,_,_,_,_) = mlnw_conc in h t;;

let mlnw_extension_pn =
  ISPECL [`r:R ring`; mlnw_tt_tm; `a:P ring`; mlnw_hcof_tm; mlnw_sgen_tm;
          mlnw_x_tm] MLNW_POINT_EXTENSION;;

let mlnw_generator_in_pn =
  GEN `t:num+int` (CONV_RULE(DEPTH_CONV BETA_CONV) (ISPECL
   [mlnw_tt_tm; mlnw_hopf_tm; mlnw_gs_tm;
    (let (_,_,_,_,hcof,_) = mlnw_conc in
     mlnw_parse ("(IMAGE " ^ hcof ^ " (ring_carrier r))"));
    `t:num+int`] MLRPB_GENERATOR_IN));;

let ML_IA_PN = prove
 (mlnw_parse mlnw_ia_pn_stmt,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let ss,ps = chop_list 30 cs in
    LABEL_TAC "set" (end_itlist CONJ ss) THEN
    LABEL_TAC "set33" (end_itlist CONJ (fst(chop_list 33 cs))) THEN
    MAP_EVERY ASSUME_TAC
     [el 0 ss; el 11 ss; el 20 ss; el 21 ss; el 22 ss; el 25 ss; el 26 ss;
      el 27 ss] THEN
    MLNW_LABELS_TAC ["";"nsp";"";"";"";"nml"] (end_itlist CONJ ps)) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MLNW_LABELS_TAC ["";"-";"-";"-";"";"-";""]) THEN
  USE_THEN "set" (MLNW_LABELS_TAC mlnw_fact_labels o
                  MATCH_MP MLNW_SETTING_FACTS) THEN
  USE_THEN "set" (fun th ->
    let th' = end_itlist CONJ
     (CONJUNCTS th @
      [ASSUME `prime(p:num)`; ASSUME `(p:num) divides N`;
       ASSUME `~((p:num) EXP 2 divides N)`]) in
    MLNW_LABELS_TAC ["";"";"";"";"";"";"";"v1l"]
     (MATCH_MP MLNW_LOWER_HYPS th') THEN
    MLNW_LABELS_TAC ["-";"-";"-";"-";"dia";"-"]
     (MATCH_MP MLNW_LEVEL_FACTS th')) THEN
  USE_THEN "set" (MLNW_LABELS_TAC ["gtt";"sc";"";"res";"dm";"dh"] o
                  MATCH_MP MLNW_RING_TT) THEN
  USE_THEN "set33" (fun th ->
    LABEL_TAC "scr" (el 2 (CONJUNCTS(MATCH_MP MLREP_RING th)))) THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `n:num`; `Q:num->bool`; `N:num`] MLRPB_TW_SET_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `Tp:num->bool`; `Q:num->bool`; `sp:num->bool`]
    MLRPB_TW_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lsq" o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `integral_domain (a:P ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC PID_IMP_INTEGRAL_DOMAIN THEN
    UNDISCH_TAC `DVR (a:P ring)` THEN SIMP_TAC[DVR];
    ALL_TAC] THEN
  MP_TAC mlnw_extension_pn THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN mlnw_kx_pn (X_CHOOSE_THEN mlnw_xi_pn
   (X_CHOOSE_THEN mlnw_jx_pn (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "jxx"))))))) THEN
  SUBGOAL_THEN
   (mlnw_parse ("integral_domain " ^ mlnw_apn ^ " /\\ ring_char " ^
                mlnw_apn ^ " = 0"))
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED;
                 RING_CHAR_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mlnw_parse
     ("!t. t IN " ^ mlnw_gs ^ " ==> (x:" ^ mlnw_e ^ "->P) " ^
      mlnw_hopc "t" ^ " IN ring_carrier " ^ mlnw_apn ^ " /\\ " ^
      "(jx:P->" ^ mlnw_wpn_s ^ ") (x " ^ mlnw_hopc "t" ^ ") = (xi:" ^
      mlnw_e ^ "->" ^ mlnw_wpn_s ^ ") " ^ mlnw_hopc "t"))
  (LABEL_TAC "xin") THENL
   [X_GEN_TAC `t:num+int` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (mlnw_parse (mlnw_hopc "t" ^ " IN ring_carrier " ^ mlnw_tr))
    ASSUME_TAC THENL
     [MATCH_MP_TAC mlnw_generator_in_pn THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "gtt" MATCH_MP_TAC THEN
      UNDISCH_TAC (mlnw_parse ("(t:num+int) IN " ^ mlnw_gs)) THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MLREP_IN_GENS] THEN
      MLNW_USE_TAC "vq" (SPEC `qg:num`) [IN_UNION] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_GENERATED_INC THEN CONJ_TAC THENL
       [UNDISCH_TAC
         (mlnw_parse ("ring_homomorphism (" ^ mlnw_tr ^ ",(a:P ring)) (x:" ^
                      mlnw_e ^ "->P)")) THEN
        SIMP_TAC[ring_homomorphism];
        MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "jxx" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC mlnw_main_pn THEN
  ANTS_TAC THENL [USE_THEN "set" ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASSUME_TAC(INST_TYPE [mlnw_wpn,`:W`] mlnw_eigenclass_inst) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN USE_THEN "xin" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ1_TAC THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `e:int` THEN DISCH_TAC THEN USE_THEN "xin" MATCH_MP_TAC THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN DISJ2_TAC THEN DISJ1_TAC THEN
      EXISTS_TAC `e:int` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `d:int` THEN
      USE_THEN "dia" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
      SUBGOAL_THEN (mlnw_parse ("(d:int) IN " ^ mlnw_hq)) ASSUME_TAC THENL
       [USE_THEN "h1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `w:num` THEN DISCH_TAC THEN
        SUBGOAL_THEN `w divides cohcarrier_tw_level (N DIV p) Q`
        MP_TAC THENL
         [USE_THEN "v1l" MATCH_MP_TAC THEN
          UNDISCH_TAC `(w:num) IN Tp UNION Q` THEN
          REWRITE_TAC[IN_UNION; IN_DELETE] THEN
          ASM_CASES_TAC `w:num = p` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC
         `((d:int) == &1) (mod &(cohcarrier_tw_level (N DIV p) Q))` THEN
        REWRITE_TAC[num_divides] THEN CONV_TAC INTEGER_RULE;
        ALL_TAC] THEN
      USE_THEN "dh" (MP_TAC o SPEC `d:int`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GSYM trivial_group] THEN
      MATCH_MP_TAC(ISPECL
       [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
        `p:num`; `N DIV p`; `(Tp:num->bool) DELETE p`; `sp:num->bool`;
        `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`;
        `Q:num->bool`; `al:num->K`] ML_IAC_RA81_STEPC_F) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL
       [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
        `p:num`; `N DIV p`; `(Tp:num->bool) DELETE p`; `sp:num->bool`;
        `k:K ring`; `alg:R->K`; `thetabar:num+int->K`; `n:num`;
        `Q:num->bool`; `al:num->K`] ML_IAC_RA81_STEPC_QOLD) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL
       [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`; `r:R ring`;
        `p:num`; `N DIV p`; `(Tp:num->bool) DELETE p`; `sp:num->bool`;
        `k:K ring`; `alg:R->K`; `thetabar:num+int->K`]
       ML_IAC_RA81_STEPC_F0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `io:complex->P` THEN
  DISCH_THEN(MLNW_LABELS_TAC ["";"";"";"";"";"mdl";"ioh";"iov"]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN USE_THEN "lsq" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "mdl" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "ioh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN]) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:complex` THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_CASES_TAC `prime qg` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `qg divides M` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(qg:num = p)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(p divides M)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_UNION; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(qg:num) IN sp` THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MLNW_USE_TAC "lsq" (SPEC `qg:num`) [IN_UNION];
      USE_THEN "vl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_UNION]];
    USE_THEN "iov" MP_TAC THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface as it was.                                                  *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_newat_saved_interface;;
type_invention_error := ml_aut_newat_saved_tie;;
