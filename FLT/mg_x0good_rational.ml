(* ========================================================================= *)
(* THE CLASSES OF J_0(p) OF q-POWER ORDER, DIVISIBLE BY EVERY POWER OF q     *)
(* AMONG THE CLASSES FIXED BY INERTIA AT p, AND FIXED BY ALL AUTOMORPHISMS   *)
(* OF k: THEY ARE KILLED BY p^2 - 1.                                         *)
(*                                                                           *)
(* Let k be an algebraic closure of the rationals, (vp,mp) a valuation ring  *)
(* of k with its maximal ideal over the prime p, q a prime other than p.     *)
(* The semistable specialization of J_0(p) at (vp,mp) (X0NQ_SS_INST of       *)
(* FLT/mg_x0inst_ssfrob.ml at the level 1) gives, by the                     *)
(* theorem on the toric part of FLT/toricdichotomy.ml, that the square       *)
(* of a Frobenius element is the power p^2 on the classes of order prime to  *)
(* p that inertia fixes, with trivial component and trivial pair of classes  *)
(* of the residue curve. The file proves:                                    *)
(*  - X0GOOD_RATIONAL: a class of jzero_inertia_divisible k h p (vp,mp) q    *)
(*    that every automorphism of k fixes and a power of q kills is killed by *)
(*    p^2 - 1.                                                               *)
(* For it: its component is trivial, by a lemma on the group of components   *)
(* for ALL widths (section 1: no width need be positive); its pair of        *)
(* classes is trivial, since at the level 1 the classes of the residue curve *)
(* of order prime to p come from J_0(1), which is trivial (section 2).       *)
(* Numeral priority: num, pinned after the needs lines; the interface is     *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_x0good_rational_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0good_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_kummer_hecke.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cover_swap_unit.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_ssfrob.ml";;

let mg_x0good_rational_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE GROUP OF COMPONENTS FOR ALL WIDTHS.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A number lemma. Let q be prime and w > 0. An integer a with w | q^j a     *)
(* that is, for every i, congruent modulo q^i to a multiple of w is a        *)
(* multiple of w. By induction on w: if q does not divide w, cancel q^j; if  *)
(* w = q w1, then q | a (take i = 1), a = q a1, and w1, a1 satisfy the same. *)
(* ------------------------------------------------------------------------- *)

let INT_PRIME_POWER_DIVISIBLE_DIVIDES = prove
 (`!q. prime q
       ==> !w a j. ~(w = 0) /\ (&w:int) divides &q pow j * a /\
                   (!i. ?b x. &q pow i * b = a + &w * x)
                   ==> &w divides a`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC num_WF THEN
  X_GEN_TAC `w:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `j:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w0") (CONJUNCTS_THEN2
   (LABEL_TAC "dv") (LABEL_TAC "ex"))) THEN
  ASM_CASES_TAC `coprime(w:num,q)` THENL
   [MATCH_MP_TAC(INTEGER_RULE
     `!d:int. coprime(w,d) /\ w divides d * a ==> w divides a`) THEN
    EXISTS_TAC `(&q:int) pow j` THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_POW; GSYM num_coprime] THEN
      MATCH_MP_TAC COPRIME_EXP THEN ASM_REWRITE_TAC[];
      USE_THEN "dv" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:num) divides w` MP_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ_NONDIVISIBLE; COPRIME_SYM]; ALL_TAC] THEN
  REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(&q:int = &0) /\ ~(w1 = 0) /\ 1 < q` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_EQ] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    USE_THEN "w0" MP_TAC THEN REWRITE_TAC[MULT_EQ_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "ex" (MP_TAC o SPEC `1`) THEN
  REWRITE_TAC[INT_POW_1; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int` (X_CHOOSE_THEN `x:int` MP_TAC)) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `a:int = &q * (b - &w1 * x)` SUBST_ALL_TAC THENL
     [MP_TAC th THEN CONV_TAC INT_RING; ALL_TAC]) THEN
  USE_THEN "ih" (MP_TAC o SPEC `w1:num`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `1 * w1 < q * w1 ==> w1 < q * w1`) THEN
    ASM_REWRITE_TAC[LT_MULT_RCANCEL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`b - &w1 * x:int`; `j:num`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "dv" MP_TAC THEN
      REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:int` THEN
      UNDISCH_TAC `~(&q:int = &0)` THEN
      SPEC_TAC(`(&q:int) pow j`,`qj:int`) THEN GEN_TAC THEN
      CONV_TAC INT_RING;
      X_GEN_TAC `i:num` THEN USE_THEN "ex" (MP_TAC o SPEC `SUC i`) THEN
      REWRITE_TAC[INT_POW; GSYM INT_OF_NUM_MUL] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b2:int` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x2:int` THEN
      UNDISCH_TAC `~(&q:int = &0)` THEN
      SPEC_TAC(`(&q:int) pow i`,`qi:int`) THEN GEN_TAC THEN
      CONV_TAC INT_RING];
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The group of components character_component_group E w of a finite set E   *)
(* with ANY widths w: an element of q-power order, q prime, that is a        *)
(* q^i-th power for every i is the identity. If all widths are positive      *)
(* the group is finite (FINITE_CHARACTER_COMPONENT_GROUP of                  *)
(* FLT/ribbon.ml). If w e0 = 0: let ph be a functional of the class,         *)
(* u e = [e] - [e0]; the two assumptions say q^j ph(u e) = w e * x0 e and,   *)
(* for every i,                                                              *)
(* q^i ps(u e) = ph(u e) + w e * z e; so w e divides ph(u e)                 *)
(* (INT_PRIME_POWER_DIVISIBLE_DIVIDES; ph(u e) = 0 if w e = 0), say          *)
(* ph(u e) = w e * b e, and ph is the Gram functional of the vector          *)
(* b - (sum of b) [e0] (CHARACTER_LATTICE_DUAL_AS_DOT; the width at e0 is    *)
(* 0).                                                                       *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_COMPONENT_GROUP_PRIME_POWER_DIVISIBLE_EQ_ID = prove
 (`!(E:K->bool) (w:K->num) q z.
        FINITE E /\ prime q /\
        z IN group_carrier(FST(character_component_group E w)) /\
        (?j. group_pow (FST(character_component_group E w)) z (q EXP j) =
             group_id(FST(character_component_group E w))) /\
        (!i. ?y. y IN group_carrier(FST(character_component_group E w)) /\
                 group_pow (FST(character_component_group E w)) y (q EXP i) =
                 z)
        ==> z = group_id(FST(character_component_group E w))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fin pq zc tor dv" THEN
  ASM_CASES_TAC `!e:K. e IN E ==> 0 < w e` THENL
   [MATCH_MP_TAC GROUP_FINITE_PRIME_POWER_DIVISIBLE_EQ_ID THEN
    EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[FINITE_CHARACTER_COMPONENT_GROUP];
    ALL_TAC] THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE
   [NOT_FORALL_THM; NOT_IMP; ARITH_RULE `~(0 < n) <=> n = 0`]) THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:K`
   (CONJUNCTS_THEN2 (LABEL_TAC "e0") (LABEL_TAC "w0"))) THEN
  MP_TAC(ISPECL [`E:K->bool`; `w:K->num`]
    CHARACTER_COMPONENT_PROJ_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "sur")) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(character_component_group (E:K->bool) w))
        ==> ?ps. ps IN group_carrier(FST(dual_module integer_ring
                    (submodule_generated integer_ring
                       (free_module integer_ring E) (character_lattice E)))) /\
                 y = character_component_proj E w ps`
  (LABEL_TAC "lift") THENL
   [USE_THEN "sur" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "lift" (fun th -> USE_THEN "zc" (fun zc ->
    X_CHOOSE_THEN `ph:(K->int)->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "phd") SUBST_ALL_TAC) (MATCH_MP th zc))) THEN
  (* the torsion: q^j ph is a Gram functional *)
  SUBGOAL_THEN
   `?j x0. x0 IN character_lattice (E:K->bool) /\
           !c. c IN character_lattice E
               ==> &(q EXP j) * (ph:(K->int)->int) c =
                   width_pairing E w x0 c`
  (X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `x0:K->int`
    (CONJUNCTS_THEN2 (LABEL_TAC "x0c") (LABEL_TAC "tj")))) THENL
   [USE_THEN "tor" (X_CHOOSE_THEN `j:num` MP_TAC) THEN
    USE_THEN "hom" (fun th -> USE_THEN "phd" (fun pd ->
      REWRITE_TAC[GSYM(MATCH_MP
        (MATCH_MP GROUP_HOMOMORPHISM_POW th) pd)])) THEN
    W(fun (asl,gw) ->
      MP_TAC(ISPECL [`E:K->bool`; `w:K->num`; rand(lhand(lhand gw))]
        CHARACTER_COMPONENT_PROJ_EQ_ID)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:K->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "x0e"))) THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `x0:K->int`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `c:K->int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`E:K->bool`; `ph:(K->int)->int`; `q EXP j`; `c:K->int`]
      CHARACTER_LATTICE_DUAL_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "x0e" SUBST1_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED];
    ALL_TAC] THEN
  (* the divisibility: for every i a functional ps with q^i ps = ph + Gram *)
  SUBGOAL_THEN
   `!i. ?ps zi. zi IN character_lattice (E:K->bool) /\
                !c. c IN character_lattice E
                    ==> &(q EXP i) * (ps:(K->int)->int) c =
                        (ph:(K->int)->int) c + width_pairing E w zi c`
  (LABEL_TAC "di") THENL
   [X_GEN_TAC `i:num` THEN
    USE_THEN "dv" (X_CHOOSE_THEN `y:((K->int)->int)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "yc") MP_TAC) o SPEC `i:num`) THEN
    USE_THEN "lift" (fun th -> USE_THEN "yc" (fun yc ->
      X_CHOOSE_THEN `ps:(K->int)->int`
       (CONJUNCTS_THEN2 (LABEL_TAC "psd") SUBST_ALL_TAC)
       (MATCH_MP th yc))) THEN
    USE_THEN "hom" (fun th -> USE_THEN "psd" (fun pd ->
      REWRITE_TAC[GSYM(MATCH_MP
        (MATCH_MP GROUP_HOMOMORPHISM_POW th) pd)])) THEN
    W(fun (asl,gw) ->
      MP_TAC(ISPECL [`E:K->bool`; `w:K->num`; rand(lhand(lhand gw));
                     `ph:(K->int)->int`] CHARACTER_COMPONENT_PROJ_EQ)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `zi:K->int`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ze"))) THEN
    MAP_EVERY EXISTS_TAC [`ps:(K->int)->int`; `zi:K->int`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:K->int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`E:K->bool`; `ps:(K->int)->int`; `q EXP i`; `c:K->int`]
      CHARACTER_LATTICE_DUAL_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ze" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the vectors u e = [e] - [e0] and the Gram form at them *)
  SUBGOAL_THEN
   `!e:K. e IN E
          ==> RESTRICTION E (\t. (if t = e then &1 else &0) -
                                 (if t = e0 then &1 else &0))
              IN character_lattice E`
  (LABEL_TAC "uc") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_IN_CHARACTER_LATTICE; ISUM_SUB; ISUM_DELTA;
                 INT_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:K->int) e.
        e IN E
        ==> width_pairing E w x
              (RESTRICTION E (\t. (if t = e then &1 else &0) -
                                  (if t = e0 then &1 else &0))) =
            &(w e) * x e`
  (LABEL_TAC "ue") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[width_pairing] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `isum E (\t:K. (if t = e then &(w e) * (x:K->int) e else &0) -
                    (if t = e0 then &(w e0) * x e0 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `t:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
      ASM_CASES_TAC `t:K = e` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `t:K = e0` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `e:K = e0` THEN ASM_REWRITE_TAC[] THEN
      INT_ARITH_TAC;
      ASM_SIMP_TAC[ISUM_SUB; ISUM_DELTA] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  (* w e divides ph(u e) *)
  SUBGOAL_THEN
   `!e:K. e IN E
          ==> ?b. (ph:(K->int)->int)
                   (RESTRICTION E (\t. (if t = e then &1 else &0) -
                                       (if t = e0 then &1 else &0))) =
                  &(w e) * b`
  MP_TAC THENL
   [X_GEN_TAC `e:K` THEN DISCH_TAC THEN REWRITE_TAC[GSYM int_divides] THEN
    USE_THEN "uc" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `(e:K) IN E`))) THEN
    USE_THEN "tj" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    USE_THEN "ue" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(e:K) IN E`)]) THEN
    DISCH_THEN(LABEL_TAC "te") THEN
    ASM_CASES_TAC `(w:K->num) e = 0` THENL
     [REMOVE_THEN "te" MP_TAC THEN
      ASM_REWRITE_TAC[INT_MUL_LZERO; INT_ENTIRE; INT_OF_NUM_EQ; EXP_EQ_0] THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_DIVIDES_REFL];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP INT_PRIME_POWER_DIVISIBLE_DIVIDES) THEN
    DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[INT_OF_NUM_POW] THEN CONJ_TAC THENL
     [REWRITE_TAC[int_divides] THEN EXISTS_TAC `(x0:K->int) e` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN
      USE_THEN "di" (X_CHOOSE_THEN `ps:(K->int)->int`
       (X_CHOOSE_THEN `zi:K->int` (MP_TAC o CONJUNCT2)) o SPEC `i:num`) THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th o
        check (fun a -> free_in `character_lattice (E:K->bool)` (concl a) &&
                        is_comb(concl a) && not(is_forall(concl a))))) THEN
      USE_THEN "ue" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(e:K) IN E`)]) THEN
      DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`(ps:(K->int)->int)
          (RESTRICTION E (\t:K. (if t = e then &1 else &0) -
                                (if t = e0 then &1 else &0)))`;
        `(zi:K->int) e`] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_POW]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:K->int` (LABEL_TAC "bb")) THEN
  (* ph is the Gram functional of b - (sum of b) [e0] *)
  MP_TAC(ISPECL [`E:K->bool`; `w:K->num`; `ph:(K->int)->int`]
    CHARACTER_COMPONENT_PROJ_EQ_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC
   `RESTRICTION E (\e:K. b e - (if e = e0 then isum E b else &0))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION_IN_CHARACTER_LATTICE; ISUM_SUB; ISUM_DELTA;
                 ETA_AX; INT_SUB_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`E:K->bool`; `ph:(K->int)->int`;
    `\y. width_pairing (E:K->bool) w
          (RESTRICTION E (\e:K. b e - (if e = e0 then isum E b else &0))) y`]
   CHARACTER_LATTICE_DUAL_EQ_RESTRICTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `c:K->int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`E:K->bool`; `e0:K`; `ph:(K->int)->int`]
    CHARACTER_LATTICE_DUAL_AS_DOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  REWRITE_TAC[width_pairing] THEN MATCH_MP_TAC ISUM_EQ THEN
  X_GEN_TAC `s:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "bb" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(s:K) IN E`)]) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
  ASM_CASES_TAC `s:K = e0` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* 2. THE CURVE OF LEVEL 1 OVER k: GENUS 0, TRIVIAL JACOBIAN.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The function field of level 1 over a field k with a homomorphism of the   *)
(* rationals into it is the field x0_function_field k 1 generated by the     *)
(* constants and j (X0_FUNCTION_FIELD_FULL_BASE_CHANGE of FLT/               *)
(* modcurve_x0.ml, X0_FULL_ONE of FLT/modcurve_curve.ml,                     *)
(* X0_FUNCTION_FIELD_ONE of FLT/modcurve_jqcoeff.ml), so its genus is 0      *)
(* (X0_FUNCTION_FIELD_ONE_GENUS_ZERO of FLT/mf_genusdim.ml); over an         *)
(* algebraically closed k its group of classes of degree 0 is trivial        *)
(* (CURVE_PIC0_TRIVIAL_GENUS_ZERO of FLT/curvepic0.ml: the Jacobian of       *)
(* a curve of genus 0).                                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNCTION_FIELD_BAR_ONE = prove
 (`!(k:A ring) (h:real->A).
        field k /\ ring_homomorphism (rational_field,k) h
        ==> modular_function_field_bar k h 1 = x0_function_field k 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_function_field_bar] THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
               X0_FULL_ONE; X0_FUNCTION_FIELD_ONE] THEN
  AP_TERM_TAC THEN SET_TAC[]);;

let MODULAR_FUNCTION_FIELD_BAR_ONE_GENUS_ZERO = prove
 (`!(k:A ring) (h:real->A).
        field k /\ ring_homomorphism (rational_field,k) h
        ==> curve_genus (k,modular_function_field_bar k h 1)
                        (laurent_const k) = 0`,
  SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_ONE;
           X0_FUNCTION_FIELD_ONE_GENUS_ZERO]);;

let JZERO_ONE_TRIVIAL = prove
 (`!(k:A ring) (h:real->A).
        algebraically_closed_field k /\
        ring_homomorphism (rational_field,k) h
        ==> trivial_group (jzero k h 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[jzero] THEN MATCH_MP_TAC CURVE_PIC0_TRIVIAL_GENUS_ZERO THEN
  ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_ONE_GENUS_ZERO;
               MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `1`]
    MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->A)#((1->num)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
    SIMP_TAC[];
    MATCH_MP_TAC CURVE_OVER_TRANSCENDENTAL_PERFECT THEN
    EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
    ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
                 ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT]]);;

(* ========================================================================= *)
(* 3. THE STATEMENT.                                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let x be as in the statement. The semistable specialization at (vp,mp)    *)
(* and the level 1 has a component map comp and a specialization sp on the   *)
(* classes fixed by inertia; by EXISTS_TORIC_DICHOTOMY_DATA_OF_JZERO_        *)
(* SEMISTABLE_SPECIALIZATION (FLT/toricdichotomy.ml, used as in              *)
(* MG_TORIC of FLT/mg_g8_close.ml) the square of a Frobenius                 *)
(* element fb is the power p^2 on the set Tor of the classes of order prime  *)
(* to p, fixed by inertia, with comp = 1 and trivial pair of classes of the  *)
(* residue curve. x lies in Tor: comp x = 1 by the lemma of section 1 (comp  *)
(* x has q-power order and is a q^i-th power for every i); the pair of sp x  *)
(* is killed by q^j, and a class of the residue curve killed by q^j is the   *)
(* image of a class of J_0(1), which is trivial. As fb fixes x:              *)
(* x = x^(p^2).                                                              *)
(* ------------------------------------------------------------------------- *)

let X0GOOD_RATIONAL = prove
 (`!(k:A ring) (h:real->A) p q vp mp x j.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vp,mp) p /\
    x IN jzero_inertia_divisible k h p (vp,mp) q /\
    x IN jzero_rational_classes k h p /\
    group_pow (jzero k h p) x (q EXP j) = group_id (jzero k h p)
    ==> group_pow (jzero k h p) x (p EXP 2 - 1) = group_id (jzero k h p)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[jzero_inertia_divisible; jzero_rational_classes;
              IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["ac"; "ch"; "gal"; "hh"; "pp"; "pq"; "qp"; "qd"; "vl"; "xc";
           "dv"; "xc2"; "rat"; "tor"] (CONJUNCTS th))) THEN
  USE_THEN "ac" (ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  USE_THEN "gal" (ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  (* the specialization at the level 1 *)
  MP_TAC(ISPEC `k:A ring` X0NQ_SS_INST) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`h:real->A`; `1`; `p:num`; `vp:A->bool`; `mp:A->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[qbar_setting; ARITH_EQ; DIVIDES_ONE] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (fun th ->
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fe"; "pd"; "mep"; "ss"] (CONJUNCTS th)))) THEN
  USE_THEN "ss" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [jzero_semistable_specialization]
                         th) in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
     ["gsf",0; "gsp",1; "chom",7; "shom",11; "nhom",18; "nsur",21]) THEN
  (* a Frobenius element; the action of the automorphisms of k *)
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `vp:A->bool`; `mp:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fb:A->A` (LABEL_TAC "fr")) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`] X0GOOD_JZERO_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab") (CONJUNCTS_THEN2
   STRIP_ASSUME_TAC (LABEL_TAC "ahom"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    JZERO_GALOIS_HECKE_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 2 cs) THEN ASSUME_TAC(el 6 cs)) THEN
  (* the antecedents of the theorem on the toric part *)
  SUBGOAL_THEN
   `!f t.
       is_frobenius_at (subfield_generated (k:A ring) {},k) I (vp,mp) p f /\
       t IN group_carrier
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k vp) mp)
       ==> group_mul (galois_group (subfield_generated k {},k) I)
             (group_inv (galois_group (subfield_generated k {},k) I) f)
             (group_mul (galois_group (subfield_generated k {},k) I) t f) IN
           group_carrier
             (inertia_group (subfield_generated k {},k) I
                (subring_generated k vp) mp)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MG_FROBENIUS_NORMALIZES_INERTIA THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {l | prime l /\ l divides 1 * p}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{l | l divides 1 * p}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; MULT_EQ_0; ARITH_EQ; PRIME_IMP_NZ] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (inertia_group (subfield_generated (k:A ring) {},k) I
        (subring_generated k vp) mp) SUBSET
    group_carrier (galois_group (subfield_generated k {},k) I)`
  (LABEL_TAC "igs") THENL
   [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. is_frobenius_at (subfield_generated (k:A ring) {},k) I (vp,mp) p f
        ==> f IN group_carrier
                  (galois_group (subfield_generated k {},k) I)`
  (LABEL_TAC "frg") THENL
   [REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ss" (fun th ->
    MP_TAC(PART_MATCH (fun t -> last(conjuncts(lhand t)))
     (ISPECL
       [`galois_group (subfield_generated (k:A ring) {},k) I`;
        `group_carrier
          (inertia_group (subfield_generated (k:A ring) {},k) I
             (subring_generated k vp) mp)`;
        `is_frobenius_at (subfield_generated (k:A ring) {},k) I (vp,mp) p`;
        `mg_jzero_act (k:A ring)`; `fb:A->A`; `1`; `p:num`;
        `{l | prime l /\ l divides 1 * p}`;
        `jzero (k:A ring) (h:real->A) p`;
        `hecke_module_bar (k:A ring) (h:real->A) p`;
        `jzero (k:A ring) (h:real->A) 1`;
        `hecke_module_bar (k:A ring) (h:real->A) 1`]
       (INST_TYPE [`:R`,`:A`]
         EXISTS_TORIC_DICHOTOMY_DATA_OF_JZERO_SEMISTABLE_SPECIALIZATION))
     (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_ELIM_THM; MODULE_HECKE_MODULE_BAR; ARITH_EQ];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Tor:mg_jzero_class->bool` (fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "tiff" (el 1 cs) THEN
    LABEL_TAC "fsq" (GEN_REWRITE_RULE I [toric_frobenius_sq] (el 2 cs)))) THEN
  (* the classes fixed by inertia: a subgroup; comp and sp on it *)
  SUBGOAL_THEN
   `smul_invariants
      (group_carrier
        (inertia_group (subfield_generated (k:A ring) {},k) I
           (subring_generated k vp) mp))
      (jzero k (h:real->A) p) (mg_jzero_act k) subgroup_of jzero k h p`
  (LABEL_TAC "isub") THENL
   [REWRITE_TAC[smul_invariants] THEN
    MP_TAC(ISPECL
     [`jzero (k:A ring) (h:real->A) p`; `mg_jzero_act (k:A ring)`;
      `group_carrier
        (inertia_group (subfield_generated (k:A ring) {},k) I
           (subring_generated k vp) mp)`] GROUP_FIXED_SUBGROUP) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN USE_THEN "ahom" MATCH_MP_TAC THEN
    USE_THEN "igs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (hl,l1,l2,l3) ->
    USE_THEN hl (fun th ->
      let ch = GEN_REWRITE_RULE I [group_homomorphism] th in
      MP_TAC(CONJ (CONJUNCT1 ch)
              (CONJ (MATCH_MP GROUP_HOMOMORPHISM_POW th)
                    (CONJUNCT1(CONJUNCT2 ch))))) THEN
    USE_THEN "isub" (fun th ->
      REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED;
                SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC l1)
     (CONJUNCTS_THEN2 (LABEL_TAC l2) (LABEL_TAC l3))))
   ["chom","cin","cpow","cid"; "shom","sin","spow","sid"] THEN
  SUBGOAL_THEN
   `(x:mg_jzero_class) IN
    smul_invariants
      (group_carrier
        (inertia_group (subfield_generated (k:A ring) {},k) I
           (subring_generated k vp) mp))
      (jzero k (h:real->A) p) (mg_jzero_act k)`
  (LABEL_TAC "xinv") THENL
   [REWRITE_TAC[smul_invariants; IN_ELIM_THM] THEN
    USE_THEN "xc" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `a:A->A` THEN DISCH_TAC THEN USE_THEN "rat" MATCH_MP_TAC THEN
    USE_THEN "igs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `0 < q EXP j /\ ~(p divides q EXP j)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_LT_0; PRIME_IMP_NZ] THEN
    ASM_SMT_TAC[PRIME_DIVEXP; prime; PRIME_1];
    ALL_TAC] THEN
  (* a class of the residue curve killed by q^j is trivial *)
  SUBGOAL_THEN
   `!c. c IN group_carrier
              (curve_pic0
                (kr:(((1->num)->A->bool)#((1->num)->A->bool)->bool)ring,
                 lf:(((1->num)->A->bool)#((1->num)->A->bool)->bool)ring)
                hr) /\
        group_pow (curve_pic0 (kr,lf) hr) c (q EXP j) =
        group_id (curve_pic0 (kr,lf) hr)
        ==> c = group_id (curve_pic0 (kr,lf) hr)`
  (LABEL_TAC "ctriv") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "nsur" (MP_TAC o SPEC
     `c:((((1->num)->A->bool)#((1->num)->A->bool)->bool)->bool)frag->bool`)
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[prime_to_torsion] THEN EXISTS_TAC `q EXP j` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:mg_jzero_class`
     (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM o CONJUNCT2))) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`] JZERO_ONE_TRIVIAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "nhom" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]);
    ALL_TAC] THEN
  (* x lies in Tor *)
  SUBGOAL_THEN `(x:mg_jzero_class) IN Tor` (LABEL_TAC "xt") THENL
   [USE_THEN "tiff" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [USE_THEN "xc" ACCEPT_TAC;
      REWRITE_TAC[prime_to_torsion] THEN EXISTS_TAC `q EXP j` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "xinv" ACCEPT_TAC;
      MATCH_MP_TAC CHARACTER_COMPONENT_GROUP_PRIME_POWER_DIVISIBLE_EQ_ID THEN
      EXISTS_TAC `q:num` THEN REPEAT CONJ_TAC THENL
       [USE_THEN "gsf" ACCEPT_TAC;
        USE_THEN "pq" ACCEPT_TAC;
        USE_THEN "cin" MATCH_MP_TAC THEN USE_THEN "xinv" ACCEPT_TAC;
        EXISTS_TAC `j:num` THEN
        USE_THEN "cpow" (fun th -> USE_THEN "xinv" (fun xi ->
          REWRITE_TAC[GSYM(MATCH_MP th xi)])) THEN
        USE_THEN "tor" SUBST1_TAC THEN USE_THEN "cid" ACCEPT_TAC;
        X_GEN_TAC `i:num` THEN
        USE_THEN "dv" (X_CHOOSE_THEN `y:mg_jzero_class`
         (CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2
           (LABEL_TAC "yf") (LABEL_TAC "yx"))) o SPEC `i:num`) THEN
        SUBGOAL_THEN
         `(y:mg_jzero_class) IN
          smul_invariants
            (group_carrier
              (inertia_group (subfield_generated (k:A ring) {},k) I
                 (subring_generated k vp) mp))
            (jzero k (h:real->A) p) (mg_jzero_act k)`
        (LABEL_TAC "yinv") THENL
         [REWRITE_TAC[smul_invariants; IN_ELIM_THM] THEN
          USE_THEN "yc" (fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "yf" ACCEPT_TAC;
          ALL_TAC] THEN
        W(fun gl -> EXISTS_TAC
           (mk_comb(hd(cv1_args gl ["comp"]),hd(cv1_args gl ["y"])))) THEN
        CONJ_TAC THENL
         [USE_THEN "cin" MATCH_MP_TAC THEN USE_THEN "yinv" ACCEPT_TAC;
          USE_THEN "cpow" (fun th -> USE_THEN "yinv" (fun yi ->
            REWRITE_TAC[GSYM(MATCH_MP th yi)])) THEN
          USE_THEN "yx" (fun th -> REWRITE_TAC[th])]];
      W(fun gl ->
        MP_TAC(ISPECL
         (cv1_args gl ["kr"; "lf"; "hr"; "gs"] @
          [`q EXP j`;
           mk_comb(hd(cv1_args gl ["sp"]),hd(cv1_args gl ["x"]))])
         CURVE_GLUED_TO_PIC0_PAIR_TORSION)) THEN
      ANTS_TAC THENL
       [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
         ["fe"; "pd"; "gsf"; "gsp"] THEN
        CONJ_TAC THENL
         [USE_THEN "sin" MATCH_MP_TAC THEN USE_THEN "xinv" ACCEPT_TAC;
          USE_THEN "spow" (fun th -> USE_THEN "xinv" (fun xi ->
            REWRITE_TAC[GSYM(MATCH_MP th xi)])) THEN
          USE_THEN "tor" SUBST1_TAC THEN USE_THEN "sid" ACCEPT_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[PROD_GROUP] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP (prove
       (`!(s:A->bool) (t:B->bool) z.
            z IN s CROSS t
            ==> !a b. (!x. x IN s ==> x = a) /\ (!y. y IN t ==> y = b)
                      ==> z = (a,b)`,
        REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
        MESON_TAC[]))) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THEN
      USE_THEN "ctriv" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the square of the Frobenius element *)
  USE_THEN "fsq" (MP_TAC o SPEC `x:mg_jzero_class`) THEN
  ANTS_TAC THENL [USE_THEN "xt" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `mg_jzero_act (k:A ring) fb (x:mg_jzero_class) = x`
  (fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "rat" MATCH_MP_TAC THEN USE_THEN "frg" MATCH_MP_TAC THEN
    USE_THEN "fr" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p EXP 2 = (p EXP 2 - 1) + 1`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th]) THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n = (n - 1) + 1`) THEN
    ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[GROUP_LID_EQ; GROUP_POW]);;

the_interface := mg_x0good_rational_saved_interface;;
type_invention_error := mg_x0good_rational_saved_tie;;
