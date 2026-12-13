(* ========================================================================= *)
(* The Galois representation of an eigenform of weight 2 on Gamma_1(M) with  *)
(* character.                                                                *)
(*                                                                           *)
(* Let o1 be a complete discrete valuation ring of characteristic 0 with     *)
(* finite residue field in which the prime lp is not a unit, f an eigenform  *)
(* of weight 2 on Gamma_1(M) with character chi, and b l, e l elements of a  *)
(* ring s, mapped to o1 by ph, that an injective homomorphism toC of s into  *)
(* the complex numbers sends to the eigenvalues a_l(f) and to chi l at the   *)
(* primes l outside M and a finite set S that holds lp. The file proves, for *)
(* all k, h, o1, s: there are a finite extension o2 of o1, again a complete  *)
(* discrete valuation ring with finite residue field, on the type of         *)
(* sequences in the type of o1, and a representation r of the Galois group   *)
(* in GL_2(o2), adic, unramified outside M lp, with the characteristic       *)
(* polynomial X^2 - b_l X + e_l l at the Frobenius elements at the primes l  *)
(* outside M and S.                                                          *)
(*                                                                           *)
(* The proof: Z_p maps into o1, injectively, and Q_p into the fraction field *)
(* K0 of o1; in an algebraic closure Om of K0, taken on the type of          *)
(* sequences in o1, the eigenform gives a homomorphism lam of the rational   *)
(* Hecke algebra hk of J_1(M) with lam (T_l) e_l = b_l and lam <l> e_l = 1   *)
(* (the point of an eigenform: FLT/mg_top_character.ml); hk is finite        *)
(* over Q_p (RATIONAL_HECKE_ALGEBRA_ONE_FINITE), so K0 and lam (hk) generate *)
(* a finite extension L' of K0; o2 is the integral closure of o1 in L'       *)
(* (COMPLETE_DVR_INTEGRAL_CLOSURE_SEPARABLE), and r is the representation of *)
(* the point lam over o2 (FLT/mg_top_rep.ml) at d = e_l and a =              *)
(* e_l^-1 b_l: e_l is a unit of o1, because chi l is a root of unity.        *)
(*                                                                           *)
(* No new definitions. The file reads its own text under prioritize_num with *)
(* type_invention_error on, and restores the interface and the flag at the   *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let mg_top_g1_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_top_rep.ml";;
type_invention_error := false;;
needs "FLT/mg_tatemodule_operators.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_top_tatefg.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/adicresidue.ml";;
type_invention_error := false;;
needs "FLT/dvrclosure.ml";;
type_invention_error := false;;
needs "FLT/integralextend.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/fielddegree.ml";;

let mg_top_g1_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The rational Hecke algebra of a module over hecke_alg_one whose rational  *)
(* Tate module is finitely generated is finite over Q_p                      *)
(* (RATIONAL_TATE_MODULE_OPERATOR_ALGEBRA_FINITE at hecke_alg_one).          *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_ALGEBRA_ONE_FINITE = prove
 (`!(G:A group) p (e:(((num+num)->num)->int)->A->A).
        prime p /\ module hecke_alg_one (G,e) /\
        finitely_generated_module (padic_number_field p)
          (rational_tate_module G p)
        ==> finite_algebra
             (padic_number_field p,rational_hecke_algebra_one G p e)
             (\c. RESTRICTION
                   (group_carrier(FST(rational_tate_module G p)))
                   (SND(rational_tate_module G p) c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rational_hecke_rep_one (e:(((num+num)->num)->int)->A->A) =
    (\t y n. e t (y n))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; rational_hecke_rep_one]; ALL_TAC] THEN
  ASM_REWRITE_TAC[rational_hecke_algebra_one] THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_OPERATOR_ALGEBRA_FINITE THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The representation of an eigenform.                                       *)
(* ========================================================================= *)

let JONE_EIGENFORM_GALOIS_REP =
  let lemma = prove
   (`!(f:C ring) x y s z.
          integral_domain f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
          s IN ring_carrier f /\ z IN ring_carrier f /\
          ring_mul f x y = ring_1 f /\ ring_mul f x s = z
          ==> s = ring_mul f y z`,
    REPEAT STRIP_TAC THEN MG_E_DOMAIN_TAC) in
  prove
 (`!(k:B ring) (h:real->B) (o1:R ring) (s:A ring) (M:num) (chi:num->complex)
   (f:complex->complex) (lp:num) (S:num->bool) (toC:A->complex) (phi:A->R)
   (b:num->A) (e:num->A).
    algebraically_closed_field k /\ algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ dirichlet_character M chi /\ gamma1_eigenform_with M 2 chi f /\
    prime lp /\ FINITE S /\ lp IN S /\
    DVR o1 /\ ring_char o1 = 0 /\
    (!j. maximal_ideal o1 j
         ==> adically_complete o1 j /\
             FINITE(ring_carrier(quotient_ring o1 j))) /\
    ~(ring_unit o1 (ring_of_num o1 lp)) /\
    ring_homomorphism(s,complex_ring) toC /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
           ==> x = y) /\
    ring_homomorphism(s,o1) phi /\
    (!n. b n IN ring_carrier s /\ e n IN ring_carrier s) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN S)
         ==> toC (b l) = qcoefficient (&1) f l /\ toC (e l) = chi l)
    ==> ?(o2:(num->R) ring) i.
          DVR o2 /\ ring_char o2 = 0 /\
          (!j. maximal_ideal o2 j
               ==> adically_complete o2 j /\
                   FINITE(ring_carrier(quotient_ring o2 j))) /\
          finite_algebra (o1,o2) i /\
          (!x. x IN ring_carrier o1 /\ ring_unit o2 (i x)
               ==> ring_unit o1 x) /\
          (!x y. x IN ring_carrier o1 /\ y IN ring_carrier o1 /\ i x = i y
                 ==> x = y) /\
          ?r:(B->B)->(num->R)^2^2.
            (!j. maximal_ideal o2 j
                 ==> galois_rep_adic (rational_field,k) h o2 j r) /\
            (!l v m sg.
               prime l /\ ~(l divides M) /\ ~(l IN S) /\
               valuation_lies_over k (v,m) l /\
               is_frobenius_at (rational_field,k) h (v,m) l sg
               ==> ring_matrix_charpoly o2 (r sg) =
                   poly_add o2
                    (poly_sub o2 (poly_pow o2 (poly_var o2 one) 2)
                      (poly_mul o2 (poly_const o2 (i (phi (b l))))
                        (poly_var o2 one)))
                    (poly_const o2
                      (i (ring_mul o1 (phi (e l)) (ring_of_num o1 l))))) /\
            (!l. prime l /\ ~(l divides M) /\ ~(l = lp)
                 ==> galois_rep_unramified_at (rational_field,k) h
                       (general_linear_group o2) r l)`,
  let jz = "(jone k h M)" in
  let vms = "(rational_tate_module " ^ jz ^ " lp)" in
  let hks =
    "(rational_hecke_algebra_one " ^ jz ^ " lp (hecke_module_one_bar k h M))"
  and scs =
    "(\\c. RESTRICTION (group_carrier(FST" ^ vms ^ ")) (SND" ^ vms ^ " c))" in
  MAP_EVERY X_GEN_TAC
   [`k:B ring`; `h:real->B`; `o1:R ring`; `s:A ring`] THEN
  MAP_EVERY X_GEN_TAC
   [`M:num`; `chi:num->complex`; `f:complex->complex`; `lp:num`;
    `S:num->bool`; `toC:A->complex`; `ph:A->R`; `b:num->A`; `e:num->A`] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "compl" (el 10 (CONJUNCTS th)) THEN
    LABEL_TAC "toCinj" (el 13 (CONJUNCTS th)) THEN
    LABEL_TAC "vals" (el 16 (CONJUNCTS th))) THEN
  mg_top_rep_setting_tac THEN
  SUBGOAL_THEN `integral_domain (o1:R ring) /\ local_ring o1`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (o1:R ring)` THEN
    SIMP_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j:R->bool. maximal_ideal o1 j`
   (X_CHOOSE_TAC `j:R->bool`) THENL
   [UNDISCH_TAC `local_ring (o1:R ring)` THEN
    SIMP_TAC[local_ring; EXISTS_UNIQUE_THM];
    ALL_TAC] THEN
  USE_THEN "compl" (MP_TAC o SPEC `j:R->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `ring_of_num (o1:R ring) lp IN j` ASSUME_TAC THENL
   [UNDISCH_TAC `maximal_ideal (o1:R ring) j` THEN
    ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lp:num`; `o1:R ring`; `j:R->bool`]
    PADIC_INTEGER_RING_HOMOMORPHISM_EXISTS_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `ia:(num->int->bool)->R`) THEN
  MP_TAC(ISPECL [`lp:num`; `o1:R ring`; `ia:(num->int->bool)->R`]
    PADIC_INTEGER_RING_HOMOMORPHISM_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `o1:R ring` FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_REWRITE_TAC[] THEN
  MG_TP_ABBREV_TAC "kf = fraction_ring o1" THEN
  MG_TP_ABBREV_TAC "ef = ring_fractionate o1 {x | ring_regular o1 x}" THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  (fun gl -> MP_TAC(ISPEC (mg_tp_term gl "kf")
     (INST_TYPE [`:num->R`,`:B`] ALGEBRAIC_CLOSURE_EXISTS)) gl) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC INFINITE_UNIV_NUM_FUNSPACE THEN
      MAP_EVERY EXISTS_TAC [`ring_1 (o1:R ring)`; `ring_0 (o1:R ring)`] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_NONTRIVIAL];
      MATCH_MP_TAC FIELD_OF_FRACTIONS_CARD_LE_UNIV_NUM_FUNSPACE THEN
      MAP_EVERY MG_TP_EXISTS_TAC ["o1"; "ef"] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MG_TP_CHOOSE_NAMED ["om"; "fo"] STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `lp:num` PADIC_NUMBER_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  (fun gl -> MP_TAC(ISPECL
    [`padic_integer_ring lp`; `padic_number_field lp`;
     `padic_integer_inclusion lp`; mg_tp_term gl "kf";
     mg_tp_term gl "ef o ia"]
    FRACTION_FIELD_MAP) gl) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `o1:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_TP_ABBREV_TAC
   ("jl = fraction_field_map (padic_integer_ring lp,padic_number_field lp)" ^
    " (padic_integer_inclusion lp) kf (ef o ia)") THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jli")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MG_TP_SUBGOAL_THEN "ring_homomorphism (padic_number_field lp,om) (fo o jl)"
   ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN MG_TP_EXISTS_TAC "kf" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN "ring_monomorphism (o1,om) (fo o ef)" MP_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN MG_TP_EXISTS_TAC "kf" THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_TP_ABBREV_TAC "ha = fo o ef" THEN DISCH_TAC THEN
  MG_TP_SUBGOAL_THEN "ring_homomorphism (o1,om) ha" ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN "ring_homomorphism (s,om) (ha o ph)" ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `o1:R ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_TP_ISPECL
   ["k"; "h"; "om"; "s"; "M"; "chi"; "f"; "lp"; "S"; "fo o jl"; "toC";
    "ha o ph"; "b"; "e"]
   EXISTS_RING_HOM_RATIONAL_HECKE_ALGEBRA_ONE_MUL_EQ THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HECKE_DIAMOND_INPUTS_ALL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[o_THM] THEN
  DISCH_THEN(MG_TP_CHOOSE_NAMED ["lam"] (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lamc") (LABEL_TAC "lamt")))) THEN
  MG_TP_ISPECL [jz; "lp"; "hecke_module_one_bar k h M"]
    RATIONAL_HECKE_ALGEBRA_ONE_FINITE THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_JONE_FINITELY_GENERATED THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MG_TP_ISPECL ["padic_number_field lp"; hks; scs; "kf"; "om"; "fo"; "lam"]
    FINITE_ALGEBRA_HOMOMORPHISM_SUBFIELD_GENERATED_FINITE THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "lamc" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `padic_number_field lp` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_TP_ABBREV_TAC
   ("lf = subfield_generated om (IMAGE fo (ring_carrier kf) UNION " ^
    "IMAGE lam (ring_carrier " ^ hks ^ "))") THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  MG_TP_ISPECL ["o1"; "kf"; "ef"] RING_CHAR_MONOMORPHIC_IMAGE THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MG_TP_ISPECL ["fo"; "kf"; "lf"] SEPARABLE_EXTENSION_CHAR0 THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MG_TP_ISPECL ["o1"; "kf"; "lf"; "ef"; "fo"]
    FIELD_OF_FRACTIONS_INTEGRAL_CLOSURE THEN
  MG_TP_ISPECL ["o1"; "kf"; "lf"; "ef"; "fo"; "j"]
    COMPLETE_DVR_INTEGRAL_CLOSURE_SEPARABLE THEN
  ASM_REWRITE_TAC[] THEN
  MG_TP_ABBREV_TAC
   "rb = subring_generated lf {y | integral_element (o1,lf) ha y}" THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "comp"))) THEN
  DISCH_TAC THEN
  MG_TP_SUBGOAL_THEN "?jb. maximal_ideal rb jb"
   (X_CHOOSE_TAC `jb:(num->R)->bool`) THENL
   [UNDISCH_TAC `DVR (rb:(num->R) ring)` THEN
    SIMP_TAC[DVR; local_ring; EXISTS_UNIQUE_THM];
    ALL_TAC] THEN
  USE_THEN "comp" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  SUBGOAL_THEN `local_ring (rb:(num->R) ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (rb:(num->R) ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN
   ("ring_mul lf = ring_mul om /\\ ring_1 lf = ring_1 om /\\ " ^
    "ring_0 rb = ring_0 om /\\ ring_mul rb = ring_mul om")
   STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["rb"; "lf"] THEN
    REWRITE_TAC[SUBRING_GENERATED; SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN "ring_monomorphism (o1,rb) ha" ASSUME_TAC THENL
   [REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [finite_algebra]);
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [RING_MONOMORPHISM_ALT])];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(LABEL_TAC "inj0" o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MG_TP_SUBGOAL_THEN "integral_extension (o1,rb) ha" ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ALGEBRA_IMP_INTEGRAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN
   ("!x. x IN ring_carrier o1 ==> ha x IN ring_carrier rb /\\ " ^
    "(ring_unit rb (ha x) <=> ring_unit o1 x)")
   (LABEL_TAC "unitr") THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `o1:R ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGRAL_EXTENSION_UNIT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN
   "!x. x IN ring_carrier o1 /\\ ring_unit rb (ha x) ==> ring_unit o1 x"
   (LABEL_TAC "unit2") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "unitr" (MP_TAC o SPEC `x:R`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN "!x. x IN j ==> ha x IN jb" (LABEL_TAC "jjb") THENL
   [MP_TAC(ISPECL [`o1:R ring`; `j:R->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    MG_TP_ISPECL ["rb"; "jb"] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "unitr" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN "FINITE(ring_carrier(quotient_ring rb jb))"
   ASSUME_TAC THENL
   [(fun gl -> MATCH_MP_TAC(ISPECL
      (map (mg_tp_term gl) ["o1"; "rb"; "ha"; "j"; "jb"])
      FINITE_TYPE_MAXIMAL_QUOTIENT_FINITE) gl) THEN
    ASM_SIMP_TAC[FINITE_IMP_FINITE_TYPE_ALGEBRA] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "jjb" ACCEPT_TAC;
    ALL_TAC] THEN
  MG_TP_ISPECL ["o1"; "rb"; "ha"] RING_CHAR_MONOMORPHIC_IMAGE THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MG_TP_SUBGOAL_THEN ("ring_homomorphism (" ^ hks ^ ",lf) lam")
   ASSUME_TAC THENL
   [EXPAND_TAC "lf" THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      MG_TP_EXISTS_TAC hks THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN "ring_homomorphism (padic_integer_ring lp,rb) (ha o ia)"
   ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `o1:R ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MG_TP_ISPECL
   ["k"; "h"; "rb"; "lf"; "I:(num->R)->(num->R)"; "M"; "lp"; "ha o ia";
    "lam"]
   EXISTS_GALOIS_REP_ADIC_CHARPOLY_FROBENIUS_OF_HECKE_DIAMOND_CHAR THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MG_TP_ISPECL ["o1"; "rb"; "ha"] RING_HOMOMORPHISM_RING_OF_NUM THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "unitr" (fun th -> ASM_SIMP_TAC[th; RING_OF_NUM]);
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[I_THM; o_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `padic_integer_inclusion lp z IN ring_carrier(padic_number_field lp)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_integer_ring lp` THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "ha" THEN REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rc:(B->B)->(num->R)^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "radic") (CONJUNCTS_THEN2 (LABEL_TAC "pfrob")
     (LABEL_TAC "punr")))) THEN
  MG_TP_SUBGOAL_THEN
   ("!j'. maximal_ideal rb j' ==> adically_complete rb j' /\\ " ^
    "FINITE(ring_carrier(quotient_ring rb j'))")
   ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MG_TP_SUBGOAL_THEN "j' = jb" SUBST1_TAC THENL
     [MG_TP_ISPECL ["rb"; "jb"] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS THEN
      MG_TP_ISPECL ["rb"; "j'"] LOCAL_RING_MAXIMAL_IDEAL_NONUNITS THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN
   ("!l v m sg. prime l /\\ ~(l divides M) /\\ ~(l IN S) /\\ " ^
    "valuation_lies_over k (v,m) l /\\ " ^
    "is_frobenius_at (rational_field,k) h (v,m) l sg ==> " ^
    "ring_matrix_charpoly rb (rc sg) = poly_add rb (poly_sub rb " ^
    "(poly_pow rb (poly_var rb one) 2) (poly_mul rb (poly_const rb " ^
    "(ha (ph (b l)))) (poly_var rb one))) (poly_const rb " ^
    "(ha (ring_mul o1 (ph (e l)) (ring_of_num o1 l))))")
   ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN mg_top_rep_gens_tac THEN
    SUBGOAL_THEN `~(l = lp:num)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l IN (S:num->bool))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(l divides M * lp)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
    USE_THEN "vals" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `(ph:A->R) (b (l:num)) IN ring_carrier o1 /\
      ph (e l) IN ring_carrier o1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`M:num`; `chi:num->complex`; `s:A ring`; `toC:A->complex`;
      `o1:R ring`; `ph:A->R`; `(e:num->A) l`; `l:num`]
     RING_UNIT_DIRICHLET_CHARACTER_VALUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_COPRIME_EQ; COPRIME_SYM];
      ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `ui:R` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MG_TP_SUBGOAL_THEN
     ("ring_mul rb (ha (ph (e l))) (ha (ring_mul o1 ui (ph (b l)))) = " ^
      "ha (ph (b l)) /\\ " ^
      "ring_mul rb (ha (ph (e l))) (ring_of_num rb l) = " ^
      "ha (ring_mul o1 (ph (e l)) (ring_of_num o1 l))")
     (LABEL_TAC "e12") THENL
     [MG_TP_ISPECL ["o1"; "rb"; "ha"] RING_HOMOMORPHISM_MUL THEN
      MG_TP_ISPECL ["o1"; "rb"; "ha"] RING_HOMOMORPHISM_RING_OF_NUM THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[GSYM th; RING_MUL; RING_OF_NUM]) THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("ha (ring_mul o1 ui (ph (b l))) IN ring_carrier rb /\\ " ^
      "ha (ph (e l)) IN ring_carrier rb")
     STRIP_ASSUME_TAC THENL
     [USE_THEN "unitr" (fun th -> ASM_SIMP_TAC[th; RING_MUL]); ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("ha (ph (b l)) IN ring_carrier om /\\ " ^
      "ha (ph (e l)) IN ring_carrier om /\\ " ^
      "ha ui IN ring_carrier om /\\ " ^
      "ring_mul om (ha (ph (e l))) (ha ui) = ring_1 om /\\ " ^
      "ha (ring_mul o1 ui (ph (b l))) = " ^
      "ring_mul om (ha ui) (ha (ph (b l)))")
     STRIP_ASSUME_TAC THENL
     [MG_TP_ISPECL ["o1"; "om"; "ha"] RING_HOMOMORPHISM_MUL THEN
      MG_TP_ISPECL ["o1"; "om"; "ha"] RING_HOMOMORPHISM_1 THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MG_TP_SUBGOAL_THEN
       "!x. x IN ring_carrier o1 ==> ha x IN ring_carrier om"
       ASSUME_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `o1:R ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("lam (rational_hecke_one (jone k h M) lp " ^
      "(hecke_module_one_bar k h M) l) IN ring_carrier om")
     ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      MG_TP_EXISTS_TAC hks THEN ASM_REWRITE_TAC[rational_hecke_one] THEN
      MG_TP_ISPECL [jz; "lp"; "hecke_module_one_bar k h M"]
        RATIONAL_HECKE_ALGEBRA_ONE_STRUCTURE THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 7 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MG_TP_SUBGOAL_THEN
     ("lam (rational_hecke_one (jone k h M) lp " ^
      "(hecke_module_one_bar k h M) l) = " ^
      "ring_mul om (ha ui) (ha (ph (b l)))")
     ASSUME_TAC THENL
     [MATCH_MP_TAC lemma THEN MG_TP_EXISTS_TAC "ha (ph (e l))" THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN;
                   ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
      USE_THEN "lamt" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "pfrob" (MG_TP_SPECL
     ["l"; "ha (ring_mul o1 ui (ph (b l)))"; "ha (ph (e l))"; "v"; "m";
      "sg"] MP_TAC) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "lamt" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "e12" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MG_TP_SUBGOAL_THEN
   ("!l. prime l /\\ ~(l divides M) /\\ ~(l = lp) ==> " ^
    "galois_rep_unramified_at (rational_field,k) h " ^
    "(general_linear_group rb) rc l")
   ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN USE_THEN "punr" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[PRIME_DIVPROD; DIVIDES_PRIME_PRIME];
    ALL_TAC] THEN
  MAP_EVERY MG_TP_EXISTS_TAC ["rb"; "ha"] THEN ASM_REWRITE_TAC[] THEN
  MG_TP_EXISTS_TAC "rc" THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a level where J_1(M) is trivial there is no eigenform of weight 2: an  *)
(* eigenform has a point (the theorem on the point of an eigenform, used at  *)
(* p = 2, the ring of integers and all primes excepted), and a group with a  *)
(* point is not trivial. So the statement above is empty at these levels.    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_top_g1_saved_interface;;
type_invention_error := mg_top_g1_saved_tie;;
