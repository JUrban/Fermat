(* ========================================================================= *)
(* THE TWO PUSH FORWARDS FROM J_0(N p) TO J_0(N) AND THE HECKE OPERATORS     *)
(* AT p: THE FIRST PUSH FORWARD OF U_p.                                      *)
(*                                                                           *)
(* For a prime p that does not divide N the curve X_0(N p) has the two       *)
(* degeneracy maps alpha, beta to X_0(N) (hecke_alpha_bar k N p, the         *)
(* inclusion of the function fields, and hecke_beta_bar k N p, the           *)
(* substitution of the p-th power of the variable). They push the classes    *)
(* of J_0(N p) forward to J_0(N): degeneracy_pushforward_pair k h N p 0      *)
(* along alpha and degeneracy_pushforward_pair k h N p 1 along beta          *)
(* (FLT/modcurve_degenpush.ml, where the second push forward of the          *)
(* Hecke operator U_p of the level N p is computed: it is p times the        *)
(* first push forward). This file computes the first push forward of U_p:    *)
(*                                                                           *)
(*   alpha_* (U_p y) = T_p (alpha_* y) - beta_* y                            *)
(*                                                                           *)
(* (DEGENERACY_PUSHFORWARD_PAIR_ZERO_HECKE_OPERATOR_BAR_SELF), T_p the       *)
(* Hecke operator of the level N. With both formulas a class x of J_0(N p)   *)
(* with U_p (U_p x) = x has                                                  *)
(*                                                                           *)
(*   T_p (T_p a) = (p + 1)^2 a,   (p + 1) b = p T_p a                        *)
(*                                                                           *)
(* for its push forwards a, b (DEGENERACY_PUSHFORWARD_PAIR_HECKE_SQUARE_     *)
(* EIGEN): the first is the equation whose solutions of p-power order are    *)
(* bounded on J_0(N).                                                        *)
(*                                                                           *)
(* How the proof goes. On divisors, U D + w D = beta^* (alpha_* D) with the  *)
(* Atkin-Lehner involution w of the level N p (HECKE_DIV_BAR_SELF_ADD_       *)
(* ATKIN_LEHNER_SMUL of FLT/mg_jzero_atkin_lehner.ml). Push this             *)
(* forward along alpha: alpha_* beta^* is the Hecke correspondence of the    *)
(* level N by its definition, and alpha_* (w D) = beta_* D because           *)
(* w o beta = alpha on the functions of the level N                          *)
(* (CURVE_DIVISOR_PUSHFORWARD_AUTOMORPHISM_IMAGE below). The classes are     *)
(* handled as in the proof of the second push forward.                       *)
(*                                                                           *)
(* The theorems rest on the existence of an Atkin-Lehner automorphism over   *)
(* the rationals (EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD of     *)
(* FLT/modcurve_atkinlehnerexists.ml).                                       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 6 theorems of this file are kept.    *)

let mg_ip_degen_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_count_groups.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_atkin_lehner.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_group.ml";;
type_invention_error := false;;
needs "FLT/modcurve_degenpush.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/jzerohecke_opcomm.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_ip_degen_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The push forward along j2 of the image of a divisor under an              *)
(* automorphism s' of the upper field is the push forward along j1 of the    *)
(* divisor, when s' o j1 = j2 on the lower field.                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_DIVISOR_PUSHFORWARD_AUTOMORPHISM_IMAGE = prove
 (`!k l l' (h:A->B) (j1:B->C) (j2:B->C) s' d.
        field_extension (k,l) h /\ algebraic_extension (l,l') j1 /\
        algebraic_extension (l,l') j2 /\
        ring_automorphism l' s' /\
        (!x. x IN ring_carrier l ==> s'(j1 x) = j2 x) /\
        d IN group_carrier
              (free_abelian_group {w | curve_place (k,l') (j1 o h) w})
        ==> curve_divisor_pushforward (l,l') j2
              (frag_extend (frag_of o IMAGE s') d) =
            curve_divisor_pushforward (l,l') j1 d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j1:B->C`; `j2:B->C`;
    `I:B->B`; `I:A->A`; `s':C->C`; `d:(C->bool)frag`]
   CURVE_DIVISOR_PUSHFORWARD_IMAGE) THEN
  ASM_REWRITE_TAC[RING_AUTOMORPHISM_I; I_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `frag_of o IMAGE (I:B->B) = frag_of` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; IMAGE_I]; ALL_TAC] THEN
  REWRITE_TAC[GSYM FRAG_EXPANSION]);;

(* ========================================================================= *)
(* THE FIRST PUSH FORWARD OF THE HECKE OPERATOR AT p.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* alpha_* (U_p y) = T_p (alpha_* y) - beta_* y for a class y of J_0(N0 p),  *)
(* p a prime that does not divide N0 (the group of classes is written        *)
(* multiplicatively). With D a divisor of y: U_p y is the class of           *)
(* E = alpha'_* (beta'^* D) through the level N0 p p, and E + w D =          *)
(* beta^* (alpha_* D); alpha_* (beta^* (alpha_* D)) is the divisor of        *)
(* T_p (alpha_* y) and alpha_* (w D) = beta_* D.                             *)
(* ------------------------------------------------------------------------- *)

let DEGENERACY_PUSHFORWARD_PAIR_ZERO_HECKE_OPERATOR_BAR_SELF = prove
 (`!(k:B ring) (h:real->B) N0 p y.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(N0 = 0) /\
     prime p /\ ~(p divides N0) /\
     y IN group_carrier(jzero k h (N0 * p))
     ==> degeneracy_pushforward_pair k h N0 p 0
          (hecke_operator_along k h (N0 * p) p y) =
         group_div (jzero k h N0)
          (hecke_operator_along k h N0 p
            (degeneracy_pushforward_pair k h N0 p 0 y))
          (degeneracy_pushforward_pair k h N0 p 1 y)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk hh nz pq nd yy" THEN
  SUBGOAL_THEN `~(p = 0) /\ ~((N0:num) * p = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; MULT_EQ_0]; ALL_TAC] THEN
  (* the involution w: an automorphism with w o alpha = beta, w o beta =   *)
  (* alpha                                                                 *)
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`]
    X0NQ_ATKIN_LEHNER_BAR_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "aw")
   (CONJUNCTS_THEN2 (LABEL_TAC "cw") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`;
                 `atkin_lehner_involution_full N0 p`]
    GEOM_AUT_ATKIN_LEHNER_COMP_LEGS) THEN
  ASM_REWRITE_TAC[GSYM ATKIN_LEHNER_BAR; GSYM modular_function_field_bar;
                  ATKIN_LEHNER_INVOLUTION_FULL_GALOIS] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC IS_ATKIN_LEHNER_AUT_FULL_ATKIN_LEHNER_INVOLUTION_FULL THEN
    MATCH_MP_TAC EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD THEN
      ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wa") (LABEL_TAC "wb"))] THEN
  SUBGOAL_THEN
   `!m. field_extension (k:B ring,modular_function_field_bar k h m)
                        (laurent_const k)`
  (LABEL_TAC "fe") THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!m. field(modular_function_field_bar (k:B ring) h m)`
  (LABEL_TAC "ff") THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`]
    DEGENERACY_PUSHFORWARD_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[degeneracy_pushforward_inputs] th)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `(N0:num) * p:num`; `p:num`]
    HECKE_INPUTS_ALONG_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[hecke_inputs_along] th)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`]
    HECKE_INPUTS_ALONG_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[hecke_inputs_along] th)) THEN
  REMOVE_THEN "yy" MP_TAC THEN
  ASM_SIMP_TAC[jzero; CURVE_PIC0; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
  (* the push forwards of classes, and the two correspondences *)
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_beta_bar (k:B ring) N0 p`]
   CURVE_PIC0_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ppB" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_alpha_bar (k:B ring) N0 p`]
   CURVE_PIC0_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ppA" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `modular_function_field_bar (k:B ring) (h:real->B) (((N0:num) * p) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_beta_bar (k:B ring) ((N0:num) * p) p`;
    `hecke_alpha_bar (k:B ring) ((N0:num) * p) p`]
   CURVE_PIC0_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(LABEL_TAC "corr" o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
    `laurent_const (k:B ring)`;
    `hecke_beta_bar (k:B ring) N0 p`;
    `hecke_alpha_bar (k:B ring) N0 p`]
   CURVE_PIC0_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(LABEL_TAC "corr0" o CONJUNCT2)] THEN
  (* the base maps: every composite is laurent_const k on the constants *)
  SUBGOAL_THEN
   `!n. hecke_alpha_bar (k:B ring) n p o laurent_const k = laurent_const k`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN LABEL_TAC "al" th) THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n m. curve_place (k,modular_function_field_bar k (h:real->B) m)
            (hecke_beta_bar k n p o laurent_const k) =
          curve_place (k,modular_function_field_bar k h m)
            (laurent_const k) /\
          curve_place_degree (k,modular_function_field_bar k h m)
            (hecke_beta_bar k n p o laurent_const k) =
          curve_place_degree (k,modular_function_field_bar k h m)
            (laurent_const k) /\
          curve_divisor_degree (k,modular_function_field_bar k h m)
            (hecke_beta_bar k n p o laurent_const k) =
          curve_divisor_degree (k,modular_function_field_bar k h m)
            (laurent_const k) /\
          curve_principal_divisors (k,modular_function_field_bar k h m)
            (hecke_beta_bar k n p o laurent_const k) =
          curve_principal_divisors (k,modular_function_field_bar k h m)
            (laurent_const k)`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN LABEL_TAC "pc" th) THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC CURVE_PLACE_CONG THEN
    ASM_SIMP_TAC[o_THM; hecke_beta_bar; LAURENT_QEXPAND_CONST];
    ALL_TAC] THEN
  (* dx = beta'^* D and de = alpha'_* dx through the level N0 p p *)
  ABBREV_TAC
   `dx = curve_divisor_pullback
          (k,modular_function_field_bar k h ((N0:num) * p),
           modular_function_field_bar k h ((N0 * p) * p))
          (laurent_const k) (hecke_beta_bar (k:B ring) (N0 * p) p) D` THEN
  SUBGOAL_THEN
   `dx IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B)
                                (((N0:num) * p) * p))
                           (laurent_const k) w}) /\
    curve_divisor_degree
     (k,modular_function_field_bar k h ((N0 * p) * p)) (laurent_const k)
     dx = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B)
         (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) ((N0:num) * p) p`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PULLBACK) THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B)
         (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) ((N0:num) * p) p`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `de = curve_divisor_pushforward
          (modular_function_field_bar k h ((N0:num) * p),
           modular_function_field_bar k h ((N0 * p) * p))
          (hecke_alpha_bar (k:B ring) (N0 * p) p) dx` THEN
  SUBGOAL_THEN
   `de IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B)
                                ((N0:num) * p)) (laurent_const k) w}) /\
    curve_divisor_degree
     (k,modular_function_field_bar k h (N0 * p)) (laurent_const k) de = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B)
         (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) ((N0:num) * p) p`;
      `dx:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `modular_function_field_bar (k:B ring) (h:real->B)
         (((N0:num) * p) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) ((N0:num) * p) p`;
      `dx:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* da = alpha_* D, db = beta_* D: divisors of degree 0 of the level N0 *)
  ABBREV_TAC
   `da = curve_divisor_pushforward
          (modular_function_field_bar k h N0,
           modular_function_field_bar k h ((N0:num) * p))
          (hecke_alpha_bar (k:B ring) N0 p) D` THEN
  ABBREV_TAC
   `db = curve_divisor_pushforward
          (modular_function_field_bar k h N0,
           modular_function_field_bar k h ((N0:num) * p))
          (hecke_beta_bar (k:B ring) N0 p) D` THEN
  SUBGOAL_THEN
   `(da IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B) N0)
                           (laurent_const k) w}) /\
     curve_divisor_degree
      (k,modular_function_field_bar k h N0) (laurent_const k) da = &0) /\
    (db IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B) N0)
                           (laurent_const k) w}) /\
     curve_divisor_degree
      (k,modular_function_field_bar k h N0) (laurent_const k) db = &0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:B ring`;
        `modular_function_field_bar (k:B ring) (h:real->B) N0`;
        `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
        `laurent_const (k:B ring)`;
        `hecke_alpha_bar (k:B ring) N0 p`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
       CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
      MP_TAC(ISPECL
       [`k:B ring`;
        `modular_function_field_bar (k:B ring) (h:real->B) N0`;
        `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
        `laurent_const (k:B ring)`;
        `hecke_alpha_bar (k:B ring) N0 p`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
       CURVE_DIVISOR_DEGREE_PUSHFORWARD);
      MP_TAC(ISPECL
       [`k:B ring`;
        `modular_function_field_bar (k:B ring) (h:real->B) N0`;
        `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
        `laurent_const (k:B ring)`;
        `hecke_beta_bar (k:B ring) N0 p`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
       CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
      MP_TAC(ISPECL
       [`k:B ring`;
        `modular_function_field_bar (k:B ring) (h:real->B) N0`;
        `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
        `laurent_const (k:B ring)`;
        `hecke_beta_bar (k:B ring) N0 p`;
        `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
       CURVE_DIVISOR_DEGREE_PUSHFORWARD)] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* dz = beta^* da and dt = alpha_* dz: the Hecke correspondence at da *)
  ABBREV_TAC
   `dz = curve_divisor_pullback
          (k,modular_function_field_bar k h N0,
           modular_function_field_bar k h ((N0:num) * p))
          (laurent_const k) (hecke_beta_bar (k:B ring) N0 p) da` THEN
  SUBGOAL_THEN
   `dz IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B)
                                ((N0:num) * p)) (laurent_const k) w}) /\
    curve_divisor_degree
     (k,modular_function_field_bar k h (N0 * p)) (laurent_const k) dz = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) N0 p`;
      `da:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PULLBACK) THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) N0 p`;
      `da:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[INT_MUL_RZERO];
    ALL_TAC] THEN
  ABBREV_TAC
   `dt = curve_divisor_pushforward
          (modular_function_field_bar k h N0,
           modular_function_field_bar k h ((N0:num) * p))
          (hecke_alpha_bar (k:B ring) N0 p) dz` THEN
  SUBGOAL_THEN
   `dt IN group_carrier(free_abelian_group
          {w | curve_place (k,modular_function_field_bar k (h:real->B) N0)
                           (laurent_const k) w}) /\
    curve_divisor_degree
     (k,modular_function_field_bar k h N0) (laurent_const k) dt = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) N0 p`;
      `dz:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) N0 p`;
      `dz:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the identity on divisors, pushed forward along alpha *)
  SUBGOAL_THEN
   `curve_divisor_pushforward
      (modular_function_field_bar k h N0,
       modular_function_field_bar k h ((N0:num) * p))
      (hecke_alpha_bar (k:B ring) N0 p) de =
    frag_sub dt db`
  (LABEL_TAC "key") THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `N0:num`; `p:num`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     HECKE_DIV_BAR_SELF_ADD_ATKIN_LEHNER_SMUL) THEN
    ASM_REWRITE_TAC[hecke_div_bar; GSYM modular_function_field_bar] THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `curve_divisor_pushforward
       (modular_function_field_bar (k:B ring) (h:real->B) N0,
        modular_function_field_bar k h ((N0:num) * p))
       (hecke_alpha_bar (k:B ring) N0 p)`) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_PUSHFORWARD_LINEAR] THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) N0 p`;
      `hecke_alpha_bar (k:B ring) N0 p`;
      `atkin_lehner_bar (k:B ring) (h:real->B) N0 p`;
      `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
     CURVE_DIVISOR_PUSHFORWARD_AUTOMORPHISM_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC FRAG_MODULE;
    ALL_TAC] THEN
  (* the classes *)
  ASM_REWRITE_TAC[degeneracy_pushforward_pair; hecke_operator_along;
                  ARITH_RULE `~(1 = 0)`] THEN
  REWRITE_TAC[hecke_pic0_bar; hecke_div_bar;
              GSYM modular_function_field_bar] THEN
  USE_THEN "corr"
   (MP_TAC o SPEC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ppA"
   (MP_TAC o SPEC `de:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ppA"
   (MP_TAC o SPEC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "corr0"
   (MP_TAC o SPEC `da:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ppB"
   (MP_TAC o SPEC `D:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[jzero] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `modular_function_field_bar (k:B ring) (h:real->B) N0`;
    `laurent_const (k:B ring)`;
    `dt:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`;
    `db:((((1->num)->B)#((1->num)->B)->bool)->bool)frag`]
   CURVE_PIC0_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE PUSH FORWARDS AND THE HECKE OPERATORS AS HOMOMORPHISMS.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Each of the two push forwards is a homomorphism of J_0(N0 p) to J_0(N0).  *)
(* ------------------------------------------------------------------------- *)

let DEGENERACY_PUSHFORWARD_PAIR_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) N0 p i.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(N0 = 0) /\
     prime p
     ==> group_homomorphism (jzero k h (N0 * p),jzero k h N0)
           (degeneracy_pushforward_pair k h N0 p i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`]
    DEGENERACY_PUSHFORWARD_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[degeneracy_pushforward_inputs] th)) THEN
  ASM_REWRITE_TAC[degeneracy_pushforward_pair; jzero] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_alpha_bar (k:B ring) N0 p`]
     CURVE_PIC0_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `hecke_alpha_bar (k:B ring) N0 p o laurent_const k = laurent_const k`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar];
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) N0`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `laurent_const (k:B ring)`;
      `hecke_beta_bar (k:B ring) N0 p`]
     CURVE_PIC0_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:B ring`;
      `modular_function_field_bar (k:B ring) (h:real->B) ((N0:num) * p)`;
      `hecke_beta_bar (k:B ring) N0 p o laurent_const k`;
      `laurent_const (k:B ring)`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM; hecke_beta_bar; LAURENT_QEXPAND_CONST];
      STRIP_TAC] THEN
    ASM_REWRITE_TAC[curve_pic0]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator along a prime is an endomorphism of J_0(n).            *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_ALONG_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) n q.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(n = 0) /\
     prime q
     ==> group_homomorphism (jzero k h n,jzero k h n)
           (hecke_operator_along k h n q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `n:num`; `q:num`]
    HECKE_INPUTS_ALONG_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[hecke_operator_along] THEN
  MATCH_MP_TAC HECKE_PIC0_BAR_HOMOMORPHISM THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* A CLASS FIXED BY THE SQUARE OF U_p.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The relations between the two push forwards a = alpha_*, b = beta_* and   *)
(* the Hecke operators U_p of the level N0 p and T_p of the level N0, in     *)
(* the form of GROUP_HECKE_DEGENERACY_EIGEN: a (U_p y) * b y = T_p (a y)     *)
(* and b (U_p y) = (a y)^p (the groups of classes are written                *)
(* multiplicatively).                                                        *)
(* ------------------------------------------------------------------------- *)

let DEGENERACY_PUSHFORWARD_PAIR_HECKE_RELATIONS = prove
 (`!(k:B ring) (h:real->B) N0 p.
     field k /\ ring_homomorphism(rational_field,k) h /\ ~(N0 = 0) /\
     prime p /\ ~(p divides N0)
     ==> abelian_group (jzero k h N0) /\
         group_homomorphism (jzero k h (N0 * p),jzero k h N0)
           (degeneracy_pushforward_pair k h N0 p 0) /\
         group_homomorphism (jzero k h (N0 * p),jzero k h N0)
           (degeneracy_pushforward_pair k h N0 p 1) /\
         group_homomorphism (jzero k h N0,jzero k h N0)
           (hecke_operator_along k h N0 p) /\
         (!y. y IN group_carrier (jzero k h (N0 * p))
              ==> hecke_operator_along k h (N0 * p) p y IN
                  group_carrier (jzero k h (N0 * p))) /\
         (!y. y IN group_carrier (jzero k h (N0 * p))
              ==> group_mul (jzero k h N0)
                    (degeneracy_pushforward_pair k h N0 p 0
                      (hecke_operator_along k h (N0 * p) p y))
                    (degeneracy_pushforward_pair k h N0 p 1 y) =
                  hecke_operator_along k h N0 p
                    (degeneracy_pushforward_pair k h N0 p 0 y)) /\
         (!y. y IN group_carrier (jzero k h (N0 * p))
              ==> degeneracy_pushforward_pair k h N0 p 1
                    (hecke_operator_along k h (N0 * p) p y) =
                  group_pow (jzero k h N0)
                    (degeneracy_pushforward_pair k h N0 p 0 y) p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk hh nz pq nd" THEN
  SUBGOAL_THEN `~((N0:num) * p = 0)` (LABEL_TAC "nz2") THENL
   [ASM_MESON_TAC[PRIME_0; MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`; `0`]
    DEGENERACY_PUSHFORWARD_PAIR_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`; `1`]
    DEGENERACY_PUSHFORWARD_PAIR_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`; `p:num`]
    HECKE_OPERATOR_ALONG_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `(N0:num) * p`; `p:num`]
    HECKE_OPERATOR_ALONG_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "hu") THEN DISCH_THEN(LABEL_TAC "ht") THEN
  DISCH_THEN(LABEL_TAC "hb") THEN DISCH_THEN(LABEL_TAC "ha") THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N0:num`]
      MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[field_extension];
    X_GEN_TAC `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_CARRIER_IMP THEN
    EXISTS_TAC `jzero (k:B ring) (h:real->B) ((N0:num) * p)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `N0:num`; `p:num`;
      `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
     DEGENERACY_PUSHFORWARD_PAIR_ZERO_HECKE_OPERATOR_BAR_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[group_div] THEN
    SUBGOAL_THEN
     `degeneracy_pushforward_pair (k:B ring) (h:real->B) N0 p 0 y IN
      group_carrier (jzero k h N0) /\
      degeneracy_pushforward_pair (k:B ring) (h:real->B) N0 p 1 y IN
      group_carrier (jzero k h N0)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_CARRIER_IMP THEN
      EXISTS_TAC `jzero (k:B ring) (h:real->B) ((N0:num) * p)` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `hecke_operator_along (k:B ring) (h:real->B) N0 p
        (degeneracy_pushforward_pair k h N0 p 0 y) IN
      group_carrier (jzero k h N0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_CARRIER_IMP THEN
      EXISTS_TAC `jzero (k:B ring) (h:real->B) N0` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    X_GEN_TAC `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `N0:num`; `p:num`;
      `y:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
     DEGENERACY_PUSHFORWARD_PAIR_ONE_HECKE_OPERATOR_BAR_SELF) THEN
    ASM_REWRITE_TAC[GROUP_NPOW]]);;

(* ------------------------------------------------------------------------- *)
(* If U_p (U_p x) = x then the push forwards a = alpha_* x, b = beta_* x     *)
(* satisfy T_p (T_p a) = (p + 1)^2 a and (p + 1) b = p T_p a.                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_ip_degen_saved_interface;;
type_invention_error := mg_ip_degen_saved_tie;;
