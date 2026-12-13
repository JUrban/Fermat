(* ========================================================================= *)
(* THE SEMISTABLE SPECIALIZATION OF J_0(N q) AT A PRIME q NOT DIVIDING N:    *)
(* THE ROWS ON THE PAIR MAP UNDER THE HECKE ALGEBRA AND ON THE OPERATOR AT   *)
(* q.                                                                        *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml), with         *)
(* U_l the image under hecke_gen l:                                          *)
(*  - X0NQ_SS_ROW_PAIR_HECKE_PRIME: for a map ep of the Hecke algebra on     *)
(*    Pic0 of the residue curve for which the specialization of the          *)
(*    covering of X_0(N) by one chart is                                     *)
(*    equivariant, and a prime l not dividing N q, the pair of classes of    *)
(*    U_l x is the image under ep (hecke_gen l) of the pair of x (the pair   *)
(*    map under the correspondence of l, X0NQ_PAIR_HECKE_PRIME; on a class   *)
(*    a = sp y of the residue curve ep (hecke_gen l) is that correspondence, *)
(*    X0NQ_CHART_SP_HECKE_PRIME).                                            *)
(*  - X0NQ_SS_ROW_TRIVIAL_PAIR_HECKE: the Hecke algebra maps the good        *)
(*    classes with trivial pair to such classes (they are a subgroup that    *)
(*    the generators keep: at l other than q by the pair map under the       *)
(*    correspondence, at q by X0NQ_GOOD_TORIC_HECKE_ATQ).                    *)
(*  - X0NQ_SS_ROW_GOOD_HECKE_ATQ: U_q maps good classes to good classes:     *)
(*    U_q x + w x is the pull back along the substitution q -> q^q of the    *)
(*    push forward of x to J_0(N), the pull back of every class of J_0(N)    *)
(*    is good (CURVE_COVER_CHART_PULLBACK_GOOD_PAIR), and the Atkin-Lehner   *)
(*    involution w keeps the good classes.                                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs line and restores    *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_ssopen_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_ssjoin.ml";;
type_invention_error := true;;

let mg_x0inst_ssopen_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* THE SPECIALIZATION OF THE COVERING BY ONE CHART AND THE GOOD CLASSES.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A good class is a class of J_0(N q), and its pair consists of two classes *)
(* of the residue curve.                                                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVER_GOOD_PAIR_IN = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !x. x0nq_cover_good k k0 hq N q v red sp x
            ==> x IN group_carrier (jzero k0 hq (N * q)) /\
                FST (x0nq_cover_pair k k0 hq N q v red sp mm xs x) IN
                group_carrier (x0nq_res_pic0 k N v red) /\
                SND (x0nq_cover_pair k k0 hq N q v red sp mm xs x) IN
                group_carrier (x0nq_res_pic0 k N v red)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let fs = CONJUNCTS(MATCH_MP X0NQ_COVER_GOOD_FACTS th) in
    LABEL_TAC "gsub" (el 0 fs) THEN LABEL_TAC "phom" (el 2 fs)) THEN
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "gx") THEN CONJ_TAC THENL
   [USE_THEN "gsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "gx" ACCEPT_TAC;
    USE_THEN "phom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    USE_THEN "gsub" (fun th -> REWRITE_TAC
     [MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; PROD_GROUP;
                IN_CROSS_FST_SND; GSYM x0nq_res_pic0] THEN
    DISCH_THEN(fun th -> USE_THEN "gx" (ACCEPT_TAC o MATCH_MP th))]);;

(* A theorem "!x. p x" at the variable of the goal with a given name.        *)

let (MG_X8E_SPEC_THEN:string->thm_tactic->thm_tactic) =
  fun s ttac th gl -> ttac (ISPEC (mg_x8d_term gl s) th) gl;;

(* ========================================================================= *)
(* THE PAIR MAP UNDER hecke_gen l, l PRIME NOT DIVIDING N q.                 *)
(* ========================================================================= *)

let X0NQ_SS_ROW_PAIR_HECKE_PRIME = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !ep. (!t y. t IN ring_carrier hecke_alg /\
                    y IN group_carrier (jzero k0 hq N)
                    ==> x0nq_chart_sp k0 hq N sp
                          (hecke_module_bar k0 hq N t y) =
                        ep t (x0nq_chart_sp k0 hq N sp y))
             ==> !l x. prime l /\ ~(l divides N * q) /\
                       x0nq_cover_good k k0 hq N q v red sp x
                       ==> x0nq_cover_pair k k0 hq N q v red sp mm xs
                             (hecke_module_bar k0 hq (N * q)
                                (hecke_gen l) x) =
                           (ep (hecke_gen l)
                              (FST (x0nq_cover_pair k k0 hq N q v red sp
                                      mm xs x)),
                            ep (hecke_gen l)
                              (SND (x0nq_cover_pair k k0 hq N q v red sp
                                      mm xs x)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  GEN_TAC THEN DISCH_THEN(LABEL_TAC "epe") THEN
  USE_THEN "set" (LABEL_TAC "php" o MATCH_MP X0NQ_PAIR_HECKE_PRIME) THEN
  USE_THEN "set" (LABEL_TAC "csp" o MATCH_MP X0NQ_CHART_SP_HECKE_PRIME) THEN
  USE_THEN "set" (LABEL_TAC "gin" o MATCH_MP X0NQ_COVER_GOOD_PAIR_IN) THEN
  USE_THEN "set" (LABEL_TAC "epi" o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_epimorphism] o
    MATCH_MP X0NQ_CHART_SP_EPIMORPHISM) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "ld") (LABEL_TAC "gx"))) THEN
  SUBGOAL_THEN `~(l = q:num)` (LABEL_TAC "lq") THENL
   [USE_THEN "ld" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    DISCH_THEN SUBST1_TAC THEN MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` (LABEL_TAC "gl") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* on the classes of the residue curve ep (hecke_gen l) is the             *)
  (* correspondence of l                                                     *)
  MG_X8D_SUBGOAL_THEN
   "!a. a IN group_carrier (x0nq_res_pic0 k N v red) \
        ==> ep (hecke_gen l) a = x0nq_res_hecke k N v red l a"
   (LABEL_TAC "eqa") THENL
   [USE_THEN "epi" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN GEN_TAC THEN
    DISCH_THEN(LABEL_TAC "yj") THEN
    USE_THEN "epe" (fun th -> USE_THEN "gl" (fun gl -> USE_THEN "yj"
      (fun yj -> SUBST1_TAC(SYM(MATCH_MP th (CONJ gl yj)))))) THEN
    USE_THEN "csp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "gin" (fun th -> USE_THEN "gx" (fun gx ->
    let ths = CONJUNCTS(MATCH_MP th gx) in
    LABEL_TAC "xj" (el 0 ths) THEN LABEL_TAC "fa" (el 1 ths) THEN
    LABEL_TAC "sa" (el 2 ths))) THEN
  USE_THEN "php" (fun th -> USE_THEN "pl" (fun pl -> USE_THEN "lq"
   (fun lq -> USE_THEN "xj" (fun xj -> USE_THEN "gx" (fun gx ->
      SUBST1_TAC(MATCH_MP th (CONJ pl (CONJ lq (CONJ xj gx))))))))) THEN
  USE_THEN "eqa" (fun th -> USE_THEN "fa" (fun fa -> USE_THEN "sa"
   (fun sa -> REWRITE_TAC[MATCH_MP th fa; MATCH_MP th sa]))));;

(* ========================================================================= *)
(* THE TRIVIAL PAIR UNDER THE HECKE ALGEBRA.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a prime l other than q the operator hecke_gen l maps a good class     *)
(* with trivial pair, of any order, to such a class (the correspondence of   *)
(* the tower: CURVE_COVER_CORRESPONDENCE_TORIC).                             *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GOOD_TORIC_HECKE_PRIME = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !l x. prime l /\ ~(l = q) /\
              x0nq_cover_good k k0 hq N q v red sp x /\
              x0nq_cover_pair k k0 hq N q v red sp mm xs x =
              (group_id (x0nq_res_pic0 k N v red),
               group_id (x0nq_res_pic0 k N v red))
              ==> x0nq_cover_good k k0 hq N q v red sp
                    (hecke_module_bar k0 hq (N * q) (hecke_gen l) x) /\
                  x0nq_cover_pair k k0 hq N q v red sp mm xs
                    (hecke_module_bar k0 hq (N * q) (hecke_gen l) x) =
                  (group_id (x0nq_res_pic0 k N v red),
                   group_id (x0nq_res_pic0 k N v red))`,
  let e9 = REWRITE_RULE[curve_cover_correspondence]
             CURVE_COVER_CORRESPONDENCE_TORIC in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "gin" o MATCH_MP X0NQ_COVER_GOOD_PAIR_IN) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "lq") (CONJUNCTS_THEN2 (LABEL_TAC "gx") (LABEL_TAC "xp")))) THEN
  USE_THEN "gin" (fun th -> USE_THEN "gx" (fun gx ->
    LABEL_TAC "xj" (CONJUNCT1(MATCH_MP th gx)))) THEN
  MG_X8D_SPECL_TAC ["k0"; "hq"; "N * q"; "l"; "x"] JZERO_HECKE_GEN_CLASS THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "set" MP_TAC THEN
    X0NQ_JOIN_SETTING_TAC THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
    USE_THEN "pq" (fun th -> MESON_TAC[th; PRIME_0]);
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "set" MP_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  X0NQ_TOWER_CORRESPONDENCE_TAC (fun corr ->
    MP_TAC(REWRITE_RULE
     [GSYM x0nq_cover_good; GSYM x0nq_cover_pair; GSYM x0nq_res_pic0]
     (MATCH_MP e9 corr))) THEN
  DISCH_THEN(MG_X8E_SPEC_THEN "x" MP_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke algebra maps the good classes with trivial pair to such         *)
(* classes: they are the kernel of the pair map on the good classes, a       *)
(* subgroup that every generator keeps.                                      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_TRIVIAL_PAIR_HECKE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !t x. t IN ring_carrier hecke_alg /\
              x0nq_cover_good k k0 hq N q v red sp x /\
              x0nq_cover_pair k k0 hq N q v red sp mm xs x =
              (group_id (x0nq_res_pic0 k N v red),
               group_id (x0nq_res_pic0 k N v red))
              ==> x0nq_cover_good k k0 hq N q v red sp
                    (hecke_module_bar k0 hq (N * q) t x) /\
                  x0nq_cover_pair k k0 hq N q v red sp mm xs
                    (hecke_module_bar k0 hq (N * q) t x) =
                  (group_id (x0nq_res_pic0 k N v red),
                   group_id (x0nq_res_pic0 k N v red))`,
  let ker = "{x | x0nq_cover_good k k0 hq N q v red sp x /\\ \
                  x0nq_cover_pair k k0 hq N q v red sp mm xs x = \
                  (group_id (x0nq_res_pic0 k N v red), \
                   group_id (x0nq_res_pic0 k N v red))}" in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (fun th ->
    let fs = CONJUNCTS(MATCH_MP X0NQ_COVER_GOOD_FACTS th) in
    LABEL_TAC "gsub" (el 0 fs) THEN LABEL_TAC "phom" (el 2 fs)) THEN
  USE_THEN "set" (LABEL_TAC "atq" o MATCH_MP X0NQ_GOOD_TORIC_HECKE_ATQ) THEN
  USE_THEN "set" (LABEL_TAC "atl" o MATCH_MP X0NQ_GOOD_TORIC_HECKE_PRIME) THEN
  (* the kernel of the pair map on the good classes is a subgroup *)
  MG_X8D_SUBGOAL_THEN (ker ^ " subgroup_of jzero k0 hq (N * q)")
   (LABEL_TAC "ksub") THENL
   [USE_THEN "phom" (MP_TAC o MATCH_MP SUBGROUP_OF_SUBGROUP_GENERATED_REV o
      MATCH_MP SUBGROUP_GROUP_KERNEL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "gsub" (fun th -> REWRITE_TAC
     [EXTENSION; group_kernel; IN_ELIM_THM; PROD_GROUP;
      GSYM x0nq_res_pic0;
      MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]);
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tt") (LABEL_TAC "xk")) THEN
  MG_X8D_SPECL_TAC
   ["jzero k0 hq (N * q)"; "hecke_module_bar k0 hq (N * q)"; ker; "t"; "x"]
   HECKE_ALG_SMUL_SUBGROUP_OF_FORALL_GEN THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (LABEL_TAC "yy")) THEN
  ASM_CASES_TAC `l = q:num` THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "atq" MATCH_MP_TAC THEN
    USE_THEN "yy" ACCEPT_TAC;
    USE_THEN "atl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE OPERATOR AT q ON THE GOOD CLASSES.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* hecke_gen q maps good classes to good classes. With w the Atkin-Lehner    *)
(* involution, U x + w x is the class of the pull back along the             *)
(* substitution of the push forward along the inclusion of a divisor of x;   *)
(* the push forward is a class y of J_0(N), the pull back of every class of  *)
(* J_0(N) is good (CURVE_COVER_CHART_PULLBACK_GOOD_PAIR), w x is good        *)
(* (CURVE_COVER_SWAP_KEEPS_GOOD), and the good classes are a group.          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_GOOD_HECKE_ATQ = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !x. x0nq_cover_good k k0 hq N q v red sp x
            ==> x0nq_cover_good k k0 hq N q v red sp
                  (hecke_module_bar k0 hq (N * q) (hecke_gen q) x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  X0NQ_HECKE_FACTS_TAC THEN USE_THEN "set" MP_TAC THEN
  X0NQ_JOIN_SETTING_TAC THEN
  SUBGOAL_THEN `hecke_gen q IN ring_carrier hecke_alg` (LABEL_TAC "gq") THENL
   [REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the Atkin-Lehner involution keeps the good classes, a group *)
  MG_X8D_SPECL_TAC
   ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red";
    "abv"; "sp"; "sppic"; "redbar"; "iota"; "w1";
    "r1"; "w2"; "r2"; "mm"; "adom"; "t1"; "t2";
    "qe"; "wd"; "xs"] X0NQ_SWAP_AUTOMORPHISM THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pe:num->num` (LABEL_TAC "asw" o CONJUNCT1)) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "asw" (fun aut ->
    let fold = REWRITE_RULE[GSYM x0nq_cover_good; GSYM jzero] in
    LABEL_TAC "kgw" (fold
      (MATCH_MP CURVE_COVER_SWAP_KEEPS_GOOD (CONJ cov aut))) THEN
    LABEL_TAC "gin" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_IN_PIC0 cov)) THEN
    LABEL_TAC "gmul" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_MUL cov)) THEN
    LABEL_TAC "ginv" (fold (MATCH_MP CURVE_COVER_GOOD_CLASS_INV cov)))) THEN
  REMOVE_THEN "asw" (K ALL_TAC) THEN
  (* the pull back of every class of J_0(N) is good *)
  X0NQ_ATQ_DEGENERACY_TAC (fun all ->
    let cs = CONJUNCTS all in
    LABEL_TAC "pgt" (REWRITE_RULE[GSYM x0nq_cover_good; GSYM jzero]
     (MATCH_MP CURVE_COVER_CHART_PULLBACK_GOOD_PAIR
       (end_itlist CONJ (map (fun i -> el i cs)
         [0; 1; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20]))))) THEN
  MG_X8D_SUBGOAL_THEN
   "!n. field_extension (k0,modular_function_field_bar k0 hq n) \
          (laurent_const k0)"
   (LABEL_TAC "mfb") THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  DISCH_THEN(LABEL_TAC "gx") THEN
  USE_THEN "gin" (fun th -> USE_THEN "gx" (LABEL_TAC "xj" o MATCH_MP th)) THEN
  USE_THEN "kgw" (fun th -> USE_THEN "gx" (LABEL_TAC "gw" o MATCH_MP th)) THEN
  USE_THEN "gin" (fun th -> USE_THEN "gw" (LABEL_TAC "wj" o MATCH_MP th)) THEN
  (* the push forward of x is a class of J_0(N) *)
  USE_THEN "fal" (fun fal -> MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
    rand(concl fal)] CURVE_PIC0_PUSHFORWARD_BASE)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[I_THM; FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[GROUP_HOMOMORPHISM] o
    CONJUNCT1) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`) THEN
  ASM_REWRITE_TAC[GSYM jzero] THEN DISCH_THEN(LABEL_TAC "yj") THEN
  (* U x + w x is the class of the pull back of the push forward *)
  MG_X8D_SPECL_TAC ["k0"; "hq"; "N"; "q"; "x"]
    HECKE_MODULE_BAR_SELF_ADD_ATKIN_LEHNER_SMUL THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HECKE_ALPHA_BETA_BAR] THEN
  DISCH_THEN(LABEL_TAC "uw") THEN
  (* a divisor of x and its push forward: divisors of degree 0 *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`;
    `x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   CURVE_PIC0_REPRESENTATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM jzero]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rd")
   (CONJUNCTS_THEN2 (LABEL_TAC "r0") (K ALL_TAC))) THEN
  (* the pull back of a class does not depend on the divisor *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `laurent_const (k0:B ring)`;
    `laurent_qexpand (k0:B ring) q`] CURVE_PIC0_PULLBACK_BASE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND_CONST]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `curve_divisor_pushforward
     (modular_function_field_bar (k0:B ring) hq N,
      modular_function_field_bar k0 hq (N * q)) I
     (@d. d IN (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool))` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [USE_THEN "fal" (fun fal ->
      let args =
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`; rand(concl fal);
        `@d. d IN (x:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)`]
      in
      MP_TAC(ISPECL args CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
      MP_TAC(ISPECL args CURVE_DIVISOR_PUSHFORWARD_DIVISOR)) THEN
    ASM_SIMP_TAC[I_O_ID; FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "br")] THEN
  (* so U x + w x is good *)
  USE_THEN "pgt" (fun th -> USE_THEN "yj" (fun yj ->
    MP_TAC(CONJUNCT1(MATCH_MP th yj)))) THEN
  REMOVE_THEN "br" (fun br -> REMOVE_THEN "uw" (fun uw ->
    REWRITE_TAC[br; GSYM uw])) THEN
  DISCH_THEN(LABEL_TAC "gm") THEN
  (* U x = (U x + w x) - w x *)
  SUBGOAL_THEN
   `hecke_module_bar (k0:B ring) hq (N * q) (hecke_gen q) x IN
    group_carrier (jzero k0 hq (N * q))`
  (LABEL_TAC "uj") THENL
   [USE_THEN "md" (fun md -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL md)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hecke_module_bar (k0:B ring) hq (N * q) (hecke_gen q) x =
    group_mul (jzero k0 hq (N * q))
     (group_mul (jzero k0 hq (N * q))
       (hecke_module_bar k0 hq (N * q) (hecke_gen q) x)
       (IMAGE (frag_extend (frag_of o IMAGE (atkin_lehner_bar k0 hq N q)))
          x))
     (group_inv (jzero k0 hq (N * q))
       (IMAGE (frag_extend (frag_of o IMAGE (atkin_lehner_bar k0 hq N q)))
          x))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  USE_THEN "gmul" MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "gm" ACCEPT_TAC;
    USE_THEN "ginv" MATCH_MP_TAC THEN USE_THEN "gw" ACCEPT_TAC]);;

the_interface := mg_x0inst_ssopen_saved_interface;;
type_invention_error := mg_x0inst_ssopen_saved_tie;;
