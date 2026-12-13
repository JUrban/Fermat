(* ========================================================================= *)
(* THE SEMISTABLE SPECIALIZATION OF J_0(N q) AT A PRIME q NOT DIVIDING N:    *)
(* THE ROWS OF THE STRUCTURE IN THE SETTING.                                 *)
(*                                                                           *)
(* In the setting x0nq_join_setting (FLT/mg_x0inst_setting.ml) the           *)
(* clauses of x0nq_ss_rows (FLT/mg_x0inst_ss.ml), row by row, each from      *)
(* the theorem of the covering theory that gives it:                         *)
(*  - X0NQ_SS_ROW_NODES: the residue curve and the nodes (the facts of the   *)
(*    covering; the exchange of the two places of a node keeps the nodes     *)
(*    because the square of the Frobenius map fixes a supersingular place).  *)
(*  - X0NQ_SS_ROW_TORSION: a good class of order prime to q with trivial     *)
(*    specialization is trivial (CURVE_COVER_SP_TORSION).                    *)
(*  - X0NQ_SS_ROW_SP_EXTENSION: the specialization of the good classes       *)
(*    extends to a homomorphism of all classes (CURVE_COVER_SP_EXTENSION,    *)
(*    Pic0 of the residue curve being divisible).                            *)
(*  - X0NQ_SS_ROW_IO: the component group on the index set {e | e < mm} is   *)
(*    isomorphic to the one on the nodes with the width of the first place   *)
(*    (CHARACTER_COMPONENT_GROUP_TRANSPORT).                                 *)
(*  - X0NQ_SS_ROW_CHART_SP: the specialization of the covering of X_0(N) by  *)
(*    one chart is a homomorphism, one to one and onto on the torsion prime  *)
(*    to q.                                                                  *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_ssrows_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_atq.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_sp_extend.ml";;
type_invention_error := false;;
needs "FLT/mg_component_transport.ml";;
type_invention_error := false;;
needs "FLT/mg_ribet_jzero.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_descent.ml";;
type_invention_error := false;;
needs "FLT/mg_x0ss_cards.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_ss.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_swap_unit.ml";;
type_invention_error := true;;

let mg_x0inst_ssrows_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The residue curve and the nodes.                                          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_NODES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> field_extension (x0nq_res_consts k N v red,x0_function_field k N) I /\
        curve_has_principal_divisors
          (x0nq_res_consts k N v red,x0_function_field k N) I /\
        FINITE (x0nq_res_nodes k q N mm xs) /\
        (!s. s IN x0nq_res_nodes k q N mm xs
             ==> curve_place
                   (x0nq_res_consts k N v red,x0_function_field k N) I
                   (FST s) /\
                 curve_place
                   (x0nq_res_consts k N v red,x0_function_field k N) I
                   (SND s)) /\
        (!s. s IN x0nq_res_nodes k q N mm xs
             ==> curve_place_degree
                   (x0nq_res_consts k N v red,x0_function_field k N) I
                   (FST s) = 1 /\
                 curve_place_degree
                   (x0nq_res_consts k N v red,x0_function_field k N) I
                   (SND s) = 1) /\
        (!s. s IN x0nq_res_nodes k q N mm xs
             ==> (SND s,FST s) IN x0nq_res_nodes k q N mm xs)`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  REWRITE_TAC[x0nq_res_consts; x0nq_res_nodes; FINITE_CURVE_COVER_NODES] THEN
  USE_THEN "cov" (fun cov ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS cov) in
    REWRITE_TAC[el 8 ths; el 11 ths;
                MATCH_MP CURVE_COVER_NODES_PLACES cov]) THEN
  REWRITE_TAC[FORALL_IN_CURVE_COVER_NODES; IN_CURVE_COVER_NODES;
              PAIR_EQ] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  MG_X8D_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o REWRITE_RULE[] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  MG_X8D_SUBGOAL_THEN
   "xs e IN ss_places q N k /\\ \
    IMAGE (FST(arith_frob_c k q N)) (xs e) IN ss_places q N k"
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MG_X8D_SUBGOAL_THEN
   "?e'. e' < mm /\\ xs e' = IMAGE (FST(arith_frob_c k q N)) (xs e)"
   (X_CHOOSE_THEN `e':num` STRIP_ASSUME_TAC) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `e':num` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC X0_SS_PLACES_FROB_SQ_FIXED THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A good class of order prime to q with trivial specialization is trivial.  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_TORSION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> !x. x IN group_carrier (jzero k0 hq (N * q)) /\
            prime_to_torsion q (jzero k0 hq (N * q)) x /\
            x0nq_cover_good k k0 hq N q v red sp x /\
            x0nq_cover_sp k k0 hq N q v red sp mm xs x =
            group_id (x0nq_res_glued k N q v red mm xs)
            ==> x = group_id (jzero k0 hq (N * q))`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN GEN_TAC THEN
  REWRITE_TAC[prime_to_torsion; x0nq_cover_good; x0nq_cover_sp;
              x0nq_res_glued; jzero] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  MG_X8D_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"]
   X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `coprime(n:num,q)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  USE_THEN "cov" (fun cov -> MATCH_MP_TAC(MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SP_TORSION) cov)) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X0_FUNCTION_FIELD_OF_NUM_NONZERO THEN
  EXISTS_TAC `q:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The specialization of the good classes extends to all classes.            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_SP_EXTENSION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> ?spx. group_homomorphism
               (jzero k0 hq (N * q),x0nq_res_glued k N q v red mm xs) spx /\
              (!x. x0nq_cover_good k k0 hq N q v red sp x
                   ==> spx x = x0nq_cover_sp k k0 hq N q v red sp mm xs x)`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  REWRITE_TAC[x0nq_cover_good; x0nq_cover_sp; x0nq_res_glued; jzero] THEN
  USE_THEN "cov" (fun cov -> MATCH_MP_TAC(MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_COVER_SP_EXTENSION) cov)) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "one" (fun one -> MP_TAC(SPEC `n:num` (MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] CURVE_CHART_RESIDUE_PIC0_DIVISIBLE)
    one))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "alg" (fun th -> REWRITE_TAC
     [MATCH_MP RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD th]);
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The component group over the nodes.                                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_IO = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> ?io. group_isomorphism
              (FST (character_component_group {e | e < mm} wd),
               FST (character_component_group
                      (x0nq_res_nodes k q N mm xs)
                      (\s. place_width_char k q N (FST s)))) io`,
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  REWRITE_TAC[x0nq_res_nodes] THEN
  MATCH_MP_TAC CHARACTER_COMPONENT_GROUP_TRANSPORT THEN
  MG_X8D_EXISTS_TAC
   "\\e:num. (xs e,IMAGE (FST(arith_frob_c k q N)) (xs e))" THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; IN_CURVE_COVER_NODES;
              PAIR_EQ; FST] THEN
  USE_THEN "cov" (STRIP_ASSUME_TAC o REWRITE_RULE[] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN EXISTS_TAC `e:num` THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MESON_TAC[];
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "adm" (fun th -> FIRST_ASSUM(fun a ->
      REWRITE_TAC[MATCH_MP th a]))]);;

(* ------------------------------------------------------------------------- *)
(* The specialization of the covering of X_0(N) by one chart: a              *)
(* homomorphism, one to one and onto on the torsion prime to q (the lift of  *)
(* a class killed by n, X0NQ_LIFT_FACTS).                                    *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_CHART_SP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> group_homomorphism (jzero k0 hq N,x0nq_res_pic0 k N v red)
          (x0nq_chart_sp k0 hq N sp) /\
        (!y. y IN group_carrier (jzero k0 hq N) /\
             prime_to_torsion q (jzero k0 hq N) y /\
             x0nq_chart_sp k0 hq N sp y = group_id (x0nq_res_pic0 k N v red)
             ==> y = group_id (jzero k0 hq N)) /\
        (!c. c IN group_carrier (x0nq_res_pic0 k N v red) /\
             prime_to_torsion q (x0nq_res_pic0 k N v red) c
             ==> ?y. y IN group_carrier (jzero k0 hq N) /\
                     prime_to_torsion q (jzero k0 hq N) y /\
                     x0nq_chart_sp k0 hq N sp y = c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "lift" (MATCH_MP X0NQ_LIFT_FACTS th) THEN MP_TAC th) THEN
  X0NQ_JOIN_SETTING_TAC THEN
  SUBGOAL_THEN `!n. ~(q divides n) ==> coprime(n:num,q)`
  (LABEL_TAC "cop") THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[prime_to_torsion] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[x0nq_res_pic0; x0nq_chart_sp; jzero] THEN
    USE_THEN "one" (ACCEPT_TAC o MATCH_MP CURVE_CHART_SP_HOMOMORPHISM);
    GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yc") (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 (LABEL_TAC "n0")
       (CONJUNCTS_THEN2 (LABEL_TAC "nq") (LABEL_TAC "yn"))))
     (LABEL_TAC "ys"))) THEN
    USE_THEN "lift" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL
     [USE_THEN "cop" MATCH_MP_TAC THEN USE_THEN "nq" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      USE_THEN "yc" (fun a -> USE_THEN "yn" (fun b ->
        MP_TAC(MATCH_MP (CONJUNCT1(CONJUNCT2 th)) (CONJ a b)))) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
    USE_THEN "ys" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cc")
     (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 (LABEL_TAC "n0")
       (CONJUNCTS_THEN2 (LABEL_TAC "nq") (LABEL_TAC "cn"))))) THEN
    USE_THEN "lift" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL
     [USE_THEN "cop" MATCH_MP_TAC THEN USE_THEN "nq" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      USE_THEN "cc" (fun a -> USE_THEN "cn" (fun b ->
        STRIP_ASSUME_TAC(MATCH_MP (CONJUNCT1 th) (CONJ a b))))) THEN
    MG_X8D_EXISTS_TAC "x0nq_lift k0 hq N sp n c" THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The component map on the classes fixed by the inertia group: a            *)
(* homomorphism into the component group, with the good classes as its       *)
(* kernel (CURVE_COVER_COMPONENT_HOMOMORPHISM for the pairs of the inertia   *)
(* group: they are inertial maps of the covering, a fixed class has a fixed  *)
(* divisor, and the parameters of the annuli are fixed).                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SS_ROW_COMP = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
   redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
    x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota w1 r1
      w2 r2 mm adom t1 t2 qe wd xs
    ==> group_homomorphism
          (subgroup_generated (jzero k0 hq (N * q))
             (x0nq_inertia_fixed k0 hq N q v m),
           FST (character_component_group {e | e < mm} wd))
          (x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd) /\
        (!x. x IN x0nq_inertia_fixed k0 hq N q v m
             ==> x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd x IN
                 group_carrier
                   (FST (character_component_group {e | e < mm} wd))) /\
        (!x. x IN x0nq_inertia_fixed k0 hq N q v m
             ==> (x0nq_cover_comp k k0 hq N q v red abv sp mm adom t1 wd x =
                  group_id
                    (FST (character_component_group {e | e < mm} wd)) <=>
                  x0nq_cover_good k k0 hq N q v red sp x))`,
  let ch = GEN_ALL(MATCH_MP
    (TAUT `(a /\ b /\ c /\ d ==> e) ==> a ==> b /\ c /\ d ==> e`)
    (SPEC_ALL CURVE_COVER_COMPONENT_HOMOMORPHISM))
  and op = GEN_ALL(MATCH_MP
    (TAUT `(a /\ b ==> d) ==> a ==> b ==> d`)
    (SPEC_ALL CURVE_COVER_ORBITS_OF_PARAMETERS))
  and igt =
   `{(laurent_coeffmap (k0:B ring,k0) sg,sg) | sg |
     sg IN group_carrier(inertia_group (rational_field,k0) (hq:real->B)
                           (subring_generated k0 v) m)}` in
  let (inert_tac:tactic) =
    REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN GEN_TAC THEN DISCH_TAC THEN
    MG_X8D_SPECL_TAC
     ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "abv"; "sp"; "sppic";
      "k"; "red"; "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "mm"; "adom";
      "xs"; "\\e. IMAGE (FST(arith_frob_c k q N)) (xs e)"; "sg"]
     X0NQ_INERTIA_AUTOMORPHISM THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC] in
  REPEAT GEN_TAC THEN X0NQ_JOIN_SETTING_TAC THEN
  REWRITE_TAC[x0nq_cover_good; x0nq_cover_comp; x0nq_inertia_fixed;
              jzero] THEN
  USE_THEN "cov" (fun cov -> MP_TAC(ISPEC igt (MATCH_MP ch cov))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [inert_tac; ALL_TAC] THEN
    CONJ_TAC THENL
     [(* a class fixed by the pairs has a divisor fixed by them *)
      GEN_TAC THEN STRIP_TAC THEN
      MG_X8D_SPECL_TAC ["k0"; "hq"; "N"; "q"; "v"; "m"; "x"]
       X0NQ_INERTIA_DESCENT THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      (* the logarithmic sums of the divisors fixed by the pairs *)
      USE_THEN "cov" (fun cov -> MP_TAC(ISPEC igt (MATCH_MP op cov))) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      REPEAT CONJ_TAC THENL
       [inert_tac;
        MG_X8D_SPECL_TAC ["k"; "k0"; "hq"; "q"; "v"; "m"; "red"]
         X0NQ_INERTIA_BASE THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
        REWRITE_TAC[IN_ELIM_THM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "inf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[X0NQ_INERTIA_PAIRS_FORALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hm") (LABEL_TAC "kr")) THEN
  CONJ_TAC THENL [USE_THEN "hm" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "kr" ACCEPT_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  USE_THEN "hm" (MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

the_interface := mg_x0inst_ssrows_saved_interface;;
type_invention_error := mg_x0inst_ssrows_saved_tie;;
