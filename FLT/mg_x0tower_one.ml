(* ========================================================================= *)
(* THE CHARTS OF X_0(N) AND X_0(N l) AT A PRIME q NOT DIVIDING N l ARE       *)
(* COMPATIBLE ALONG THE TWO DEGENERACY MAPS OF A PRIME l OTHER THAN q.       *)
(*                                                                           *)
(* For a valuation ring v over q of an algebraically closed field k0         *)
(* algebraic over the rationals, with residue field k, the localized         *)
(* modular ring of a level M prime to q, with the reduction of coefficients, *)
(* is the chart of a covering of X_0(M) with one component. If it is one at  *)
(* the levels N and N l, at any place maps, then the inclusion of the        *)
(* function fields and the substitution q -> q^l of q-expansions are         *)
(* morphisms of charts over the same two maps of the residue curves: they    *)
(* carry integers to integers compatibly with the reductions, and the place  *)
(* maps commute with the restrictions of places (X0N_TOWER_ONE).             *)
(*                                                                           *)
(* The integers are those of FLT/mg_x0model_gauss_chart.ml; the place        *)
(* clauses follow by the theorem of FLT/mg_cover_corr_one_char0.ml           *)
(* from the degrees, by the theorems on the residue maps of                  *)
(* FLT/mg_x0tower_residue.ml (in characteristic q the function field of      *)
(* a level prime to q is the full field; the degrees of the full fields of   *)
(* the levels N l over N along both maps).                                   *)
(*                                                                           *)
(* The text is priority-robust (numerals read as natural numbers); the       *)
(* interface and type_invention_error are restored at the end.               *)
(* ========================================================================= *)

let mg_x0tower_one_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_corr_one.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cover_one.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/mg_x0tower_residue.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_gauss_chart.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_cover_corr_one_char0.ml";;
type_invention_error := true;;

let mg_x0tower_one_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* For primes q and l, l other than q, N prime to q, and any place maps sp   *)
(* and sp' for which the localized modular rings of the levels N and N l     *)
(* are coverings with one component of X_0(N) and X_0(N l) at q: the         *)
(* inclusion of the function fields and the substitution q -> q^l are        *)
(* morphisms of the two charts over the same maps of the residue curves.     *)
(* The prime l may divide N. (The residue maps are finite and separable and  *)
(* have the degrees of the maps over k0: both degrees times psi(N) are       *)
(* psi(N l).)                                                                *)
(* ------------------------------------------------------------------------- *)

let X0N_TOWER_ONE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q l v m (red:B->A) abv
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sp':((((1->num)->B)#((1->num)->B)->bool)->bool)->
         ((((1->num)->A)#((1->num)->A)->bool)->bool)).
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        absolute_value k0 abv /\
        (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1)) /\
        prime l /\ ~(l = q) /\
        curve_one_component_covering
          (k0,modular_function_field_bar k0 hq N) (laurent_const k0)
          (v,abv) (x0_function_field k N,laurent_const k o red)
          (modular_localized (k0,k) v red N,
           modular_red_loc_hom (k0,k) v red N)
          ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                            (laurent_const k0) W},sp) /\
        curve_one_component_covering
          (k0,modular_function_field_bar k0 hq (N * l)) (laurent_const k0)
          (v,abv) (x0_function_field k (N * l),laurent_const k o red)
          (modular_localized (k0,k) v red (N * l),
           modular_red_loc_hom (k0,k) v red (N * l))
          ({W | curve_place (k0,modular_function_field_bar k0 hq (N * l))
                            (laurent_const k0) W},sp')
        ==> component_chart_morphism
              (modular_function_field_bar k0 hq N,x0_function_field k N)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)
              (modular_localized (k0,k) v red (N * l),
               modular_red_loc_hom (k0,k) v red (N * l))
              ({W | curve_place
                     (k0,modular_function_field_bar k0 hq (N * l))
                     (laurent_const k0) W},sp')
              (I,I) /\
            component_chart_morphism
              (modular_function_field_bar k0 hq N,x0_function_field k N)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)
              (modular_localized (k0,k) v red (N * l),
               modular_red_loc_hom (k0,k) v red (N * l))
              ({W | curve_place
                     (k0,modular_function_field_bar k0 hq (N * l))
                     (laurent_const k0) W},sp')
              (laurent_qexpand k0 l,laurent_qexpand k l)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg pq n0 qn vl fk hr im ker av ub pl lq cov cov'" THEN
  (* the base *)
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `v:B->bool`; `m:B->bool`; `red:B->A`] X0N_BASE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "hq" (el 0 ths) THEN LABEL_TAC "vs" (el 1 ths) THEN
    LABEL_TAC "chk" (el 2 ths) THEN LABEL_TAC "ack" (el 3 ths)) THEN
  SUBGOAL_THEN `ring_char (k0:B ring) = 0` (LABEL_TAC "ch0") THENL
   [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [USE_THEN "alg" MP_TAC THEN
      SIMP_TAC[algebraic_extension; field_extension];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 0)` (LABEL_TAC "l0") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "pl" MP_TAC THEN
    REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * l = 0)` (LABEL_TAC "nl") THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  (* the integers: the chart of the level N l is a regular prolongation *)
  USE_THEN "cov'" (MP_TAC o MATCH_MP CURVE_ONE_COMPONENT_COVERING_FACTS) THEN
  DISCH_THEN(fun th -> LABEL_TAC "rp'" (el 5 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!f. f IN modular_localized (k0:B ring,k:A ring) v red N
        ==> f IN modular_localized (k0,k) v red (N * l) /\
            modular_red_loc_hom (k0,k) v red (N * l) f =
            modular_red_loc_hom (k0,k) v red N f /\
            laurent_qexpand k0 l f IN
            modular_localized (k0,k) v red (N * l) /\
            modular_red_loc_hom (k0,k) v red (N * l)
              (laurent_qexpand k0 l f) =
            laurent_qexpand k l (modular_red_loc_hom (k0,k) v red N f)`
  (LABEL_TAC "rg") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC X0N_TOWER_ONE_INTEGERS THEN
    EXISTS_TAC `hq:real->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the residue maps: finite, separable *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `l:num`]
    X0NQ_TOWER_RESIDUE_MAPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fi") (CONJUNCTS_THEN2
    (LABEL_TAC "si") (CONJUNCTS_THEN2 (LABEL_TAC "fq") (LABEL_TAC "sq")))) THEN
  (* the degrees: both times psi(N) are psi(N l) *)
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; `l:num`]
    X0NQ_TOWER_RESIDUE_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ri") (LABEL_TAC "rq")) THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `l:num`]
    X0NQ_TOWER_BASE_DEGREES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bi") (LABEL_TAC "bq")) THEN
  SUBGOAL_THEN `~(dedekind_psi N = 0)` (LABEL_TAC "ps") THENL
   [MP_TAC(SPEC `N:num` DEDEKIND_PSI_POS) THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree
     (x0_function_field (k:A ring) N,x0_function_field k (N * l)) I =
    extension_degree
     (modular_function_field_bar (k0:B ring) hq N,
      modular_function_field_bar k0 hq (N * l)) I /\
    extension_degree
     (x0_function_field k N,x0_function_field k (N * l))
     (laurent_qexpand k l) =
    extension_degree
     (modular_function_field_bar k0 hq N,
      modular_function_field_bar k0 hq (N * l)) (laurent_qexpand k0 l)`
  (CONJUNCTS_THEN2 (LABEL_TAC "dgi") (LABEL_TAC "dgq")) THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(MESON[EQ_MULT_RCANCEL]
     `!(a:num) b c p. ~(p = 0) /\ a * p = c /\ b * p = c ==> a = b`) THEN
    MAP_EVERY EXISTS_TAC [`dedekind_psi (N * l)`; `dedekind_psi N`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the two maps over k0 are finite *)
  SUBGOAL_THEN
   `finite_extension
     (modular_function_field_bar (k0:B ring) hq N,
      modular_function_field_bar k0 hq (N * l)) I /\
    finite_extension
     (modular_function_field_bar k0 hq N,
      modular_function_field_bar k0 hq (N * l)) (laurent_qexpand k0 l)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fai") (LABEL_TAC "faq")) THENL
   [SUBGOAL_THEN
     `I = hecke_alpha_bar (k0:B ring) N l /\
      laurent_qexpand k0 l = hecke_beta_bar k0 N l`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; hecke_alpha_bar; hecke_beta_bar; I_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME;
                 FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
    ALL_TAC] THEN
  (* the two morphisms of charts (the type of the constants of the general *)
  (* theorem does not occur in its conclusion: it is set here) *)
  CONJ_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:A`; `:X`,`:B`]
    CURVE_ONE_COMPONENT_COVERING_CHART_MORPHISM_CHAR0) THEN
  MAP_EVERY EXISTS_TAC
   [`k0:B ring`; `laurent_const (k0:B ring)`; `v:B->bool`; `abv:B->real`;
    `laurent_const (k:A ring) o (red:B->A)`;
    `modular_function_field_bar (k0:B ring) hq (N * l)`;
    `laurent_const (k0:B ring)`;
    `x0_function_field (k:A ring) (N * l)`;
    `laurent_const (k:A ring) o (red:B->A)`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ch0" ACCEPT_TAC;
    USE_THEN "cov" ACCEPT_TAC;
    USE_THEN "cov'" ACCEPT_TAC;
    USE_THEN "fai" ACCEPT_TAC;
    REWRITE_TAC[I_THM];
    USE_THEN "fi" ACCEPT_TAC;
    USE_THEN "si" ACCEPT_TAC;
    REWRITE_TAC[I_THM] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rg" (fun rg ->
      MP_TAC(MATCH_MP rg th))) THEN
    SIMP_TAC[];
    USE_THEN "dgi" ACCEPT_TAC;
    USE_THEN "ch0" ACCEPT_TAC;
    USE_THEN "cov" ACCEPT_TAC;
    USE_THEN "cov'" ACCEPT_TAC;
    USE_THEN "faq" ACCEPT_TAC;
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LAURENT_QEXPAND_CONST THEN
    ASM_REWRITE_TAC[];
    USE_THEN "fq" ACCEPT_TAC;
    USE_THEN "sq" ACCEPT_TAC;
    GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rg" (fun rg ->
      MP_TAC(MATCH_MP rg th))) THEN
    SIMP_TAC[];
    USE_THEN "dgq" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0tower_one_saved_interface;;
type_invention_error := mg_x0tower_one_saved_tie;;
