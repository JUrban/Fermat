(* ========================================================================= *)
(* The finite chart of the level N and a prolongation tuple.                 *)
(*                                                                           *)
(* Let v be a valuation subring of k0. The finite chart x0n_chart_fin k0 hq  *)
(* N v of the level N (FLT/mg_x0n_reduction.ml) is the set of the            *)
(* functions of X_0(N) over k0 that are integral over v[j].                  *)
(*   X0NQ_BFIN_IN_VALUATION_SUBRING  a valuation subring of the function     *)
(*       field of level N m over k0 that holds the constants of v and j      *)
(*       holds the finite chart (valuation subrings are integrally closed);  *)
(*   X0NQ_BFIN_FST_RESIDUE           for a prolongation tuple at the level   *)
(*       N q, the localized modular ring of the level N (in which the finite *)
(*       chart lies) is contained in the first valuation ring w1, and the    *)
(*       first residue iota o r1 is on it the reduction of coefficients      *)
(*       modular_red_loc_hom: an element of the localized ring is a quotient *)
(*       n / d of two series in j(q), j(q^N) over v with the reduction of d  *)
(*       not 0; the restriction of the first prolongation to the level N     *)
(*       (X0NQ_TUPLE_FST_RESTRICT_LEVEL) reduces n and d coefficientwise, so *)
(*       d is a unit of it and the residue of n / d is the quotient of the   *)
(*       reductions.                                                         *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
let mg_x0node_glue_bfin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_glue_level.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationsuptop.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/smoothcurves.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curveholomorphy.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvelocalplaces.ml";;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_integraldescent.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/fibremodelspresidue_state.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_real();; prioritize_num();;
(* Before the needs line of FLT/mg_x0n_reduction.ml stand the older files
   that it needs and that no earlier line loads, each behind the priority
   calls and the flag under which it is to be read; behind them the
   priorities and the flag are set back to those of this place. *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0model_fibres.ml";;
type_invention_error := true;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_phigencoeff.ml";;
type_invention_error := true;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_phigenlead.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/localfield_topology.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/padics_state.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_tateorigin.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/ecdivcomp.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/modcurve_ofj.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modcurve_x0gen.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "FLT/modcurve_jqncharzero.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "FLT/modcurve_package.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "FLT/modcurve_adjoindescent.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
needs "FLT/modcurve_bcfulldeg.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/valuation_dim.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/mg_x0model_chartbase.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_x0model_kronecker.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/mg_x0moduli_conj.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/ectorsgal.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/ectorsred.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/ecinertiared.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/ecmodeleq.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/curveplacealgclosed.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/ecofjplacered.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_phikronecker.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/mg_x0moduli_model.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/mg_tatevelu_sums.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_tatecoeffmap.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/mg_tatevelu_orbit.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/ecfrobzmul.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modredlockernelinv.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/modcurve_fmbasics.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/mg_x0model_gauss.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_x0bar_degree_over_j.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/modcurve_cosetslice.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/curvegoodred.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_x0model_strict_lib.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/mg_genus_level.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/modcurve_valltoneinf.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/mg_modpoly_symmetric.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
needs "FLT/mg_cover_one.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_cover_one_laws.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
needs "FLT/curvegoodplace.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0n_reduction.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := true;;

let mg_x0node_glue_bfin_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The finite chart lies in the valuation subrings that hold v and j         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_BFIN_IN_VALUATION_SUBRING = prove
 (`!(k0:B ring) (hq:real->B) N m v W b.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\
     valuation_subring k0 v /\
     valuation_subring (modular_function_field_bar k0 hq (N * m)) W /\
     (!a. a IN v ==> laurent_const k0 a IN W) /\
     modular_jq k0 IN W /\ b IN x0n_chart_fin k0 hq N v
     ==> b IN W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[x0n_chart_fin; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_jbar (k0:B ring) (hq:real->B) = modular_jq k0`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULAR_JBAR] THEN ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k0:B ring) IN
    ring_carrier(laurent_base_change (rational_field,k0) (hq:real->B)
                  (x0_function_field_full rational_field (N * m))) /\
    b IN ring_carrier(laurent_base_change (rational_field,k0) hq
                  (x0_function_field_full rational_field (N * m)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * m`]
        MODULAR_JBAR_IN_BASE_CHANGE) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[hecke_alpha_bar] HECKE_ALPHA_BAR_IN) THEN
      ASM_REWRITE_TAC[GSYM modular_function_field_bar]];
    ALL_TAC] THEN
  MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_IN THEN
  MAP_EVERY EXISTS_TAC
   [`modular_function_field_bar (k0:B ring) hq (N * m)`;
    `IMAGE (laurent_const (k0:B ring)) v UNION {modular_jq k0}`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
  ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    INTEGRAL_ELEMENT_SUBRING_GENERATED_SUBRING_TRANSFER o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBRING_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `a:B` THEN DISCH_TAC THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        REWRITE_TAC[IN_UNION] THEN
        SUBGOAL_THEN `(a:B) IN ring_carrier k0` ASSUME_TAC THENL
         [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[LAURENT_CONST; FUN_IN_IMAGE];
        UNDISCH_TAC
         `modular_jq (k0:B ring) IN
          ring_carrier(laurent_base_change (rational_field,k0) (hq:real->B)
                        (x0_function_field_full rational_field (N * m)))` THEN
        REWRITE_TAC[laurent_base_change]];
      UNDISCH_TAC
       `b IN ring_carrier(laurent_base_change (rational_field,k0:B ring)
                          (hq:real->B)
                          (x0_function_field_full rational_field (N * m)))`
      THEN REWRITE_TAC[laurent_base_change]];
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `integral_element
       (modular_affinebase_fin (k0:B ring) hq v,laurent_field k0) I
       (b:((1->num)->B)#((1->num)->B)->bool)` THEN
    REWRITE_TAC[MODULAR_AFFINEBASE_FIN; MODULAR_JBAR] THEN
    ASM_SIMP_TAC[MODULAR_JQ_COEFFEMB]]);;

(* ------------------------------------------------------------------------- *)
(* The first residue on the localized modular ring of the level N            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_BFIN_FST_RESIDUE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 b.
     field k0 /\ algebraic_extension(rational_field,k0) hq /\ field kr /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     IMAGE res v = ring_carrier kr /\ IMAGE red v = ring_carrier k /\
     prolongation_tuple k k0 hq q N v red (kr,res)
       (redbar,iota,(w1,r1),(w2,r2)) /\
     ~(N = 0) /\ valuation_subring k0 v /\ prime q /\ field k /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     b IN modular_localized (k0,k) v red N
     ==> b IN ring_carrier(modular_function_field_bar k0 hq N) /\
         b IN w1 /\
         iota (r1 b) = modular_red_loc_hom (k0,k) v red N b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 alg fkr hres ires ired pt nz vs pq fk hred bw" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hq") THENL
   [USE_THEN "alg" MP_TAC THEN
    SIMP_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` (LABEL_TAC "qnz") THENL
   [USE_THEN "pq" MP_TAC THEN MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  (* the first prolongation at the level N: a regular prolongation that      *)
  (* reduces the series over v coefficientwise                               *)
  MP_TAC(SPEC_ALL X0NQ_TUPLE_FST_RESTRICT_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rp") (LABEL_TAC "cf")) THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    LABEL_TAC "fl" (el 0 ths) THEN LABEL_TAC "rm" (el 11 ths)) THEN
  SUBGOAL_THEN `field(x0_function_field (k:A ring) N)` (LABEL_TAC "fx")
  THENL
   [REWRITE_TAC[x0_function_field] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  (* the localized ring: fractions of series over v *)
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "flk" (el 3 ths) THEN LABEL_TAC "mi" (el 5 ths) THEN
    LABEL_TAC "wx" (el 7 ths) THEN LABEL_TAC "rc" (el 9 ths) THEN
    LABEL_TAC "mc" (el 10 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (LABEL_TAC "mr"))) THEN
  SUBGOAL_THEN
   `(!x. x IN modular_localized (k0,k) v (red:B->A) N
         ==> x IN ring_carrier(modular_function_field_bar k0 hq N)) /\
    (!x. x IN modular_ring (k0:B ring) v N
         ==> x IN modular_localized (k0,k) v (red:B->A) N /\
             !i. laurent_coeff k0 i x IN v)`
  (CONJUNCTS_THEN2 (LABEL_TAC "wl") (LABEL_TAC "ml")) THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_FUNCTION_FIELD_BAR_EQ_MODULAR_FUNCTION_FIELD_C) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "wx" MP_TAC THEN REWRITE_TAC[SUBSET];
      X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "mr" (MP_TAC o
          SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        USE_THEN "mi" (MP_TAC o
          SPEC `x:((1->num)->B)#((1->num)->B)->bool` o
          REWRITE_RULE[SUBSET]) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
        SIMP_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "wl" (MP_TAC o SPEC `b:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "bw" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "bl")] THEN
  (* b = n / d with n, d series over v and the reduction of d not 0 *)
  USE_THEN "ex" (MP_TAC o SPEC `b:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "bw" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `d:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "nm") (CONJUNCTS_THEN2 (LABEL_TAC "dm")
       (CONJUNCTS_THEN2 (LABEL_TAC "dz") (LABEL_TAC "bd")))))) THEN
  (* n and d lie in the first prolongation, with coefficientwise residues *)
  SUBGOAL_THEN
   `!x. x IN modular_ring (k0:B ring) v N
        ==> x IN ring_carrier(modular_function_field_bar k0 hq N) /\
            x IN w1 /\
            x IN {y | y IN ring_carrier(modular_function_field_bar k0 hq N) /\
                      y IN w1} /\
            (iota:(((1->num)->C)#((1->num)->C)->bool)->
                  (((1->num)->A)#((1->num)->A)->bool)) (r1 x) =
            laurent_coeffmap (k0,k) (red:B->A) x`
  (LABEL_TAC "cr") THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "ml" (MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "wl" (MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "cf" (MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "cr" (MP_TAC o SPEC `n:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "nm" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nl") (CONJUNCTS_THEN2
   (LABEL_TAC "n1") (CONJUNCTS_THEN2 (LABEL_TAC "nw") (LABEL_TAC "nr")))) THEN
  USE_THEN "cr" (MP_TAC o SPEC `d:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "dm" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dl") (CONJUNCTS_THEN2
   (LABEL_TAC "d1") (CONJUNCTS_THEN2 (LABEL_TAC "dw") (LABEL_TAC "dr")))) THEN
  (* d is a unit of the first prolongation at the level N *)
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`; `laurent_const k o (red:B->A)`;
    `{y | y IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
          y IN w1}`;
    `(iota:(((1->num)->C)#((1->num)->C)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)) o
     (r1:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->C)#((1->num)->C)->bool))`;
    `d:((1->num)->B)#((1->num)->B)->bool`] CHART_FIBRE_REGPRO_UNIT) THEN
  ANTS_TAC THENL
   [USE_THEN "rp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "fx" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dw" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[o_THM] THEN USE_THEN "dr" SUBST1_TAC THEN
    USE_THEN "dz" MP_TAC THEN
    REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "dn")
   (CONJUNCTS_THEN2 (LABEL_TAC "di") (K ALL_TAC)))) THEN
  (* the operations of the function field are those of the series field *)
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar (k0:B ring) hq N) =
    ring_mul (laurent_field k0) /\
    ring_mul (x0_function_field (k:A ring) N) = ring_mul (laurent_field k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "m0") (LABEL_TAC "mk")) THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                x0_function_field; CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  (* b = n * (1 / d) lies in the first prolongation *)
  SUBGOAL_THEN
   `b IN {y | y IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
              y IN w1}`
  (LABEL_TAC "bp") THENL
   [SUBGOAL_THEN
     `b = ring_mul (modular_function_field_bar (k0:B ring) hq N) n
            (ring_inv (modular_function_field_bar k0 hq N) d)`
    SUBST1_TAC THENL
     [USE_THEN "bd" (SUBST1_TAC o SYM) THEN
      USE_THEN "m0" (fun th -> REWRITE_TAC[GSYM th]) THEN
      MP_TAC(ISPECL
       [`modular_function_field_bar (k0:B ring) hq N`;
        `b:((1->num)->B)#((1->num)->B)->bool`;
        `d:((1->num)->B)#((1->num)->B)->bool`]
       (prove
         (`!(l:D ring) x y.
              field l /\ x IN ring_carrier l /\ y IN ring_carrier l /\
              ~(y = ring_0 l)
              ==> x = ring_mul l (ring_mul l x y) (ring_inv l y)`,
          FIELD_TAC))) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "rm" (MP_TAC o SPECL
       [`n:((1->num)->B)#((1->num)->B)->bool`;
        `ring_inv (modular_function_field_bar (k0:B ring) hq N)
                  (d:((1->num)->B)#((1->num)->B)->bool)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "bp" (fun th ->
    REWRITE_TAC[REWRITE_RULE[IN_ELIM_THM] th]) THEN
  (* the residue of b times the reduction of d is the reduction of n *)
  USE_THEN "rm" (MP_TAC o SPECL
   [`b:((1->num)->B)#((1->num)->B)->bool`;
    `d:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  USE_THEN "m0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "mk" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "bd" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "nr" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "dr" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "e1" o SYM) THEN
  USE_THEN "fr" (MP_TAC o SPECL
   [`b:((1->num)->B)#((1->num)->B)->bool`;
    `n:((1->num)->B)#((1->num)->B)->bool`;
    `d:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "bl" MP_TAC THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    DISCH_THEN(LABEL_TAC "e2" o CONJUNCT2)] THEN
  (* cancel the reduction of d in the field of series over k *)
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field (k:A ring)`;
    `laurent_coeffmap (k0,k) (red:B->A)
       (d:((1->num)->B)#((1->num)->B)->bool)`] THEN
  USE_THEN "flk" (fun th ->
    REWRITE_TAC[MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN th]) THEN
  USE_THEN "dz" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "e1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "e2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "mc" (fun th -> USE_THEN "dm" (fun dm ->
    REWRITE_TAC[MATCH_MP th dm])) THEN
  CONJ_TAC THENL
   [USE_THEN "rp" (fun th ->
      MP_TAC(SPEC `b:((1->num)->B)#((1->num)->B)->bool`
       (el 5 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th))))) THEN
    USE_THEN "bp" (fun th -> REWRITE_TAC[th; o_THM]);
    USE_THEN "rc" (MP_TAC o SPEC `b:((1->num)->B)#((1->num)->B)->bool`) THEN
    USE_THEN "bw" (fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[x0_function_field] THEN
  SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_glue_bfin_saved_interface;;
type_invention_error := mg_x0node_glue_bfin_saved_tie;;
