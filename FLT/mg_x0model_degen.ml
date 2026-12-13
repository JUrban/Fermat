(* ========================================================================= *)
(* THE TWO DEGENERACY MAPS FROM X_0(N q) TO X_0(N) AT A PRIME q NOT DIVIDING *)
(* N AS MORPHISMS OF CHARTS.                                                 *)
(*                                                                           *)
(* Over an algebraically closed field k0 algebraic over the rationals, with  *)
(* a valuation ring v over q and residue field (k,red): the function field   *)
(* of X_0(N) maps to that of X_0(N q) by the inclusion hecke_alpha_bar k0 N  *)
(* q and by the substitution of q-expansions hecke_beta_bar k0 N q (q goes   *)
(* to q^q). The chart of the level N is the localized modular ring with the  *)
(* reduction of coefficients (FLT/mg_x0model_gauss.ml), on all places        *)
(* with the place map sp of a place specialization; the two charts of the    *)
(* level N q are the prolongations (w1,iota o r1), (w2,iota o r2) of a       *)
(* prolongation tuple, on the places of strict first (second) kind together  *)
(* with x0nq_fixed_dom_fst (_snd) of FLT/mg_x0model_fullcharts.ml, with      *)
(* the first (second) reduction as place map.                                *)
(*                                                                           *)
(*   X0N_DEGENERACY_CHART_MORPHISMS: four morphisms of charts                *)
(*   (component_chart_morphism of FLT/mg_cover_corr_defs.ml) from the        *)
(*   chart of the level N: to the first chart along the inclusion with the   *)
(*   identity on residues; to the second chart along the substitution with   *)
(*   the identity; to the second chart along the inclusion with Frobenius    *)
(*   laurent_qexpand k q on residues; to the first chart along the           *)
(*   substitution with Frobenius.                                            *)
(*                                                                           *)
(* The chart of the level N is named: a regular prolongation of v to the     *)
(* field of level N with residue field X_0(N) over k is not unique, and the  *)
(* statement fails for another one (at N = 1 the Gauss ring in the variable  *)
(* q j).                                                                     *)
(*                                                                           *)
(* How the proof goes.                                                       *)
(*  1. X0N_ATKIN_LEHNER_BAR_SWAP: the Atkin-Lehner involution of the level   *)
(*     N q carries the inclusion to the substitution and back (by the        *)
(*     existence of an Atkin-Lehner automorphism over the rationals:         *)
(*     FLT/modcurve_atkinlehnerexists.ml).                                   *)
(*  2. X0N_TUPLE_FRACTION: on the field of level N q the ring w1 is the      *)
(*     localized modular ring of level N q and iota o r1 is its reduction;   *)
(*     the series with coefficients in v lie in it and reduce by their       *)
(*     coefficients (X0N_GAUSS_INTEGRAL_SERIES); so a fraction r / s of such *)
(*     series, the reduction of s not 0, lies in w1 with residue the         *)
(*     quotient of the reductions. No clause on the residue field of the     *)
(*     tuple is used beyond the tuple itself.                                *)
(*  3. X0N_DEGENERACY_INTEGERS_FST, _SND: the integers of the four           *)
(*     morphisms. A function of the localized ring of level N is r / s with  *)
(*     r, s in the modular ring; the substitution maps series with           *)
(*     coefficients in v to such series and commutes with the reduction of   *)
(*     coefficients; w2 is w1 after the involution.                          *)
(*  4. X0N_DEGENERACY_PLACES: the restrictions of a place of level N q are   *)
(*     places of level N; one of its two reductions is Frobenius of the      *)
(*     other (the law d1), and Frobenius is one to one on places, so a       *)
(*     reduction fixed by Frobenius twice determines the other               *)
(*     (X0N_FROBENIUS_PAIR_ON_PLACES): this is the place clause on the       *)
(*     parts x0nq_fixed_dom_fst, _snd; on the strict places it is their      *)
(*     definition.                                                           *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_degen_saved_tie = !type_invention_error;;
(* The needs lines. The file of the one-chart covering comes first (it reads *)
(* the covering vocabulary before the files of the model); then the          *)
(* vocabulary of chart morphisms, the file with the domains of the two       *)
(* charts, and the homes of the theorems of the tree that the proofs cite,   *)
(* each file read under the numeral priorities of its own fresh load.        *)
type_invention_error := false;;
needs "FLT/mg_x0model_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_corr_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_fullcharts.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeswap.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "Elliptic/ectatepar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckefibregeom.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_lambdacoeffred.ml";;
type_invention_error := false;;
needs "FLT/jonediamondaut.ml";;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_x0model_degen_saved_interface = !the_interface;;
prioritize_num();;
(* ========================================================================= *)
(* 1. THE ATKIN-LEHNER INVOLUTION SWAPS THE TWO DEGENERACY MAPS.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For q prime not dividing N the Atkin-Lehner involution of the function    *)
(* field of level N q over k0 carries the inclusion of the level N to the    *)
(* substitution of q-expansions and back: it is the base change of an        *)
(* Atkin-Lehner automorphism over the rationals, which swaps j(q^d) and      *)
(* j(q^(d q)) for the divisors d of N, and a ring homomorphism of the        *)
(* function field of level N is determined by its values on the constants    *)
(* and on these.                                                             *)
(* ------------------------------------------------------------------------- *)

let X0N_ATKIN_LEHNER_BAR_SWAP = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N)
        ==> (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                 ==> atkin_lehner_bar k0 hq N q (hecke_alpha_bar k0 N q x) =
                     hecke_beta_bar k0 N q x) /\
            (!x. x IN ring_carrier(modular_function_field_bar k0 hq N)
                 ==> atkin_lehner_bar k0 hq N q (hecke_beta_bar k0 N q x) =
                     hecke_alpha_bar k0 N q x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[modular_function_field_bar] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  (* the involution over the rationals is an Atkin-Lehner automorphism *)
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(REWRITE_RULE
     [GSYM(REWRITE_RULE[th]
            (SPECL [`N:num`; `q:num`] ATKIN_LEHNER_INVOLUTION_FULL))]
     (SELECT_RULE th))) THEN
  (* its base change t *)
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`;
    `x0_function_field_full rational_field (N * q)`;
    `atkin_lehner_involution_full N q`] BASE_CHANGE_AUT_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[x0_function_field_full] THEN
      MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
      SIMP_TAC[LAURENT_FIELD; FIELD_RATIONAL_FIELD];
      UNDISCH_TAC
       `atkin_lehner_involution_full N q IN
        group_carrier
         (galois_group
           (rational_field,x0_function_field_full rational_field (N * q))
           (laurent_const rational_field))` THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; x0_function_field_full;
                  SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ATKIN_LEHNER_BAR] THEN
  ABBREV_TAC `t = atkin_lehner_bar (k0:B ring) hq N q` THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD] THEN
  REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(laurent_field(k0:B ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(x0_function_field_full (k0:B ring) N) SUBSET
    ring_carrier(x0_function_field_full k0 (N * q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
      HECKE_ALPHA_BAR_IN) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD;
                 hecke_alpha_bar; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(x0_function_field_full (k0:B ring) N)
        ==> hecke_beta_bar k0 N q x IN
            ring_carrier(x0_function_field_full k0 (N * q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
      HECKE_BETA_BAR_IN) THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full (k0:B ring) (N * q),
                      x0_function_field_full k0 (N * q)) t`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u SUBSET ring_carrier(x0_function_field_full (k0:B ring) (N * q))
        ==> ring_homomorphism(subring_generated (laurent_field k0) u,
                              laurent_field k0) t`
  (LABEL_TAC "tu") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_ENDO_RESTRICT THEN
    EXISTS_TAC
     `ring_carrier(x0_function_field_full (k0:B ring) (N * q))` THEN
    REWRITE_TAC[GSYM X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(x0_function_field_full (k0:B ring) N,laurent_field k0)
                     (hecke_beta_bar k0 N q)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `hecke_beta_bar (k0:B ring) N q = laurent_qexpand k0 q`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; hecke_beta_bar]; ALL_TAC] THEN
    ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QEXPAND];
    ALL_TAC] THEN
  (* the swap on the generators j(q^d), d dividing N *)
  SUBGOAL_THEN
   `!d. ~(d = 0) /\ d divides N
        ==> t(laurent_qexpand k0 d (modular_jq (k0:B ring))) =
            laurent_qexpand k0 (d * q) (modular_jq k0) /\
            t(laurent_qexpand k0 (d * q) (modular_jq k0)) =
            laurent_qexpand k0 d (modular_jq k0)`
  (LABEL_TAC "sw") THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC BASE_CHANGE_AUT_ATKIN_LEHNER_SWAP THEN
    MAP_EVERY EXISTS_TAC
     [`hq:real->B`; `N:num`; `atkin_lehner_involution_full N q`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_alpha_bar] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k0:B ring`; `N:num`; `laurent_field(k0:B ring)`]
      X0_FUNCTION_FIELD_FULL_HOM_EXT_FIELD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      USE_THEN "tu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST];
      X_GEN_TAC `d:num` THEN STRIP_TAC THEN
      USE_THEN "sw" (MP_TAC o SPEC `d:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
      ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `N:num`; `laurent_field(k0:B ring)`;
    `(t:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)) o hecke_beta_bar k0 N q`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->B)#((1->num)->B)->bool)`]
    X0_FUNCTION_FIELD_FULL_HOM_EXT_FIELD) THEN
  REWRITE_TAC[o_THM; I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `x0_function_field_full (k0:B ring) (N * q)` THEN
    CONJ_TAC THENL
     [SUBST1_TAC(ISPECL [`k0:B ring`; `N * q`]
        X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
      REWRITE_TAC[GSYM X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
      USE_THEN "tu" MATCH_MP_TAC THEN REWRITE_TAC[SUBSET_REFL]];
    ONCE_REWRITE_TAC[X0_FUNCTION_FIELD_FULL_SUBRING_GENERATED] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_HOMOMORPHISM_I];
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_CONST];
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    USE_THEN "sw" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[hecke_beta_bar; LAURENT_QEXPAND_QEXPAND; MODULAR_JQ] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 2. THE FIRST CHART OF A PROLONGATION TUPLE ON INTEGRAL SERIES.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* On a series with coefficients in v that lies in the localized modular     *)
(* ring, the reduction of the ring is the reduction of the coefficients.     *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_INTEGRAL_SERIES = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) M y.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(M = 0) /\
        y IN laurent_integral_coeffs k0 v /\
        y IN modular_localized (k0,k) v red M
        ==> modular_red_loc_hom (k0,k) v red M y =
            laurent_coeffmap (k0,k) red y`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs fk hr nm yi yw" THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `M:num`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `M:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (K ALL_TAC))) THEN
  REMOVE_THEN "ex" (MP_TAC o SPEC `y:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `y IN ring_carrier(laurent_field (k0:B ring)) /\
    s IN laurent_integral_coeffs k0 v /\
    laurent_coeffmap (k0,k) (red:B->A) y IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "yi" MP_TAC THEN
      REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN SIMP_TAC[];
      UNDISCH_TAC
       `modular_ring (k0:B ring) v M SUBSET laurent_integral_coeffs k0 v` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                     `y:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_COEFFMAP_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "fr" (MP_TAC o SPECL
   [`y:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                 `y:((1->num)->B)#((1->num)->B)->bool`;
                 `s:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field (k:A ring)`;
    `laurent_coeffmap (k0:B ring,k:A ring) red
       (s:((1->num)->B)#((1->num)->B)->bool)`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  UNDISCH_TAC
   `!f. f IN modular_localized (k0:B ring,k:A ring) v red M
        ==> modular_red_loc_hom (k0,k) v red M f IN
            ring_carrier(x0_function_field k M)` THEN
  DISCH_THEN(MP_TAC o SPEC `y:((1->num)->B)#((1->num)->B)->bool`) THEN
  ASM_REWRITE_TAC[x0_function_field] THEN
  MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The first chart of a prolongation tuple on a fraction of integral series. *)
(* If g * s = r in the function field of level N q, where r and s have       *)
(* coefficients in v and the reduction of s is not 0, then g lies in w1 and  *)
(* in the localized modular ring of level N q, and the residue of g times    *)
(* the reduction of s is the reduction of r. (The series with coefficients   *)
(* in v lie in w1, where w1 is the localized ring and iota o r1 is its       *)
(* reduction; s is a unit of w1 since its residue is not 0.)                 *)
(* ------------------------------------------------------------------------- *)

let X0N_TUPLE_FRACTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 g r s.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ~(N = 0) /\ ~(q = 0) /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        g IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
        r IN laurent_integral_coeffs k0 v /\
        r IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
        s IN laurent_integral_coeffs k0 v /\
        s IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
        ~(laurent_coeffmap (k0,k) red s = ring_0(laurent_field k)) /\
        ring_mul (laurent_field k0) g s = r
        ==> g IN w1 /\
            g IN modular_localized (k0,k) v red (N * q) /\
            iota(r1 g) IN ring_carrier(laurent_field k) /\
            ring_mul (laurent_field k) (iota(r1 g))
                     (laurent_coeffmap (k0,k) red s) =
            laurent_coeffmap (k0,k) red r`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "vs fk hr nn nq tu gc ri rc si sc rs eq" THEN
  SUBGOAL_THEN `~(N * q = 0)` (LABEL_TAC "nm") THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  USE_THEN "tu" (MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "io" (el 2 ths) THEN LABEL_TAC "rp" (el 4 ths) THEN
    LABEL_TAC "c7" (el 6 ths) THEN LABEL_TAC "c8" (el 7 ths) THEN
    LABEL_TAC "c11" (el 10 ths)) THEN
  USE_THEN "rp" (MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "vw" (el 0 ths) THEN LABEL_TAC "ke" (el 4 ths)) THEN
  USE_THEN "vw" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th) in
    LABEL_TAC "fl" (el 0 ths) THEN LABEL_TAC "sw" (el 1 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "w0s" (el 6 ths) THEN LABEL_TAC "hom" (el 8 ths) THEN
    LABEL_TAC "r0c" (el 9 ths)) THEN
  (* the series of the field of level N q with coefficients in v *)
  SUBGOAL_THEN
   `!y. y IN laurent_integral_coeffs (k0:B ring) v /\
        y IN ring_carrier(modular_function_field_bar k0 hq (N * q))
        ==> y IN w1 /\
            y IN modular_localized (k0,k:A ring) v red (N * q) /\
            modular_red_loc_hom (k0,k) v red (N * q) y =
            laurent_coeffmap (k0,k) red y`
  (LABEL_TAC "int") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "c7" (XC_SPECL_TAC ["y"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "c8" (XC_SPECL_TAC ["y"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC X0N_GAUSS_INTEGRAL_SERIES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "int" (XC_SPECL_TAC ["s"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1")
   (CONJUNCTS_THEN2 (LABEL_TAC "s0") (LABEL_TAC "sr"))) THEN
  USE_THEN "int" (XC_SPECL_TAC ["r"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r1w")
   (CONJUNCTS_THEN2 (LABEL_TAC "r0") (LABEL_TAC "rr"))) THEN
  (* s is a unit of w1: its residue is not 0 *)
  SUBGOAL_THEN
   `~(s = ring_0 (modular_function_field_bar (k0:B ring) hq (N * q))) /\
    ring_inv (modular_function_field_bar k0 hq (N * q)) s IN w1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ke" (XC_SPECL_TAC ["s"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~a ==> (a <=> b \/ ~c) ==> ~b /\ c`) THEN
    DISCH_TAC THEN
    USE_THEN "c11" (XC_SPECL_TAC ["s"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "io" (fun th ->
      ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* g = r / s lies in w1 *)
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) g s = r`
  (LABEL_TAC "eq'") THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:((1->num)->B)#((1->num)->B)->bool) IN w1`
  (LABEL_TAC "gw") THENL
   [SUBGOAL_THEN
     `g = ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) r
            (ring_inv (modular_function_field_bar k0 hq (N * q)) s)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!(L:X ring) g s r i.
           g IN ring_carrier L /\ s IN ring_carrier L /\
           r IN ring_carrier L /\ i IN ring_carrier L /\
           ring_mul L g s = r /\ ring_mul L s i = ring_1 L
           ==> g = ring_mul L r i`) THEN
      EXISTS_TAC `s:((1->num)->B)#((1->num)->B)->bool` THEN
      ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "c8" (XC_SPECL_TAC ["g"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "c11" (XC_SPECL_TAC ["g"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  CONJ_TAC THENL
   [USE_THEN "r0c" (XC_SPECL_TAC ["g"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  (* the reduction of the localized ring is multiplicative *)
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field k0)
       (modular_localized (k0,k) v (red:B->A) (N * q))) =
    modular_localized (k0,k) v red (N * q)`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  USE_THEN "hom" (fun th ->
    XC_SPECL_TAC ["g"; "s"] (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* 3. THE INTEGERS OF THE FOUR MORPHISMS.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The first chart. A function f of the localized modular ring of level N    *)
(* lies in w1 with residue (through iota) its reduction, and its image under *)
(* the substitution of q-expansions lies in w1 with residue the substitution *)
(* of its reduction: f is a fraction r / s of two series of the modular ring *)
(* of level N, which have coefficients in v and lie in the field of level    *)
(* N q, and so do their substitutions.                                       *)
(* ------------------------------------------------------------------------- *)

let X0N_DEGENERACY_INTEGERS_FST = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f.
        ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\ ~(q = 0) /\
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        f IN modular_localized (k0,k) v red N
        ==> f IN ring_carrier(modular_function_field_bar k0 hq N) /\
            f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            laurent_qexpand k0 q f IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            f IN w1 /\
            f IN modular_localized (k0,k) v red (N * q) /\
            iota(r1 f) = modular_red_loc_hom (k0,k) v red N f /\
            laurent_qexpand k0 q f IN w1 /\
            laurent_qexpand k0 q f IN
            modular_localized (k0,k) v red (N * q) /\
            iota(r1(laurent_qexpand k0 q f)) =
            laurent_qexpand k q (modular_red_loc_hom (k0,k) v red N f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh nn nq vs fk hr tu fw" THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "fk0" (el 0 ths) THEN LABEL_TAC "vsub" (el 1 ths) THEN
    LABEL_TAC "fl0" (el 2 ths) THEN LABEL_TAC "fl" (el 3 ths) THEN
    LABEL_TAC "mi" (el 5 ths) THEN LABEL_TAC "w0c" (el 7 ths) THEN
    LABEL_TAC "r0c" (el 9 ths) THEN LABEL_TAC "mc" (el 10 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (LABEL_TAC "mr"))) THEN
  (* the localized ring of level N lies in the field of level N q, and so   *)
  (* does its image under the substitution                                  *)
  SUBGOAL_THEN
   `!x. x IN modular_localized (k0:B ring,k:A ring) v red N
        ==> x IN ring_carrier(modular_function_field_bar k0 hq N) /\
            x IN ring_carrier(laurent_field k0) /\
            x IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            laurent_qexpand k0 q x IN
            ring_carrier(modular_function_field_bar k0 hq (N * q))`
  (LABEL_TAC "inc") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EQ_MODULAR_FUNCTION_FIELD_C] THEN
      USE_THEN "w0c" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)` THEN
      REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                     `x:((1->num)->B)#((1->num)->B)->bool`]
        HECKE_ALPHA_BAR_IN) THEN
      ASM_REWRITE_TAC[GSYM modular_function_field_bar; hecke_alpha_bar];
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                     `x:((1->num)->B)#((1->num)->B)->bool`]
        HECKE_BETA_BAR_IN) THEN
      ASM_REWRITE_TAC[GSYM modular_function_field_bar; hecke_beta_bar]];
    ALL_TAC] THEN
  (* f = r / s with r, s in the modular ring of level N *)
  USE_THEN "ex" (XC_SPECL_TAC ["f"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "rm") (CONJUNCTS_THEN2 (LABEL_TAC "sm")
       (CONJUNCTS_THEN2 (LABEL_TAC "rs") (LABEL_TAC "eq")))))) THEN
  USE_THEN "mi" (fun mi -> USE_THEN "rm" (fun th ->
    LABEL_TAC "ri" (MATCH_MP (REWRITE_RULE[SUBSET] mi) th))) THEN
  USE_THEN "mi" (fun mi -> USE_THEN "sm" (fun th ->
    LABEL_TAC "si" (MATCH_MP (REWRITE_RULE[SUBSET] mi) th))) THEN
  USE_THEN "mr" (fun mr -> USE_THEN "rm" (fun th ->
    LABEL_TAC "rw" (CONJUNCT1(MATCH_MP mr th)))) THEN
  USE_THEN "mr" (fun mr -> USE_THEN "sm" (fun th ->
    LABEL_TAC "sw" (CONJUNCT1(MATCH_MP mr th)))) THEN
  USE_THEN "mc" (fun mc -> USE_THEN "rm" (fun th ->
    LABEL_TAC "rc" (CONJUNCT2(MATCH_MP mc th)))) THEN
  USE_THEN "mc" (fun mc -> USE_THEN "sm" (fun th ->
    LABEL_TAC "sc" (CONJUNCT2(MATCH_MP mc th)))) THEN
  USE_THEN "inc" (fun inc -> USE_THEN "fw" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP inc th))) THEN
  USE_THEN "inc" (fun inc -> USE_THEN "rw" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP inc th))) THEN
  USE_THEN "inc" (fun inc -> USE_THEN "sw" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP inc th))) THEN
  SUBGOAL_THEN
   `modular_red_loc_hom (k0:B ring,k:A ring) v red N f IN
    ring_carrier(laurent_field k)`
  (LABEL_TAC "rfc") THENL
   [USE_THEN "r0c" (XC_SPECL_TAC ["f"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  USE_THEN "fr" (XC_SPECL_TAC ["f"; "r"; "s"]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fq" o CONJUNCT2)] THEN
  (* the first chart on f *)
  XC_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "red"; "kr"; "res";
                "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "f"; "r"; "s"]
    X0N_TUPLE_FRACTION THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ic") (LABEL_TAC "ie")))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field (k:A ring)`;
      `laurent_coeffmap (k0:B ring,k:A ring) red
         (s:((1->num)->B)#((1->num)->B)->bool)`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  (* the substitution of q-expansions on f, r, s *)
  MP_TAC(ISPECL [`k0:B ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    XC_SPECL_TAC ["f"; "s"] (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "qe" o SYM) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `q:num`]
    LAURENT_QEXPAND_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    USE_THEN "ri" (ASSUME_TAC o MATCH_MP th) THEN
    USE_THEN "si" (ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `q:num`]
    LAURENT_COEFFMAP_INTEGRAL_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    USE_THEN "ri" (LABEL_TAC "cr" o MATCH_MP th) THEN
    USE_THEN "si" (LABEL_TAC "cs" o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "qh") THEN
  USE_THEN "qh" (fun qh -> USE_THEN "sc" (fun th ->
    LABEL_TAC "qsc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ qh th)))) THEN
  USE_THEN "qh" (fun qh -> USE_THEN "rfc" (fun th ->
    LABEL_TAC "qrc" (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ qh th)))) THEN
  USE_THEN "qh" (fun th -> MP_TAC(ISPECL
   [`modular_red_loc_hom (k0:B ring,k:A ring) v red N f`;
    `laurent_coeffmap (k0:B ring,k:A ring) red
       (s:((1->num)->B)#((1->num)->B)->bool)`]
   (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "qm" o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `q:num`;
    `laurent_coeffmap (k0:B ring,k:A ring) red
       (s:((1->num)->B)#((1->num)->B)->bool)`] LAURENT_QEXPAND_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ns") THEN
  (* the first chart on the substitution of f *)
  XC_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "red"; "kr"; "res";
                "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"]
    X0N_TUPLE_FRACTION THEN
  DISCH_THEN(MP_TAC o SPECL
   [`laurent_qexpand (k0:B ring) q f`; `laurent_qexpand (k0:B ring) q r`;
    `laurent_qexpand (k0:B ring) q s`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "jc") (LABEL_TAC "je")))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) q
      (laurent_coeffmap (k0:B ring,k:A ring) red
         (s:((1->num)->B)#((1->num)->B)->bool))`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* The second chart: w2 is w1 after the Atkin-Lehner involution, which swaps *)
(* a function of level N with its image under the substitution.             *)
(* ------------------------------------------------------------------------- *)

let X0N_DEGENERACY_INTEGERS_SND = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 f.
        ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\ prime q /\
        ~(q divides N) /\ valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2)) /\
        f IN modular_localized (k0,k) v red N
        ==> laurent_qexpand k0 q f IN w2 /\
            iota(r2(laurent_qexpand k0 q f)) =
            modular_red_loc_hom (k0,k) v red N f /\
            f IN w2 /\
            iota(r2 f) =
            laurent_qexpand k q (modular_red_loc_hom (k0,k) v red N f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh nn pq dq vs fk hr tu fw" THEN
  USE_THEN "pq" (LABEL_TAC "nq" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "vs" (LABEL_TAC "fk0" o CONJUNCT1 o
    GEN_REWRITE_RULE I [valuation_subring]) THEN
  XC_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "red"; "kr"; "res";
                "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"; "f"]
    X0N_DEGENERACY_INTEGERS_FST THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "fn" (el 0 ths) THEN LABEL_TAC "fc" (el 1 ths) THEN
    LABEL_TAC "qc" (el 2 ths) THEN LABEL_TAC "f0" (el 4 ths) THEN
    LABEL_TAC "fi" (el 5 ths) THEN LABEL_TAC "q0" (el 7 ths) THEN
    LABEL_TAC "qi" (el 8 ths)) THEN
  (* the involution swaps f and its substitution *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0N_ATKIN_LEHNER_BAR_SWAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
  DISCH_THEN(fun th ->
    USE_THEN "fn" (LABEL_TAC "sa" o MATCH_MP (CONJUNCT1 th)) THEN
    USE_THEN "fn" (LABEL_TAC "sb" o MATCH_MP (CONJUNCT2 th))) THEN
  USE_THEN "tu" (MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "c9" (el 8 ths) THEN LABEL_TAC "c10" (el 9 ths)) THEN
  (* the substitution of f lies in w2, with the residue of f in w1 *)
  USE_THEN "c9" (MP_TAC o SPEC `laurent_qexpand (k0:B ring) q f`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "c10" (MP_TAC o SPEC `laurent_qexpand (k0:B ring) q f`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* f lies in w2, with the residue of its substitution in w1 *)
  USE_THEN "c9" (XC_SPECL_TAC ["f"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "c10" (XC_SPECL_TAC ["f"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 4. THE PLACES OF THE FOUR MORPHISMS.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two places P1, P2 of X_0(N) in characteristic q of which one is the image *)
(* of the other under Frobenius: if Frobenius twice fixes P2 then P1 is      *)
(* Frobenius of P2, and if it fixes P1 then P2 is Frobenius of P1 (Frobenius *)
(* is one to one on places).                                                 *)
(* ------------------------------------------------------------------------- *)

let X0N_FROBENIUS_PAIR_ON_PLACES = prove
 (`!(k:A ring) q N P1 P2.
        field k /\ prime q /\ ring_char k = q /\ ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) P1 /\
        curve_place (k,x0_function_field k N) (laurent_const k) P2 /\
        (P1 = frob_on_places_geom_level k q N P2 \/
         frob_on_places_geom_level k q N P1 = P2)
        ==> (frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N P2) = P2
             ==> P1 = frob_on_places_geom_level k q N P2) /\
            (frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N P1) = P1
             ==> P2 = frob_on_places_geom_level k q N P1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [POP_ASSUM SUBST_ALL_TAC; POP_ASSUM(SUBST_ALL_TAC o SYM)] THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FROB_ON_PLACES_GEOM_LEVEL_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `q:num`; `N:num`] THEN
  ASM_SIMP_TAC[CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL]);;

(* ------------------------------------------------------------------------- *)
(* A place W of level N q: its restrictions along the two degeneracy maps    *)
(* are places of level N (the maps are finite), its two reductions are       *)
(* places of X_0(N) over k, and a reduction that Frobenius twice fixes       *)
(* determines the other one (the law d1 of a place specialization: one of    *)
(* the two reductions is Frobenius of the other).                            *)
(* ------------------------------------------------------------------------- *)

let X0N_DEGENERACY_PLACES = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) sp sppic W.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
        ~(N = 0) /\ field k /\ ring_char k = q /\
        place_specialization k k0 hq N q v m red sp sppic /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W
        ==> curve_place (k0,modular_function_field_bar k0 hq N)
              (laurent_const k0)
              {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_alpha_bar k0 N q x IN W} /\
            curve_place (k0,modular_function_field_bar k0 hq N)
              (laurent_const k0)
              {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_beta_bar k0 N q x IN W} /\
            curve_place (k,x0_function_field k N) (laurent_const k)
              (place_spec_reduce_fst k0 hq N q sp W) /\
            curve_place (k,x0_function_field k N) (laurent_const k)
              (place_spec_reduce_snd k0 hq N q sp W) /\
            (frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N
                 (place_spec_reduce_snd k0 hq N q sp W)) =
             place_spec_reduce_snd k0 hq N q sp W
             ==> place_spec_reduce_fst k0 hq N q sp W =
                 frob_on_places_geom_level k q N
                  (place_spec_reduce_snd k0 hq N q sp W)) /\
            (frob_on_places_geom_level k q N
               (frob_on_places_geom_level k q N
                 (place_spec_reduce_fst k0 hq N q sp W)) =
             place_spec_reduce_fst k0 hq N q sp W
             ==> place_spec_reduce_snd k0 hq N q sp W =
                 frob_on_places_geom_level k q N
                  (place_spec_reduce_fst k0 hq N q sp W))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 hh pq nn fk ch ps pw" THEN
  USE_THEN "ps" (MP_TAC o GEN_REWRITE_RULE I [place_specialization]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "pl" (el 0 ths) THEN
    LABEL_TAC "d1" (REWRITE_RULE[place_spec_d1] (el 6 ths))) THEN
  SUBGOAL_THEN
   `curve_place (k0:B ring,modular_function_field_bar k0 hq N)
      (laurent_const k0)
      {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
           hecke_alpha_bar k0 N q x IN W} /\
    curve_place (k0,modular_function_field_bar k0 hq N)
      (laurent_const k0)
      {x | x IN ring_carrier(modular_function_field_bar k0 hq N) /\
           hecke_beta_bar k0 N q x IN W}`
  (CONJUNCTS_THEN2 (LABEL_TAC "ra") (LABEL_TAC "rb")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
       CURVE_PLACE_RESTRICT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
          ASM_SIMP_TAC[FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME];
          USE_THEN "pw" MP_TAC THEN
          MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]];
        REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
        `modular_function_field_bar (k0:B ring) hq (N * q)`;
        `laurent_const (k0:B ring)`; `hecke_beta_bar (k0:B ring) N q`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`]
       CURVE_PLACE_RESTRICT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULAR_FUNCTION_FIELD_BAR_EXTENSION] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
          ASM_SIMP_TAC[FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME];
          USE_THEN "pw" MP_TAC THEN
          REWRITE_TAC[curve_place; o_THM; hecke_beta_bar] THEN
          ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; PRIME_IMP_NZ]];
        REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* the reductions are the images of the restrictions under sp *)
  USE_THEN "pl" (fun pl ->
    USE_THEN "ra" (LABEL_TAC "p1" o MATCH_MP pl) THEN
    USE_THEN "rb" (LABEL_TAC "p2" o MATCH_MP pl)) THEN
  REWRITE_TAC[place_spec_reduce_fst; place_spec_reduce_snd] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC X0N_FROBENIUS_PAIR_ON_PLACES THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "d1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 5. THE FOUR MORPHISMS OF CHARTS.                                          *)
(* ========================================================================= *)

let X0N_DEGENERACY_CHART_MORPHISMS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
        ((((1->num)->A)#((1->num)->A)->bool)->bool)) sppic (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
        ~(q divides N) /\ valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        place_specialization k k0 hq N q v m red sp sppic /\
        prolongation_tuple k k0 hq q N v red (kr,res)
          (redbar,iota,(w1,r1),(w2,r2))
        ==> component_chart_morphism
              (modular_function_field_bar k0 hq N,x0_function_field k N)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)
              (w1,iota o r1)
              ({W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                    place_spec_strict_fst k k0 hq N q sp W} UNION
               x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k),
               place_spec_reduce_fst k0 hq N q sp)
              (hecke_alpha_bar k0 N q,I) /\
            component_chart_morphism
              (modular_function_field_bar k0 hq N,x0_function_field k N)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)
              (w2,iota o r2)
              ({W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                    place_spec_strict_snd k k0 hq N q sp W} UNION
               x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k),
               place_spec_reduce_snd k0 hq N q sp)
              (hecke_beta_bar k0 N q,I) /\
            component_chart_morphism
              (modular_function_field_bar k0 hq N,x0_function_field k N)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)
              (w2,iota o r2)
              ({W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                    place_spec_strict_snd k k0 hq N q sp W} UNION
               x0nq_fixed_dom_snd k k0 hq N q v red sp (ss_places q N k),
               place_spec_reduce_snd k0 hq N q sp)
              (hecke_alpha_bar k0 N q,laurent_qexpand k q) /\
            component_chart_morphism
              (modular_function_field_bar k0 hq N,x0_function_field k N)
              (modular_localized (k0,k) v red N,
               modular_red_loc_hom (k0,k) v red N)
              ({W | curve_place (k0,modular_function_field_bar k0 hq N)
                                (laurent_const k0) W},sp)
              (w1,iota o r1)
              ({W | curve_place (k0,modular_function_field_bar k0 hq (N * q))
                                (laurent_const k0) W /\
                    place_spec_strict_fst k k0 hq N q sp W} UNION
               x0nq_fixed_dom_fst k k0 hq N q v red sp (ss_places q N k),
               place_spec_reduce_fst k0 hq N q sp)
              (hecke_beta_bar k0 N q,laurent_qexpand k q)`,
  (* the facts on a place of the domain of a chart of level N q *)
  let PLACE_FACTS_TAC =
    GEN_TAC THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; x0nq_fixed_dom_fst;
                x0nq_fixed_dom_snd] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(MATCH_MP (TAUT `a /\ b \/ a /\ c ==> a`) th) THEN
      LABEL_TAC "dd" th) THEN
    USE_THEN "pp" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    DISCH_THEN(fun th -> let ths = CONJUNCTS th in
      ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
      LABEL_TAC "q1" (el 2 ths) THEN LABEL_TAC "q2" (el 3 ths) THEN
      LABEL_TAC "f5" (el 4 ths) THEN LABEL_TAC "f6" (el 5 ths)) THEN
    ASM_REWRITE_TAC[GSYM place_spec_reduce_fst; GSYM place_spec_reduce_snd;
                    GSYM frob_on_places_geom_level]
  (* a place is the set of the elements of the field that lie in it *)
  and PLACE_SUBSET_TAC lab =
    MATCH_MP_TAC(SET_RULE
     `!(Q:X->bool) C. Q SUBSET C ==> Q = {c | c IN C /\ c IN Q}`) THEN
    USE_THEN lab (MP_TAC o MATCH_MP CURVE_PLACE_IMP) THEN SIMP_TAC[]
  (* the integers: the two lemmas at f *)
  and INTEGERS_TAC =
    GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "i1" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    USE_THEN "i2" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN SIMP_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  XC_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"]
    X0N_BASE_FACTS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  XC_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "red"; "kr"; "res";
                "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"]
    X0N_DEGENERACY_INTEGERS_FST THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i1") THEN
  XC_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "red"; "kr"; "res";
                "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"]
    X0N_DEGENERACY_INTEGERS_SND THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "i2") THEN
  XC_SPECL_TAC ["k"; "k0"; "hq"; "N"; "q"; "v"; "m"; "red"; "sp"; "sppic"]
    X0N_DEGENERACY_PLACES THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pp") THEN
  REWRITE_TAC[component_chart_morphism; o_THM; I_THM] THEN
  REPEAT CONJ_TAC THENL
   [INTEGERS_TAC;
    PLACE_FACTS_TAC THEN PLACE_SUBSET_TAC "q1";
    INTEGERS_TAC;
    PLACE_FACTS_TAC THEN PLACE_SUBSET_TAC "q2";
    INTEGERS_TAC;
    (* on the second domain the first reduction is Frobenius of the second *)
    PLACE_FACTS_TAC THEN REMOVE_THEN "dd" (DISJ_CASES_THEN MP_TAC) THENL
     [REWRITE_TAC[place_spec_strict_snd] THEN SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      USE_THEN "f5" ACCEPT_TAC];
    INTEGERS_TAC;
    (* on the first domain the second reduction is Frobenius of the first *)
    PLACE_FACTS_TAC THEN REMOVE_THEN "dd" (DISJ_CASES_THEN MP_TAC) THENL
     [REWRITE_TAC[place_spec_strict_fst] THEN SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      USE_THEN "f6" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_degen_saved_interface;;
type_invention_error := mg_x0model_degen_saved_tie;;
