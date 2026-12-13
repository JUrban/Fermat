(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the residues of j and  *)
(* j(q^q) and of the two branch functions for a prolongation tuple.          *)
(*                                                                           *)
(* X0NQ_TUPLE_RESIDUE_JQ: the residues of j and j(q^q) are j and j^q for the *)
(* first prolongation and j^q and j for the second (reduction of the         *)
(* coefficients; j(q^q) reduces to j^q in characteristic q; the second       *)
(* prolongation is the first after the Atkin-Lehner involution, which        *)
(* exchanges j and j(q^q): X0NQ_ATKIN_LEHNER_LEGS).                          *)
(* X0NQ_TUPLE_RESIDUE_BRANCH: the branch function j(q^q) - j^q has first     *)
(* residue 0 and second residue j - (j^q)^q, and j - j(q^q)^q has first      *)
(* residue j - (j^q)^q and second residue 0.                                 *)
(*                                                                           *)
(* The three theorems rest on the existence of an Atkin-Lehner automorphism  *)
(* of the function field of X_0(N q) over the rationals, the theorem         *)
(* EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD of                    *)
(* FLT/modcurve_atkinlehnerexists.ml.                                        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let mg_x0node_width_legs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_width_base.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_lambdacoeffred.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickefull.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_degreebc.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_eqfull.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_eqfulldeg.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frickeexists.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigenirred.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frickefullprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_chartfst.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_fullone.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_multcovcoeff_state.ml";;
type_invention_error := false;;
needs "FLT/modcurve_multcovcharts_state.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_residuejfun.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_heckeswap.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_heckeswapgeom.ml";;
(* The priorities in front of the last needs line make its files be read     *)
(* under the order of the numeral priorities of its own load.                *)
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_atkinlehnerexists.ml";;
type_invention_error := true;;

let mg_x0node_width_legs_saved_interface = !the_interface;;
prioritize_num();;

(* The Atkin-Lehner involution exchanges the two pullbacks of a function of  *)
(* level N.                                                                  *)
let X0NQ_ATKIN_LEHNER_LEGS = prove
 (`!(k0:B ring) (hq:real->B) N q x.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\
     prime q /\ ~(q divides N) /\ x IN ring_carrier(modular_function_field_bar
         k0 hq N)
     ==> atkin_lehner_bar k0 hq N q (hecke_alpha_bar k0 N q x) =
         hecke_beta_bar k0 N q x /\
         atkin_lehner_bar k0 hq N q (hecke_beta_bar k0 N q x) =
         hecke_alpha_bar k0 N q x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[modular_function_field_bar; ATKIN_LEHNER_BAR] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `q:num`]
    EXISTS_IS_ATKIN_LEHNER_AUT_FULL_OF_PRIME_OF_NOT_DVD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `atkin_lehner_involution_full N q IN
    group_carrier(galois_group
      (rational_field,x0_function_field_full rational_field (N * q))
      (laurent_const rational_field)) /\
    is_atkin_lehner_aut_full N q (atkin_lehner_involution_full N q)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ATKIN_LEHNER_INVOLUTION_FULL] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                 `atkin_lehner_involution_full N q`]
    GEOM_AUT_ATKIN_LEHNER_COMP_LEGS) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The residues of j and j(q^q) for a prolongation tuple: they are j and j^q *)
(* for the first prolongation and j^q and j for the second (coefficientwise  *)
(* reduction; j(q^q) reduces to j^q in characteristic q; the Atkin-Lehner    *)
(* involution exchanges j and j(q^q)).                                       *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TUPLE_RESIDUE_JQ = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ prime q /\
     ~(N = 0) /\ ~(q divides N) /\ field k /\ ring_char k = q /\ field kr /\
     valuation_subring k0 v /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     ring_homomorphism(subring_generated k0 v,kr) res /\ prolongation_tuple k
         k0 hq q N v red (kr,res) (redbar,iota,(w1,r1),(w2,r2))
     ==> modular_jq k0 IN w1 /\ laurent_qexpand k0 q (modular_jq k0) IN w1 /\
         modular_jq k0 IN w2 /\ laurent_qexpand k0 q (modular_jq k0) IN w2 /\
         iota(r1(modular_jq k0)) = modular_jq k /\
         iota(r1(laurent_qexpand k0 q (modular_jq k0))) =
         ring_pow (x0_function_field k N) (modular_jq k) q /\
         iota(r2(modular_jq k0)) = ring_pow (x0_function_field k N) (modular_jq
             k) q /\
         iota(r2(laurent_qexpand k0 q (modular_jq k0))) = modular_jq k`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 hq pq nz nd fk ch fkr vs hred hres pt" THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0 /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring];
      USE_THEN "pq" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `v:B->bool`; `q:num`]
    MODULAR_JBAR_JNBAR_IN_LAURENT_INTEGRAL_COEFFS) THEN
  ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFMAP;
               MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD] THEN
  INTRO_TAC "ji jqi" THEN
  SUBGOAL_THEN
   `modular_jq (k0:B ring) IN ring_carrier(modular_function_field_bar k0 hq N)`
  (LABEL_TAC "jn") THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`]
      MODULAR_JBAR_IN_BASE_CHANGE) THEN
    ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JQ_COEFFMAP; FIELD_RATIONAL_FIELD;
                 modular_function_field_bar];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_jq (k0:B ring) IN ring_carrier(modular_function_field_bar (k0:B
       ring) hq (N * q)) /\
    laurent_qexpand k0 q (modular_jq (k0:B ring)) IN
        ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `modular_jq (k0:B ring)`] HECKE_ALPHA_BAR_IN) THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`;
                   `modular_jq (k0:B ring)`] HECKE_BETA_BAR_IN) THEN
    ASM_REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar;
                    GSYM modular_function_field_bar] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mg_x0node_vars ["k"; "k0"; "hq"; "q"; "N"; "v"; "red"; "kr"; "res";
                  "redbar"; "iota"; "w1"; "r1"; "w2"; "r2"]
   (fun vs ->
      MP_TAC(ISPECL (vs @ [`modular_jq (k0:B ring)`])
        X0NQ_TUPLE_INTEGRAL_RESIDUE) THEN
      MP_TAC(ISPECL (vs @ [`laurent_qexpand k0 q (modular_jq (k0:B ring))`])
        X0NQ_TUPLE_INTEGRAL_RESIDUE)) THEN
  ASM_REWRITE_TAC[] THEN INTRO_TAC "jqw1 jqr1" THEN INTRO_TAC "jw1 jr1" THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k0,k) (red:B->A) (modular_jq k0) = modular_jq k /\
    laurent_coeffmap (k0,k) (red:B->A) (laurent_qexpand k0 q (modular_jq k0)) =
    ring_pow (x0_function_field (k:A ring) N) (modular_jq k) q`
  (CONJUNCTS_THEN2 (LABEL_TAC "cm1") (LABEL_TAC "cm2")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_JQ_COEFFMAP_INTEGRAL THEN
      EXISTS_TAC `v:B->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                     `q:num`] MODULAR_JQ_QEXPAND_COEFFMAP_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[MODULAR_JQ_QEXPAND_CHAR] THEN
      REWRITE_TAC[x0_function_field; RING_POW_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  mg_x0node_vars ["k0"; "hq"; "N"; "q"]
   (fun vs -> MP_TAC(ISPECL (vs @ [`modular_jq (k0:B ring)`])
                X0NQ_ATKIN_LEHNER_LEGS)) THEN
  ASM_REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
  INTRO_TAC "al1 al2" THEN
  USE_THEN "pt" (MP_TAC o REWRITE_RULE[PROLONGATION_TUPLE]) THEN
  INTRO_TAC "t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11" THEN
  SUBGOAL_THEN
   `modular_jq (k0:B ring) IN w2 /\
    laurent_qexpand k0 q (modular_jq (k0:B ring)) IN w2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "t9" (MP_TAC o SPEC `modular_jq (k0:B ring)`);
      USE_THEN "t9" (MP_TAC o SPEC
        `laurent_qexpand k0 q (modular_jq (k0:B ring))`)] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    ASM_REWRITE_TAC[] THENL
     [USE_THEN "t8" (MP_TAC o SPEC
        `laurent_qexpand k0 q (modular_jq (k0:B ring))`);
      USE_THEN "t8" (MP_TAC o SPEC `modular_jq (k0:B ring)`)] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "t10" (MP_TAC o SPEC `modular_jq (k0:B ring)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "t10" (MP_TAC o SPEC
    `laurent_qexpand k0 q (modular_jq (k0:B ring))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_width_legs_saved_interface;;
type_invention_error := mg_x0node_width_legs_saved_tie;;
