(* ========================================================================= *)
(* THE RESIDUES OF A KUMMER FUNCTION AT THE CHOSEN INSTANCE, BY NORMS.       *)
(*                                                                           *)
(* For the chosen instance of the covering of X_0(N p) with two components   *)
(* at a place over p, an admissible divisor d whose push forwards along the  *)
(* two degeneracy maps to X_0(N) are principal, and a function gf with       *)
(* residue 1 on both charts and divisor p d: gf has the property             *)
(* curve_cover_kummer_residues (the residues of (gf - 1) / c are p-th        *)
(* powers for |c| > |zeta - 1|^p, and of the form x^p - x at c =             *)
(* (zeta - 1)^p).                                                            *)
(*                                                                           *)
(* The proof applies CURVE_COVER_KUMMER_RESIDUES_BY_NORMS of                 *)
(* FLT/mg_cover_norm_kummer.ml to the two degeneracy maps al =               *)
(* hecke_alpha_bar k N p and be = hecke_beta_bar k N p of degree p + 1: the  *)
(* localized modular ring of the level N is a regular prolongation           *)
(* (X0N_GAUSS_REGULAR_PROLONGATION_BAR), and al, be carry it into both       *)
(* charts with the residue maps I and laurent_qexpand (the first clauses of  *)
(* the four morphisms of charts X0N_DEGENERACY_CHART_MORPHISMS); the         *)
(* substitution of q^p for q is finite and purely inseparable of degree p    *)
(* on the function field of X_0(N) in characteristic p.                      *)
(* ========================================================================= *)

let mg_ip_norms_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_degen.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cover_norm_kummer.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_lift.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ip_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_inputs.ml";;
type_invention_error := false;;
needs "FLT/mg_degen_degrees.ml";;
type_invention_error := false;;
needs "FLT/mg_ip_exists.ml";;
type_invention_error := false;;
needs "FLT/modcurve_relfinrankpsi.ml";;
type_invention_error := false;;

let mg_ip_norms_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The theorem. It uses the existence of the instance (MG_IP_INSTANCE_EXISTS *)
(* of FLT/mg_ip_exists.ml), the Atkin-Lehner automorphism behind the         *)
(* four morphisms of charts, and the degree of the function field of X_0(N)  *)
(* over k(j) in characteristic p (RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_ *)
(* FIELDC_EQ_DEDEKIND_PSI of FLT/modcurve_relfinrankpsi.ml).                 *)
(* ------------------------------------------------------------------------- *)

let MG_IP_KUMMER_RESIDUES_BY_NORMS = prove
 (`!(k:A ring) (h:real->A) (N:num) (p:num) v m
   dom1 pm1 dom2 pm2 abv w1 r1 w2 r2 mm adom t1 t2 qe wd xs zeta d gf.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(N = 0) /\ prime p /\
    ~(p = 2) /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
    mg_ip_cover k h N p (v,m) =
    (((dom1,pm1),(dom2,pm2)),
     (abv,(w1,r1),(w2,r2),mm,(adom,t1,t2,qe,wd),xs)) /\
    zeta IN ring_carrier k /\ ring_pow k zeta p = ring_1 k /\
    ~(zeta = ring_1 k) /\
    curve_cover_admissible v
      (x0_function_field (quotient_ring (subring_generated k v) m) N,
       laurent_const (quotient_ring (subring_generated k v) m) o
       ring_coset (subring_generated k v) m)
      (dom1,pm1) (dom2,pm2) d /\
    curve_divisor_pushforward
      (modular_function_field_bar k h N,
       modular_function_field_bar k h (N * p)) (hecke_alpha_bar k N p) d IN
    curve_principal_divisors (k,modular_function_field_bar k h N)
      (laurent_const k) /\
    curve_divisor_pushforward
      (modular_function_field_bar k h N,
       modular_function_field_bar k h (N * p)) (hecke_beta_bar k N p) d IN
    curve_principal_divisors (k,modular_function_field_bar k h N)
      (laurent_const k) /\
    gf IN w1 /\ gf IN w2 /\
    r1 gf = ring_1 (x0_function_field
                      (quotient_ring (subring_generated k v) m) N) /\
    r2 gf = ring_1 (x0_function_field
                      (quotient_ring (subring_generated k v) m) N) /\
    (!P. curve_place (k,modular_function_field_bar k h (N * p))
                     (laurent_const k) P
         ==> curve_ord (modular_function_field_bar k h (N * p)) P gf =
             &p * dest_frag d P)
    ==> curve_cover_kummer_residues
          (k,modular_function_field_bar k h (N * p)) (laurent_const k) abv
          (x0_function_field (quotient_ring (subring_generated k v) m) N)
          (w1,r1) (w2,r2) p (ring_sub k zeta (ring_1 k)) gf`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ac ae n0 pr p2 pn vl cov zk zp z1 adm pfa pfb g1 g2 rg1 rg2 od"
  THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`; `v:A->bool`;
                 `m:A->bool`] MG_IP_INSTANCE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MG_IP_COVER_EXPLICIT) THEN
  ABBREV_TAC
   `kr:(A->bool) ring = quotient_ring (subring_generated k v) m` THEN
  ABBREV_TAC `red:A->A->bool = ring_coset (subring_generated k v) m` THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN MP_TAC) THEN
  USE_THEN "cov" (fun th -> REWRITE_TAC[th; PAIR_EQ]) THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY SUBST_ALL_TAC (map (fun i -> el i ths) (0--15)) THEN
    LABEL_TAC "av" (el 16 ths) THEN LABEL_TAC "ball" (el 17 ths) THEN
    LABEL_TAC "psp" (el 18 ths) THEN LABEL_TAC "ptp" (el 19 ths) THEN
    LABEL_TAC "cv" (el 20 ths)) THEN
  DISCH_THEN(DESTRUCT_TAC "fk fkr hred sred kred") THEN
  MP_TAC(ISPECL
   [`kr:(A->bool) ring`; `k:A ring`; `h:real->A`; `N:num`; `p:num`;
    `v:A->bool`; `m:A->bool`; `red:A->A->bool`] X0N_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DESTRUCT_TAC "hq vk chkr ackr nkr") THEN
  USE_THEN "cv" (fun th ->
    let ths =
      CONJUNCTS(GEN_REWRITE_RULE I [curve_two_component_covering] th) in
    LABEL_TAC "pv3" (el 9 ths) THEN LABEL_TAC "cc1" (el 10 ths) THEN
    LABEL_TAC "cc2" (el 11 ths)) THEN
  USE_THEN "cc1" (LABEL_TAC "rp1" o CONJUNCT1 o
    GEN_REWRITE_RULE I [component_chart]) THEN
  USE_THEN "cc2" (LABEL_TAC "rp2" o CONJUNCT1 o
    GEN_REWRITE_RULE I [component_chart]) THEN
  SUBGOAL_THEN `(abv':A->real) (ring_of_num k p) < &1` (LABEL_TAC "psm")
  THENL
   [REMOVE_THEN "ball" (MP_TAC o SPEC `ring_inv k (ring_of_num k p:A)`) THEN
    ASM_SIMP_TAC[RING_INV; RING_OF_NUM; ABSOLUTE_VALUE_INV] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LT; REAL_INV_LE_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:(A->bool) ring`; `N:num`; `p:num`]
    RELFINRANK_ADJOIN_JQMODC_MODULAR_FUNCTION_FIELDC_EQ_DEDEKIND_PSI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kr:(A->bool) ring`; `k:A ring`; `h:real->A`; `N:num`; `v:A->bool`;
    `red:A->A->bool`] X0N_GAUSS_REGULAR_PROLONGATION_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rp0") THEN
  W(fun (asl,w) ->
      let fvs = itlist (union o frees o concl o snd) asl (frees w) in
      let named s = find (fun x -> fst(dest_var x) = s) fvs in
      MP_TAC(ISPECL (map named
        ["kr"; "k"; "h"; "N"; "p"; "v"; "m"; "red"; "sp"; "sppic"; "kr";
         "red"; "redbar"; "iota"; "w1'"; "r1'"; "w2'"; "r2'"])
        X0N_DEGENERACY_CHART_MORPHISMS)) THEN
  ASM_REWRITE_TAC[component_chart_morphism] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "ma1" (el 0 ths) THEN LABEL_TAC "mb2" (el 2 ths) THEN
    LABEL_TAC "ma2" (el 4 ths) THEN LABEL_TAC "mb1" (el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe0") THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `N:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `N:num`]
    FINITE_ALONG_HECKE_BETA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    FINRANK_ALONG_HECKE_ALPHA_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`; `p:num`]
    FINRANK_ALONG_HECKE_BETA_BAR) THEN
  ASM_REWRITE_TAC[GSYM modular_function_field_bar] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k
         ==> hecke_alpha_bar (k:A ring) N p (laurent_const k c) =
             laurent_const k c) /\
    (!c. c IN ring_carrier k
         ==> hecke_beta_bar (k:A ring) N p (laurent_const k c) =
             laurent_const k c)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST; PRIME_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kr:(A->bool) ring`; `p:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_FROBENIUS_INPUTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`kr:(A->bool) ring`; `p:num`; `N:num`]
    X0_FUNCTION_FIELD_QEXPAND_PURELY_INSEPARABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension
     (x0_function_field (kr:(A->bool) ring) N,x0_function_field kr N) I`
  ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_EXTENSION_REFL] THEN
    MP_TAC(ISPECL [`kr:(A->bool) ring`; `N:num`]
      X0_FUNCTION_FIELD_EXTENSION) THEN
    ASM_SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier(modular_function_field_bar (k:A ring) h N) /\
        ~(u = ring_0(modular_function_field_bar k h N)) /\
        (!w. curve_place (k,modular_function_field_bar k h N)
                         (laurent_const k) w
             ==> curve_ord (modular_function_field_bar k h N) w u = &0)
        ==> ?c. c IN ring_carrier k /\ u = laurent_const k c`
  (LABEL_TAC "cst") THENL
   [X_GEN_TAC `u:((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `N:num`]
      MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `tx:((1->num)->A)#((1->num)->A)->bool`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `modular_function_field_bar (k:A ring) h N`;
      `laurent_const (k:A ring)`; `tx:((1->num)->A)#((1->num)->A)->bool`;
      `u:((1->num)->A)#((1->num)->A)->bool`]
      CURVE_ORD_ZERO_CONSTANT_ALGCLOSED) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:A ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [USE_THEN "ae" (MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d IN group_carrier(free_abelian_group
      {P | curve_place (k,modular_function_field_bar (k:A ring) h (N * p))
                       (laurent_const k) P})`
  (LABEL_TAC "dd") THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    USE_THEN "adm" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [curve_cover_admissible]) THEN
    REWRITE_TAC[curve_cover_good_divisor] THEN
    USE_THEN "cc1" (MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [component_chart]) THEN
    USE_THEN "cc2" (MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [component_chart]) THEN
    SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE
   [`:((1->num)->A)#((1->num)->A)->bool`,`:B`;
    `:((1->num)->(A->bool))#((1->num)->(A->bool))->bool`,`:D`]
   CURVE_COVER_KUMMER_RESIDUES_BY_NORMS) THEN
  MAP_EVERY EXISTS_TAC
   [`modular_function_field_bar (k:A ring) h N`;
    `laurent_const (k:A ring)`;
    `hecke_alpha_bar (k:A ring) N p`;
    `hecke_beta_bar (k:A ring) N p`;
    `v:A->bool`;
    `x0_function_field (kr:(A->bool) ring) N`;
    `laurent_const (kr:(A->bool) ring) o (red:A->A->bool)`;
    `modular_localized (k:A ring,kr:(A->bool) ring) v red N`;
    `modular_red_loc_hom (k:A ring,kr:(A->bool) ring) v red N`;
    `laurent_const (kr:(A->bool) ring) o (red:A->A->bool)`;
    `I:(((1->num)->(A->bool))#((1->num)->(A->bool))->bool)->
       (((1->num)->(A->bool))#((1->num)->(A->bool))->bool)`;
    `laurent_qexpand (kr:(A->bool) ring) p`;
    `laurent_qexpand (kr:(A->bool) ring) p`;
    `I:(((1->num)->(A->bool))#((1->num)->(A->bool))->bool)->
       (((1->num)->(A->bool))#((1->num)->(A->bool))->bool)`;
    `d:((((1->num)->A)#((1->num)->A)->bool)->bool)frag`] THEN
  ASM_REWRITE_TAC[IMAGE_I]);;

the_interface := mg_ip_norms_saved_interface;;
type_invention_error := mg_ip_norms_saved_tie;;
