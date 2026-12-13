(* ========================================================================= *)
(* THE CHART OF THE LOCALIZED MODULAR RING: ITS COORDINATES, THE SERIES WITH *)
(* COEFFICIENTS IN v, AND THE TWO MAPS FROM THE LEVEL N TO THE LEVEL N l.    *)
(*                                                                           *)
(* For a valuation ring v of a field k0 with residue field k, the localized  *)
(* modular ring of a level M with the reduction of coefficients is the chart *)
(* of X_0(M) at v. Four statements on it, none with a premise:               *)
(*                                                                           *)
(*  X0N_HAS_COORDINATES_OF_COVERING_ONE: if the chart is a covering of       *)
(*     X_0(N) with one component on all places with the place map sp, then   *)
(*     sp has coordinates (the coordinates of the discs of the covering).    *)
(*  X0N_GAUSS_INTEGRAL_MEM, X0N_GAUSS_FRACTION: a series with coefficients   *)
(*     in v, and a fraction of two such series whose denominator has a       *)
(*     nonzero reduction, lie in the localized ring when that is a           *)
(*     valuation ring (a regular prolongation of v) of the function field    *)
(*     of the level, and reduce by their coefficients.                       *)
(*  X0N_TOWER_ONE_INTEGERS: if the chart of the level N l is a regular       *)
(*     prolongation, then the chart of the level N lies in it with the same  *)
(*     reduction, and so does its image under the substitution q -> q^l,     *)
(*     with the substitution of the reduction.                               *)
(*                                                                           *)
(* The text is priority-robust (numerals read as natural numbers); the       *)
(* interface and type_invention_error are restored at the end.               *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

let mg_x0model_gauss_chart_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_one_laws.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_gauss.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_x0model_defs.ml";;
type_invention_error := false;;
needs "FLT/modffbarc.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/modcurve_lambdacoeffred.ml";;
type_invention_error := true;;

let mg_x0model_gauss_chart_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* 2. SERIES WITH COEFFICIENTS IN v IN THE LOCALIZED MODULAR RING.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the localized modular ring of the level M is a valuation ring of the   *)
(* function field of X_0(M) over k0 (as it is when it is a regular           *)
(* prolongation of v), then every series of that field with coefficients in  *)
(* v lies in it, and its reduction is the reduction of its coefficients.     *)
(* (If y were not in the ring, 1 / y would be, a fraction r / s of two       *)
(* series of the modular ring with nonzero reduction of s; then y r = s,     *)
(* and either y is the fraction s / r or the reduction of r is 0 and so is   *)
(* that of s = y r.)                                                         *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_INTEGRAL_MEM = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) M v (red:B->A) y.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(M = 0) /\
        valuation_subring (modular_function_field_bar k0 hq M)
                          (modular_localized (k0,k) v red M) /\
        y IN laurent_integral_coeffs k0 v /\
        y IN ring_carrier(modular_function_field_bar k0 hq M)
        ==> y IN modular_localized (k0,k) v red M /\
            modular_red_loc_hom (k0,k) v red M y =
            laurent_coeffmap (k0,k) red y`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs fk hr nm vw yi yc" THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `M:num`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "fk0" (el 0 ths) THEN LABEL_TAC "vsub" (el 1 ths) THEN
    LABEL_TAC "fl0" (el 2 ths) THEN LABEL_TAC "fl" (el 3 ths) THEN
    LABEL_TAC "mi" (el 5 ths) THEN LABEL_TAC "r0c" (el 9 ths) THEN
    LABEL_TAC "mc" (el 10 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `M:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "fr") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `field (modular_function_field_bar (k0:B ring) hq M) /\
    modular_localized (k0,k) v (red:B->A) M subring_of
    modular_function_field_bar k0 hq M`
  (CONJUNCTS_THEN2 (LABEL_TAC "fL") (LABEL_TAC "wsub")) THENL
   [USE_THEN "vw" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `y IN ring_carrier(laurent_field (k0:B ring)) /\
    laurent_coeffmap (k0,k) (red:B->A) y IN ring_carrier(laurent_field k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "yl") (LABEL_TAC "cy")) THENL
   [CONJ_TAC THENL
     [USE_THEN "yi" MP_TAC THEN
      REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                     `y:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_COEFFMAP_INTEGRAL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* the membership *)
  SUBGOAL_THEN
   `(y:((1->num)->B)#((1->num)->B)->bool) IN
    modular_localized (k0,k) v (red:B->A) M`
  (LABEL_TAC "yw") THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "ny") THEN
    SUBGOAL_THEN
     `~(y = ring_0 (modular_function_field_bar (k0:B ring) hq M))`
    (LABEL_TAC "y0") THENL
     [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "ny" MP_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_0 THEN
      USE_THEN "wsub" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "vw" (MP_TAC o SPEC `y:((1->num)->B)#((1->num)->B)->bool` o
      last o CONJUNCTS o GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "xw") THEN
    (* x = 1 / y in the series field: y x = 1 *)
    SUBGOAL_THEN
     `ring_inv (modular_function_field_bar (k0:B ring) hq M) y IN
      ring_carrier(laurent_field k0) /\
      ring_mul (laurent_field k0) y
        (ring_inv (modular_function_field_bar k0 hq M) y) =
      ring_1 (laurent_field k0)`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`modular_function_field_bar (k0:B ring) hq M`;
        `y:((1->num)->B)#((1->num)->B)->bool`] FIELD_MUL_RINV) THEN
      MP_TAC(ISPECL
       [`modular_function_field_bar (k0:B ring) hq M`;
        `y:((1->num)->B)#((1->num)->B)->bool`] RING_INV) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                  CONJUNCT2 SUBFIELD_GENERATED] THEN
      SMT_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    ABBREV_TAC
     `x = ring_inv (modular_function_field_bar (k0:B ring) hq M) y` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xl") (LABEL_TAC "yx")) THEN
    USE_THEN "ex" (MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [USE_THEN "xw" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "rm") (CONJUNCTS_THEN2 (LABEL_TAC "sm")
         (CONJUNCTS_THEN2 (LABEL_TAC "rs") (LABEL_TAC "eq")))))) THEN
    USE_THEN "mc" (fun mc -> USE_THEN "rm" (fun th ->
      LABEL_TAC "rl" (CONJUNCT1(MATCH_MP mc th)))) THEN
    USE_THEN "mc" (fun mc -> USE_THEN "sm" (fun th ->
      LABEL_TAC "sl" (CONJUNCT1(MATCH_MP mc th)))) THEN
    USE_THEN "mi" (fun mi -> USE_THEN "rm" (fun th ->
      LABEL_TAC "ri" (MATCH_MP (REWRITE_RULE[SUBSET] mi) th))) THEN
    SUBGOAL_THEN `ring_mul (laurent_field (k0:B ring)) y r = s`
    (LABEL_TAC "ys") THENL
     [MATCH_MP_TAC(RING_RULE
       `!(R:X ring) y x s r.
           y IN ring_carrier R /\ x IN ring_carrier R /\
           s IN ring_carrier R /\ r IN ring_carrier R /\
           ring_mul R x s = r /\ ring_mul R y x = ring_1 R
           ==> ring_mul R y r = s`) THEN
      EXISTS_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC
     `laurent_coeffmap (k0,k) (red:B->A) r = ring_0 (laurent_field k)`
    THENL
     [(* the reduction of s = y r would be 0 *)
      REMOVE_THEN "rs" MP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "ys" (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
                     `y:((1->num)->B)#((1->num)->B)->bool`;
                     `r:((1->num)->B)#((1->num)->B)->bool`]
        LAURENT_COEFFMAP_INTEGRAL_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      (* y is the fraction s / r *)
      USE_THEN "fr" (MP_TAC o SPECL
       [`y:((1->num)->B)#((1->num)->B)->bool`;
        `s:((1->num)->B)#((1->num)->B)->bool`;
        `r:((1->num)->B)#((1->num)->B)->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      USE_THEN "ny" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  (* the reduction *)
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ex" (MP_TAC o SPEC `y:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "yw" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `s IN laurent_integral_coeffs (k0:B ring) v /\
    laurent_coeffmap (k0,k) (red:B->A) s IN ring_carrier(laurent_field k) /\
    modular_red_loc_hom (k0,k) v (red:B->A) M y IN
    ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "mi" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "mc" (MP_TAC o
        SPEC `s:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      USE_THEN "r0c" (MP_TAC o
        SPEC `y:((1->num)->B)#((1->num)->B)->bool`) THEN
      ANTS_TAC THENL [USE_THEN "yw" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[x0_function_field] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET]];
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
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* A fraction of two series with coefficients in v. If the localized         *)
(* modular ring of the level M is a regular prolongation of v to the         *)
(* function field of X_0(M) over k0 and g s = r in that field, where r and   *)
(* s have coefficients in v and the reduction of s is not 0, then g lies in  *)
(* the ring and its reduction times the reduction of s is the reduction of   *)
(* r (s is a unit of the ring, since its residue is not 0).                  *)
(* ------------------------------------------------------------------------- *)

let X0N_GAUSS_FRACTION = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) M v (red:B->A) g r s.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(M = 0) /\
        regular_prolongation
         (k0,modular_function_field_bar k0 hq M) (laurent_const k0) v
         (x0_function_field k M,laurent_const k o red)
         (modular_localized (k0,k) v red M,
          modular_red_loc_hom (k0,k) v red M) /\
        g IN ring_carrier(modular_function_field_bar k0 hq M) /\
        r IN laurent_integral_coeffs k0 v /\
        r IN ring_carrier(modular_function_field_bar k0 hq M) /\
        s IN laurent_integral_coeffs k0 v /\
        s IN ring_carrier(modular_function_field_bar k0 hq M) /\
        ~(laurent_coeffmap (k0,k) red s = ring_0(laurent_field k)) /\
        ring_mul (laurent_field k0) g s = r
        ==> g IN modular_localized (k0,k) v red M /\
            modular_red_loc_hom (k0,k) v red M g IN
            ring_carrier(laurent_field k) /\
            ring_mul (laurent_field k)
                     (modular_red_loc_hom (k0,k) v red M g)
                     (laurent_coeffmap (k0,k) red s) =
            laurent_coeffmap (k0,k) red r`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "vs fk hr nm rp gc ri rc si sc rs eq" THEN
  USE_THEN "rp" (MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "vw" (el 0 ths) THEN LABEL_TAC "ke" (el 4 ths)) THEN
  USE_THEN "vw" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th) in
    LABEL_TAC "fL" (el 0 ths) THEN LABEL_TAC "sw" (el 1 ths)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `M:num`]
    X0N_GAUSS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let ths = CONJUNCTS th in
    LABEL_TAC "w0s" (el 6 ths) THEN LABEL_TAC "hom" (el 8 ths) THEN
    LABEL_TAC "r0c" (el 9 ths)) THEN
  (* r and s lie in the ring and reduce by their coefficients *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `M:num`; `v:B->bool`; `red:B->A`;
    `s:((1->num)->B)#((1->num)->B)->bool`] X0N_GAUSS_INTEGRAL_MEM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s0") (LABEL_TAC "sr")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `M:num`; `v:B->bool`; `red:B->A`;
    `r:((1->num)->B)#((1->num)->B)->bool`] X0N_GAUSS_INTEGRAL_MEM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r0") (LABEL_TAC "rr")) THEN
  (* s is a unit of the ring: its residue is not 0 *)
  SUBGOAL_THEN
   `~(s = ring_0 (modular_function_field_bar (k0:B ring) hq M)) /\
    ring_inv (modular_function_field_bar k0 hq M) s IN
    modular_localized (k0,k) v (red:B->A) M`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ke" (MP_TAC o
      SPEC `s:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [USE_THEN "s0" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~a ==> (a <=> b \/ ~c) ==> ~b /\ c`) THEN
    USE_THEN "sr" SUBST1_TAC THEN
    REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
    USE_THEN "rs" ACCEPT_TAC;
    ALL_TAC] THEN
  (* g = r / s lies in the ring *)
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar (k0:B ring) hq M) g s = r`
  (LABEL_TAC "eq'") THENL
   [REWRITE_TAC[modular_function_field_bar; laurent_base_change;
                CONJUNCT2 SUBFIELD_GENERATED] THEN
    USE_THEN "eq" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:((1->num)->B)#((1->num)->B)->bool) IN
    modular_localized (k0,k) v (red:B->A) M`
  (LABEL_TAC "gw") THENL
   [SUBGOAL_THEN
     `g = ring_mul (modular_function_field_bar (k0:B ring) hq M) r
            (ring_inv (modular_function_field_bar k0 hq M) s)`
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
  CONJ_TAC THENL [USE_THEN "gw" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "r0c" (MP_TAC o
      SPEC `g:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [USE_THEN "gw" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  (* the reduction of the localized ring is multiplicative *)
  SUBGOAL_THEN
   `ring_carrier(subring_generated (laurent_field k0)
       (modular_localized (k0,k) v (red:B->A) M)) =
    modular_localized (k0,k) v red M`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  USE_THEN "hom" (fun th -> MP_TAC(ISPECL
   [`g:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]
   (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ========================================================================= *)
(* 3. THE INTEGERS OF THE TWO MAPS FROM THE LEVEL N TO THE LEVEL N l.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the localized modular ring of the level N l is a regular prolongation  *)
(* of v, then a function f of the localized modular ring of the level N      *)
(* lies in it with the same reduction, and its image under the substitution  *)
(* q -> q^l of q-expansions lies in it with reduction the substitution of    *)
(* the reduction of f: f is a fraction r / s of two series of the modular    *)
(* ring of the level N, which have coefficients in v and lie in the field    *)
(* of the level N l, and so do their substitutions.                          *)
(* ------------------------------------------------------------------------- *)

let X0N_TOWER_ONE_INTEGERS = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N l v (red:B->A) f.
        ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\ ~(l = 0) /\
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        regular_prolongation
         (k0,modular_function_field_bar k0 hq (N * l)) (laurent_const k0) v
         (x0_function_field k (N * l),laurent_const k o red)
         (modular_localized (k0,k) v red (N * l),
          modular_red_loc_hom (k0,k) v red (N * l)) /\
        f IN modular_localized (k0,k) v red N
        ==> f IN modular_localized (k0,k) v red (N * l) /\
            modular_red_loc_hom (k0,k) v red (N * l) f =
            modular_red_loc_hom (k0,k) v red N f /\
            laurent_qexpand k0 l f IN
            modular_localized (k0,k) v red (N * l) /\
            modular_red_loc_hom (k0,k) v red (N * l)
              (laurent_qexpand k0 l f) =
            laurent_qexpand k l (modular_red_loc_hom (k0,k) v red N f)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hh nn nl vs fk hr rp fw" THEN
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
  SUBGOAL_THEN `~(N * l = 0)` (LABEL_TAC "nm") THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  (* the localized ring of the level N lies in the field of the level N l,  *)
  (* and so does its image under the substitution                           *)
  SUBGOAL_THEN
   `!x. x IN modular_localized (k0:B ring,k:A ring) v red N
        ==> x IN ring_carrier(laurent_field k0) /\
            x IN ring_carrier(modular_function_field_bar k0 hq (N * l)) /\
            laurent_qexpand k0 l x IN
            ring_carrier(modular_function_field_bar k0 hq (N * l))`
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
     [UNDISCH_TAC
       `x IN ring_carrier(modular_function_field_bar (k0:B ring) hq N)` THEN
      REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
      MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `l:num`;
                     `x:((1->num)->B)#((1->num)->B)->bool`]
        HECKE_ALPHA_BAR_IN) THEN
      ASM_REWRITE_TAC[GSYM modular_function_field_bar; hecke_alpha_bar];
      MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `l:num`;
                     `x:((1->num)->B)#((1->num)->B)->bool`]
        HECKE_BETA_BAR_IN) THEN
      ASM_REWRITE_TAC[GSYM modular_function_field_bar; hecke_beta_bar]];
    ALL_TAC] THEN
  (* f = r / s with r, s in the modular ring of the level N *)
  USE_THEN "ex" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [USE_THEN "fw" ACCEPT_TAC; ALL_TAC] THEN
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
   [USE_THEN "r0c" (MP_TAC o
      SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [USE_THEN "fw" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[x0_function_field] THEN
    MESON_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  USE_THEN "fr" (MP_TAC o SPECL
   [`f:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fq" o CONJUNCT2)] THEN
  (* the chart of the level N l on f *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N * l`; `v:B->bool`;
    `red:B->A`; `f:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`] X0N_GAUSS_FRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ic") (LABEL_TAC "ie"))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`laurent_field (k:A ring)`;
      `laurent_coeffmap (k0:B ring,k:A ring) red
         (s:((1->num)->B)#((1->num)->B)->bool)`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  (* the substitution of q-expansions on f, r, s *)
  MP_TAC(ISPECL [`k0:B ring`; `l:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(ISPECL
   [`f:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]
   (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "qe" o SYM) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `l:num`]
    LAURENT_QEXPAND_INTEGRAL_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    USE_THEN "ri" (ASSUME_TAC o MATCH_MP th) THEN
    USE_THEN "si" (ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `l:num`]
    LAURENT_COEFFMAP_INTEGRAL_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    USE_THEN "ri" (LABEL_TAC "cr" o MATCH_MP th) THEN
    USE_THEN "si" (LABEL_TAC "cs" o MATCH_MP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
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
  (* the substitution is one to one: a homomorphism of fields *)
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`; `laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) l`;
    `laurent_coeffmap (k0:B ring,k:A ring) red
       (s:((1->num)->B)#((1->num)->B)->bool)`] RING_MONOMORPHISM_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ns") THEN
  (* the chart of the level N l on the substitution of f *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N * l`; `v:B->bool`;
    `red:B->A`; `laurent_qexpand (k0:B ring) l f`;
    `laurent_qexpand (k0:B ring) l r`;
    `laurent_qexpand (k0:B ring) l s`] X0N_GAUSS_FRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "jc") (LABEL_TAC "je"))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) l
      (laurent_coeffmap (k0:B ring,k:A ring) red
         (s:((1->num)->B)#((1->num)->B)->bool))`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0model_gauss_chart_saved_interface;;
type_invention_error := mg_x0model_gauss_chart_saved_tie;;
