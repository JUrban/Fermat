(* ========================================================================= *)
(* THE GAUSS PROLONGATION OF THE FUNCTION FIELD OF X_0(N q) IS THE LOCALIZED *)
(* MODULAR RING.                                                             *)
(*                                                                           *)
(* Let k0 be an algebraic closure of the rationals, v a valuation ring of    *)
(* k0, red a ring homomorphism of v into a field k of prime characteristic   *)
(* q, and N prime to q. Write LL for the function field of X_0(N q) over k0  *)
(* (inside the Laurent series over k0) and B_P for its localized modular     *)
(* ring modular_localized (k0,k) v red (N q): the quotients r / s of         *)
(* polynomials in j(q) and j(q^(N q)) over v, the reduction of s not 0.      *)
(*                                                                           *)
(*   X0NQ_INTEGRAL_FRACTION_LOCALIZED: if v lies over q and red maps it onto *)
(*   an algebraically closed k, then every f of LL that is a fraction x / y  *)
(*   of series with coefficients in v, the reduction of y not 0, lies in     *)
(*   B_P.                                                                    *)
(*                                                                           *)
(*   X0NQ_MEM_OR_INV_MEM_MODULAR_LOCALIZED: for every f of LL, f or 1/f lies *)
(*   in B_P (for any v and red).                                             *)
(*                                                                           *)
(* The first is proved with the order T = V1[j(q^(N q))] of FLT/             *)
(* mg_x0model_gaussorder.ml: for the Gauss prolongation (w1,r1) of v to LL   *)
(* (a regular prolongation whose ring is the set of those fractions; its     *)
(* existence is a theorem that the file reads) there is an e in T with       *)
(* r1 e = 1 whose image under the Atkin-Lehner involution AL has residue 0;  *)
(* for f in w1 some (AL e)^n * AL f lies in w1 (REGULAR_PROLONGATION_POW_    *)
(* ABSORB of FLT/mg_x0model_absorb_base.ml), so e^n * f lies in w1 and       *)
(* its image under AL too: it lies in T. T lies in B_P, on B_P the residue   *)
(* r1 is the reduction of B_P, and e^n has residue 1: it is a unit of B_P    *)
(* (X0N_GAUSS_KERNEL) and f = (e^n f) / e^n lies in B_P.                     *)
(* The second follows with the residue field of v in the place of k (it is   *)
(* algebraically closed, of characteristic q, and the localized ring for     *)
(* its residue map lies in the one for red): w1 is a valuation ring of LL.   *)
(*                                                                           *)
(* The theorems rest on the existence of that prolongation and on the        *)
(* equality of the function field of X_0(N) in characteristic q with the     *)
(* full one, and through the files they need on the degrees over the         *)
(* j-line and on the Atkin-Lehner automorphism. The file pins the numeral    *)
(* priorities after its needs lines and restores the interface and the       *)
(* type invention flag at its end.                                           *)
(* ========================================================================= *)

let mg_x0model_localized_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_gaussorder.ml";;
type_invention_error := false;;
needs "FLT/localfield_topology.ml";;
prioritize_complex();; prioritize_int();;
prioritize_num();; prioritize_real();;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0model_absorb_base.ml";;
type_invention_error := false;;
needs "FLT/curveprolongord.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/mg_x0bar_prolongation_exists.ml";;
type_invention_error := false;;
needs "FLT/modcurve_fullcpsi.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

let mg_x0model_localized_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* 1. THE LOCALIZED MODULAR RINGS OF LEVEL 1 AND OF LEVEL n.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The modular ring of level 1 lies in that of level n, and so do the        *)
(* localized rings.                                                          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_RING_LEVEL_ONE_SUBSET = prove
 (`!(l:B ring) v n.
        field l /\ v subring_of l /\ ~(n = 0)
        ==> modular_ring l v 1 SUBSET modular_ring l v n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULAR_RING] THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN
  REWRITE_TAC[SUBRING_SUBRING_GENERATED] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_1; MODULAR_JQ] THEN
  REWRITE_TAC[UNION_SUBSET; INSERT_SUBSET; EMPTY_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  ASM_SIMP_TAC[IN_UNION; IN_INSERT; FUN_IN_IMAGE; MODULAR_JQ] THEN
  ASM_SMT_TAC[LAURENT_CONST; subring_of; SUBSET]);;

let MODULAR_LOCALIZED_LEVEL_ONE_SUBSET = prove
 (`!(k0:B ring) (k:A ring) v (red:B->A) n.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\ ~(n = 0)
        ==> modular_localized (k0,k) v red 1 SUBSET
            modular_localized (k0,k) v red n`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs fk hred nz" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `n:num`]
    MODULAR_RING_LEVEL_ONE_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "mr" o GEN_REWRITE_RULE I [SUBSET])] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `1`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "v1l" o MATCH_MP SUBRING_OF_IMP_SUBSET o
    el 6 o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `1`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fr1" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `n:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fr2" o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  USE_THEN "fr1" (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  USE_THEN "fr2" (MP_TAC o SPECL
   [`t:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "v1l" MP_TAC THEN
    UNDISCH_TAC
     `(t:((1->num)->B)#((1->num)->B)->bool) IN
      modular_localized (k0,k:A ring) v (red:B->A) 1` THEN
    SET_TAC[];
    USE_THEN "mr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "mr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The order T = V1[j(q^(N q))] lies in the localized modular ring of level  *)
(* N q.                                                                      *)
(* ------------------------------------------------------------------------- *)

let X0NQ_GAUSS_ORDER_SUBSET_MODULAR_LOCALIZED = prove
 (`!(k:A ring) (k0:B ring) N q v (red:B->A).
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        ~(N = 0) /\ ~(q = 0)
        ==> ring_carrier(subring_generated (x0_function_field k0 (N * q))
              (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
               modular_localized (k0,k) v red 1)) SUBSET
            modular_localized (k0,k) v red (N * q)`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs fk hred nz qz" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    LABEL_TAC "bpl" (el 6 cl) THEN LABEL_TAC "bpx" (el 7 cl)) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fr3" o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET] THEN CONJ_TAC THENL
     [USE_THEN "fr3" (MP_TAC o
        SPEC `laurent_qexpand k0 (N * q) (modular_jq (k0:B ring))`) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REWRITE_TAC[MODULAR_RING] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[IN_UNION; IN_INSERT; LAURENT_QEXPAND; MODULAR_JQ];
      MATCH_MP_TAC MODULAR_LOCALIZED_LEVEL_ONE_SUBSET THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[x0_function_field; SUBRING_OF_SUBFIELD_GENERATED_EQ] THEN
    REWRITE_TAC[GSYM x0_function_field] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The operations of the function field of X_0(n) are those of the series    *)
(* field.                                                                    *)
(* ------------------------------------------------------------------------- *)

let X0_FUNCTION_FIELD_OPERATIONS = prove
 (`!(k:A ring) n.
        ring_0(x0_function_field k n) = ring_0(laurent_field k) /\
        ring_1(x0_function_field k n) = ring_1(laurent_field k) /\
        ring_neg(x0_function_field k n) = ring_neg(laurent_field k) /\
        ring_add(x0_function_field k n) = ring_add(laurent_field k) /\
        ring_mul(x0_function_field k n) = ring_mul(laurent_field k) /\
        ring_pow(x0_function_field k n) = ring_pow(laurent_field k)`,
  REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED;
              RING_POW_SUBFIELD_GENERATED]);;

(* ========================================================================= *)
(* 2. FRACTIONS OF SERIES WITH COEFFICIENTS IN v LIE IN THE LOCALIZED RING.  *)
(* ========================================================================= *)

let X0NQ_INTEGRAL_FRACTION_LOCALIZED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) f x y.
        (field k0 /\ algebraically_closed_field k0 /\
         algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
         valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
         ring_homomorphism(subring_generated k0 v,k) red /\
         algebraically_closed_field k /\ ~(q divides N) /\
         IMAGE red v = ring_carrier k) /\
        f IN ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
        x IN laurent_integral_coeffs k0 v /\
        y IN laurent_integral_coeffs k0 v /\
        ~(laurent_coeffmap (k0,k) red y = ring_0(laurent_field k)) /\
        ring_mul (laurent_field k0) f y = x
        ==> f IN modular_localized (k0,k) v red (N * q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ctx") (fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"fin0"; 1,"xi"; 2,"yi"; 3,"yne"; 4,"fyx"])) THEN
  USE_THEN "ctx" (fun th ->
    let cl = CONJUNCTS(MATCH_MP X0NQ_ORDER_CONTEXT th) in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"hq"; 1,"vs"; 2,"vsub"; 3,"qz"; 4,"nqz"; 5,"fl0"; 6,"flk";
      8,"eqNq"]) THEN
  USE_THEN "ctx" (fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"fk0"; 1,"ac0"; 2,"alg"; 3,"pq"; 4,"nz"; 5,"vlo"; 6,"fk"; 7,"ch";
      8,"hred"; 9,"ack"; 10,"nd"; 11,"sur"]) THEN
  REMOVE_THEN "fin0" (fun th -> USE_THEN "eqNq" (fun eq ->
    LABEL_TAC "fin" (REWRITE_RULE[eq] th))) THEN
  (* The Gauss prolongation. *)
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
    VALUATION_SUBRING_SURJECTIVE_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ker")] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`]
    X0_FUNCTION_FIELD_EQ_FULL_RING_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "full" o SYM)] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `k:A ring`; `red:B->A`] X0F_REGULAR_PROLONGATION_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "full" (fun fu -> USE_THEN "eqNq" (fun eq ->
    DISCH_THEN(X_CHOOSE_THEN
      `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`
     (X_CHOOSE_THEN
       `r1:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)`
       (fun th ->
          let cl = CONJUNCTS(REWRITE_RULE[fu; eq] th) in
          MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
           [0,"rp"; 1,"w1def"; 2,"w1res"]))))) THEN
  (* The order and its three properties. *)
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`;
    `m:B->bool`; `red:B->A`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`] X0NQ_GAUSS_ORDER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "eqNq" (fun eq -> DISCH_THEN(fun th ->
    let cl = CONJUNCTS(REWRITE_RULE[eq] th) in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"tw1"; 1,"alt"; 2,"joint"; 3,"common"])) THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated (x0_function_field (k0:B ring) (N * q))
      (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
       modular_localized (k0,k:A ring) v (red:B->A) 1)) subring_of
    x0_function_field k0 (N * q)`
  (LABEL_TAC "tts") THENL
   [REWRITE_TAC[SUBRING_SUBRING_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `N:num`; `q:num`; `v:B->bool`; `red:B->A`]
    X0NQ_GAUSS_ORDER_SUBSET_MODULAR_LOCALIZED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tbp")] THEN
  ABBREV_TAC
   `tt = ring_carrier(subring_generated (x0_function_field (k0:B ring) (N * q))
           (laurent_qexpand k0 (N * q) (modular_jq k0) INSERT
            modular_localized (k0,k:A ring) v (red:B->A) 1))` THEN
  (* The localized ring of level N q. *)
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "bpl" o el 6 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k0:B ring`; `N * q`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "xl0" o el 4 o CONJUNCTS) THEN
  ASM_CASES_TAC
   `f:((1->num)->B)#((1->num)->B)->bool = ring_0(laurent_field k0)`
  THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k0:B ring`; `N:num`; `q:num`; `v:B->bool`; `red:B->A`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`; `N * q`]
    X0NQ_GAUSS_PROLONGATION_LOCALIZED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_REFL]; DISCH_THEN(LABEL_TAC "r1bp")] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_LEVEL_ONE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fkap" o el 2 o CONJUNCTS) THEN
  USE_THEN "rp" (fun th ->
    let cl = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [1,"w1s"; 2,"w1c"; 6,"r10"; 12,"r1p"]) THEN
  USE_THEN "tts" (LABEL_TAC "ttc" o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  USE_THEN "tw1" (LABEL_TAC "tw1e" o GEN_REWRITE_RULE I [SUBSET]) THEN
  USE_THEN "tbp" (LABEL_TAC "tbpe" o GEN_REWRITE_RULE I [SUBSET]) THEN
  (* f lies in w1. *)
  SUBGOAL_THEN `(f:((1->num)->B)#((1->num)->B)->bool) IN w1`
  (LABEL_TAC "fw1") THENL
   [USE_THEN "w1def" (MP_TAC o
      SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`x:((1->num)->B)#((1->num)->B)->bool`;
      `y:((1->num)->B)#((1->num)->B)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* An element uu of the order with r1 uu = 1 and r1 (AL uu) = 0. *)
  USE_THEN "joint" (MP_TAC o SPECL
   [`ring_1(x0_function_field (k:A ring) N)`;
    `ring_0(x0_function_field (k:A ring) N)`]) THEN
  ANTS_TAC THENL [REWRITE_TAC[RING_0; RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:((1->num)->B)#((1->num)->B)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "ut")
     (CONJUNCTS_THEN2 (LABEL_TAC "u1") (LABEL_TAC "u2")))) THEN
  USE_THEN "ttc" (fun th -> USE_THEN "ut" (fun ut ->
    LABEL_TAC "ux" (MATCH_MP th ut))) THEN
  (* The Atkin-Lehner involution is injective. *)
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ATKIN_LEHNER_BAR_QEXPAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS(REWRITE_RULE[ring_monomorphism]
      (MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM
        (REWRITE_RULE[ring_automorphism] (CONJUNCT1 th)))) in
    LABEL_TAC "alhom" (el 0 cl) THEN LABEL_TAC "alinj" (el 1 cl)) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(x0_function_field (k0:B ring) (N * q)) /\
        ~(z = ring_0(laurent_field k0))
        ==> atkin_lehner_bar k0 hq N q z IN
            ring_carrier(x0_function_field k0 (N * q)) /\
            ~(atkin_lehner_bar k0 hq N q z =
              ring_0(x0_function_field k0 (N * q)))`
  (LABEL_TAC "alnz") THENL
   [X_GEN_TAC `z:((1->num)->B)#((1->num)->B)->bool` THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "alhom" (fun th -> MATCH_MP_TAC(MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) th)) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN
      USE_THEN "alinj" (MP_TAC o SPECL
       [`z:((1->num)->B)#((1->num)->B)->bool`;
        `ring_0(x0_function_field (k0:B ring) (N * q))`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_0] THEN CONV_TAC SYM_CONV THEN
        USE_THEN "alhom" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
        ASM_REWRITE_TAC[X0_FUNCTION_FIELD_OPERATIONS]]];
    ALL_TAC] THEN
  (* uu is not 0. *)
  SUBGOAL_THEN
   `~(uu:((1->num)->B)#((1->num)->B)->bool = ring_0(laurent_field k0))`
  (LABEL_TAC "unz") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    REMOVE_THEN "u1" MP_TAC THEN REMOVE_THEN "r10" MP_TAC THEN
    REWRITE_TAC[X0_FUNCTION_FIELD_OPERATIONS] THEN
    USE_THEN "flk" (MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "alnz" (fun th ->
    MP_TAC(SPEC `f:((1->num)->B)#((1->num)->B)->bool` th) THEN
    MP_TAC(SPEC `uu:((1->num)->B)#((1->num)->B)->bool` th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* The absorption: some (AL uu)^n * AL f lies in w1. *)
  SUBGOAL_THEN
   `!x y. x IN v /\ ~(x = ring_0 k0) /\
          y IN v /\ ~(y = ring_0 k0) /\ ~(ring_inv k0 y IN v)
          ==> ?n. ring_divides (subring_generated (k0:B ring) v) x
                               (ring_pow k0 y n)`
  (LABEL_TAC "dvp") THENL
   [MATCH_MP_TAC X0NQ_VALUATION_DIVIDES_POW THEN
    MAP_EVERY EXISTS_TAC [`hq:real->B`; `m:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "vlo" MP_TAC THEN
    SIMP_TAC[valuation_lies_over];
    ALL_TAC] THEN
  USE_THEN "alt" (fun th -> USE_THEN "ut" (fun ut ->
    LABEL_TAC "alu" (MATCH_MP th ut))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `x0_function_field (k0:B ring) (N * q)`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`;
    `laurent_const (k:A ring) o (red:B->A)`;
    `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r1:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)`;
    `atkin_lehner_bar (k0:B ring) hq N q uu`;
    `atkin_lehner_bar (k0:B ring) hq N q f`]
    REGULAR_PROLONGATION_POW_ABSORB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC X0_FUNCTION_FIELD_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (LABEL_TAC "abs")) THEN
  (* b = uu^n and a = b * f lie in the order. *)
  SUBGOAL_THEN
   `ring_pow (x0_function_field (k0:B ring) (N * q)) uu n IN tt`
  (LABEL_TAC "bt") THENL
   [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (x0_function_field (k0:B ring) (N * q))
      (ring_pow (x0_function_field k0 (N * q)) uu n) f IN tt`
  (LABEL_TAC "at") THENL
   [USE_THEN "common" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tw1e" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `atkin_lehner_bar k0 hq N q
          (ring_mul (x0_function_field (k0:B ring) (N * q))
            (ring_pow (x0_function_field k0 (N * q)) uu n) f) =
        ring_mul (x0_function_field k0 (N * q))
          (ring_pow (x0_function_field k0 (N * q))
             (atkin_lehner_bar k0 hq N q uu) n)
          (atkin_lehner_bar k0 hq N q f)`
      SUBST1_TAC THENL
       [USE_THEN "alhom" (fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                       MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]);
        USE_THEN "abs" ACCEPT_TAC]];
    ALL_TAC] THEN
  (* b is a unit of the localized ring: its reduction is 1. *)
  USE_THEN "tbpe" (fun th -> USE_THEN "bt" (fun bt ->
    LABEL_TAC "bbp" (MATCH_MP th bt))) THEN
  USE_THEN "tbpe" (fun th -> USE_THEN "at" (fun at ->
    LABEL_TAC "abp" (MATCH_MP th at))) THEN
  SUBGOAL_THEN
   `modular_red_loc_hom (k0:B ring,k:A ring) v red (N * q)
      (ring_pow (x0_function_field k0 (N * q)) uu n) =
    ring_1(laurent_field k)`
  (LABEL_TAC "redb") THENL
   [USE_THEN "r1bp" (MP_TAC o SPEC
     `ring_pow (x0_function_field (k0:B ring) (N * q)) uu n`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
    USE_THEN "r1p" (MP_TAC o SPECL
     [`uu:((1->num)->B)#((1->num)->B)->bool`; `n:num`]) THEN
    ANTS_TAC THENL
     [USE_THEN "tw1e" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    USE_THEN "u1" SUBST1_TAC THEN
    REWRITE_TAC[RING_POW_ONE; X0_FUNCTION_FIELD_OPERATIONS];
    ALL_TAC] THEN
  (* The inverse of b lies in the localized ring. *)
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`;
    `ring_pow (x0_function_field (k0:B ring) (N * q)) uu n`]
    X0N_GAUSS_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "redb" SUBST1_TAC THEN
  USE_THEN "flk" (fun th ->
    REWRITE_TAC[MATCH_MP FIELD_NONTRIVIAL th]) THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  USE_THEN "bpl" (LABEL_TAC "bple" o GEN_REWRITE_RULE I [SUBSET] o
    MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `ring_pow (x0_function_field (k0:B ring) (N * q)) uu n IN
    ring_carrier(laurent_field k0) /\
    f IN ring_carrier(laurent_field k0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "bple" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "xl0" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* f = (b * f) / b. *)
  SUBGOAL_THEN
   `f = ring_mul (laurent_field k0)
         (ring_mul (laurent_field k0)
           (ring_pow (x0_function_field (k0:B ring) (N * q)) uu n) f)
         (ring_inv (laurent_field k0)
           (ring_pow (x0_function_field k0 (N * q)) uu n))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_DIV_CANCEL_LEMMA THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "abp" MP_TAC THEN
    REWRITE_TAC[X0_FUNCTION_FIELD_OPERATIONS]]);;

(* ========================================================================= *)
(* 3. THE LOCALIZED RING AS A VALUATION RING: f OR 1/f.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The localized modular ring grows when the kernel of the reduction         *)
(* shrinks: if every element of v that red kills is killed by res, then the  *)
(* ring for res lies in the ring for red (a denominator with nonzero         *)
(* reduction under res has nonzero reduction under red).                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_LOCALIZED_MONO_KERNEL = prove
 (`!(k0:B ring) (k:A ring) (k':C ring) v (red:B->A) (res:B->C) n.
        valuation_subring k0 v /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        field k' /\ ring_homomorphism(subring_generated k0 v,k') res /\
        ~(n = 0) /\
        (!a. a IN v /\ red a = ring_0 k ==> res a = ring_0 k')
        ==> modular_localized (k0,k') v res n SUBSET
            modular_localized (k0,k) v red n`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs fk hred fk' hres nz ker" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k':C ring`; `v:B->bool`; `res:B->C`; `n:num`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    LABEL_TAC "mri" (GEN_REWRITE_RULE I [SUBSET] (el 5 cl)) THEN
    LABEL_TAC "v1l" (GEN_REWRITE_RULE I [SUBSET]
      (MATCH_MP SUBRING_OF_IMP_SUBSET (el 6 cl)))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k':C ring`; `v:B->bool`; `res:B->C`; `n:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fr1" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `n:num`]
    X0N_GAUSS_FRACTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fr2" o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `t:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
  USE_THEN "fr1" (MP_TAC o SPEC `t:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:((1->num)->B)#((1->num)->B)->bool`
   (X_CHOOSE_THEN `s:((1->num)->B)#((1->num)->B)->bool`
     STRIP_ASSUME_TAC)) THEN
  USE_THEN "fr2" (MP_TAC o SPECL
   [`t:((1->num)->B)#((1->num)->B)->bool`;
    `r:((1->num)->B)#((1->num)->B)->bool`;
    `s:((1->num)->B)#((1->num)->B)->bool`]) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "v1l" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "mri" (fun th ->
    ASSUME_TAC(MATCH_MP th
     (ASSUME `(s:((1->num)->B)#((1->num)->B)->bool) IN
              modular_ring k0 v n`))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
    `s:((1->num)->B)#((1->num)->B)->bool`] LAURENT_COEFFMAP_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cm" o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k':C ring`; `v:B->bool`; `res:B->C`;
    `s:((1->num)->B)#((1->num)->B)->bool`] LAURENT_COEFFMAP_INTEGRAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "cm'"))] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (k0:B ring,k':C ring) res s = ring_0(laurent_field k')`
  MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k':C ring` THEN
  ASM_REWRITE_TAC[RING_0] THEN ASM_SIMP_TAC[LRF_COEFF_0] THEN
  X_GEN_TAC `i:int` THEN USE_THEN "ker" MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(s:((1->num)->B)#((1->num)->B)->bool) IN
      laurent_integral_coeffs k0 v` THEN
    SIMP_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM];
    REMOVE_THEN "cm" (fun th -> REWRITE_TAC[GSYM th]) THEN
    ASM_SIMP_TAC[LRF_COEFF_0]]);;

(* ------------------------------------------------------------------------- *)
(* The residue field of a valuation ring v of an algebraically closed field  *)
(* k0 on which some ring homomorphism red into a field of prime              *)
(* characteristic q is given: it is algebraically closed of characteristic   *)
(* q, v lies over q, the residue map is onto, and it kills what red kills.   *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_RESIDUE_FIELD_OVER_PRIME = prove
 (`!(k0:B ring) v q (k:A ring) (red:B->A).
        algebraically_closed_field k0 /\ valuation_subring k0 v /\
        prime q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red
        ==> ?(kv:((B#B->bool)->bool) ring) res m.
              valuation_lies_over k0 (v,m) q /\ field kv /\
              ring_char kv = q /\
              ring_homomorphism(subring_generated k0 v,kv) res /\
              algebraically_closed_field kv /\
              IMAGE res v = ring_carrier kv /\
              (!a. a IN v /\ red a = ring_0 k ==> res a = ring_0 kv)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ac0 vs pq fk ch hred" THEN
  SUBGOAL_THEN `field (k0:B ring) /\ (v:B->bool) subring_of k0`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  ABBREV_TAC
   `m0 = {z:B | z IN v /\ (z = ring_0 k0 \/ ~(ring_inv k0 z IN v))}` THEN
  ABBREV_TAC `kv = residue_field (subring_generated (k0:B ring) v) m0` THEN
  ABBREV_TAC `res = residue_hom (subring_generated (k0:B ring) v) m0` THEN
  MAP_EVERY EXISTS_TAC
   [`kv:((B#B->bool)->bool) ring`; `res:B->(B#B->bool)->bool`;
    `m0:B->bool`] THEN
  SUBGOAL_THEN `algebraically_closed_field (kv:((B#B->bool)->bool) ring)`
  (LABEL_TAC "ackv") THENL
   [MAP_EVERY EXPAND_TAC ["kv"; "m0"] THEN
    MATCH_MP_TAC VALUATION_SUBRING_RESIDUE_FIELD_ALGEBRAICALLY_CLOSED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ackv" (LABEL_TAC "fkv" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `v:B->bool`; `kv:((B#B->bool)->bool) ring`;
    `res:B->(B#B->bool)->bool`;
    `I:((B#B->bool)->bool)->((B#B->bool)->bool)`]
    VALUATION_SUBRING_RESIDUE_COMPOSE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[I_THM; RING_HOMOMORPHISM_I] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hres") (LABEL_TAC "kres")) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`]
    RING_HOMOMORPHISM_ON_SUBRING_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cl = CONJUNCTS th in
    MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
     [0,"rc"; 2,"r1"; 6,"rm"]) THEN
  SUBGOAL_THEN
   `!a. a IN v /\ (red:B->A) a = ring_0 k
        ==> (res:B->(B#B->bool)->bool) a = ring_0 kv`
  (LABEL_TAC "kill") THENL
   [X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    USE_THEN "kres" (MP_TAC o SPEC `a:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `a:B = ring_0 k0` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    USE_THEN "rm" (MP_TAC o SPECL [`a:B`; `ring_inv k0 (a:B)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k0 (a:B) (ring_inv k0 a) = ring_1 k0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[subring_of; SUBSET];
      ALL_TAC] THEN
    USE_THEN "r1" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rc" (MP_TAC o SPEC `ring_inv k0 (a:B)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[RING_MUL_LZERO] THEN
    USE_THEN "fk" (MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (res:B->(B#B->bool)->bool) v = ring_carrier kv`
  (LABEL_TAC "sres") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [USE_THEN "hres" MP_TAC THEN REWRITE_TAC[ring_homomorphism] THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN
      X_GEN_TAC `z:(B#B->bool)->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k0:B ring`; `v:B->bool`; `z:(B#B->bool)->bool`]
        VALUATION_SUBRING_RESIDUE_HOM_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(res:B->(B#B->bool)->bool) (ring_of_num k0 q) = ring_0 kv`
  (LABEL_TAC "qres") THENL
   [USE_THEN "kill" MATCH_MP_TAC THEN ASM_SIMP_TAC[IN_SUBRING_NUM] THEN
    USE_THEN "hred" (MP_TAC o SPEC `q:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "ch" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[valuation_lies_over] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    EXPAND_TAC "m0" THEN REFL_TAC;
    REWRITE_TAC[RING_OF_INT_OF_NUM] THEN EXPAND_TAC "m0" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[IN_SUBRING_NUM] THEN
    USE_THEN "kres" (MP_TAC o SPEC `ring_of_num (k0:B ring) q`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_NUM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`kv:((B#B->bool)->bool) ring`; `q:num`]
      RING_CHAR_DIVIDES_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    USE_THEN "hres" (MP_TAC o SPEC `q:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "qres" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A statement on the model of X_0(N q): for every function f of             *)
(* level N q, f or 1/f lies in the localized modular ring, for any valuation *)
(* ring v of k0 and any ring homomorphism red of v into a field of           *)
(* characteristic q. With the residue field kv of v and its residue map res  *)
(* in the place of k and red: the Gauss prolongation w1 for (kv,res) is a    *)
(* valuation ring of the function field; its elements are fractions of       *)
(* series over v, so they lie in the localized ring for res                  *)
(* (X0NQ_INTEGRAL_FRACTION_LOCALIZED), which lies in the one for red.        *)
(* ------------------------------------------------------------------------- *)

let X0NQ_MEM_OR_INV_MEM_MODULAR_LOCALIZED = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) f.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_subring k0 v /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\ ~(q divides N) /\
       f IN ring_carrier(modular_function_field_bar k0 hq (N * q))
   ==> f IN modular_localized (k0,k) v red (N * q) \/
       ring_inv (modular_function_field_bar k0 hq (N * q)) f IN
           modular_localized (k0,k) v red (N * q)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac0 alg pq nz vs fk ch hred nd fin0" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0:B ring) hq`
  (LABEL_TAC "hq") THENL
   [ASM_MESON_TAC[ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "pq" (LABEL_TAC "qz" o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `~(N * q = 0)` (LABEL_TAC "nqz") THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_ORDER_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "eqNq" o el 1 o CONJUNCTS) THEN
  USE_THEN "eqNq" (fun eq -> REWRITE_TAC[eq] THEN
    REMOVE_THEN "fin0" (LABEL_TAC "fin" o REWRITE_RULE[eq])) THEN
  (* The residue field of v. *)
  MP_TAC(ISPECL
   [`k0:B ring`; `v:B->bool`; `q:num`; `k:A ring`; `red:B->A`]
    VALUATION_SUBRING_RESIDUE_FIELD_OVER_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kv:((B#B->bool)->bool) ring`
   (X_CHOOSE_THEN `res:B->(B#B->bool)->bool`
     (X_CHOOSE_THEN `m:B->bool` (fun th ->
        let cl = CONJUNCTS th in
        MAP_EVERY (fun (n,s) -> LABEL_TAC s (el n cl))
         [0,"vlo"; 1,"fkv"; 2,"chv"; 3,"hres"; 4,"ackv"; 5,"sres";
          6,"kill"])))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `v:B->bool`; `kv:((B#B->bool)->bool) ring`;
    `res:B->(B#B->bool)->bool`] VALUATION_SUBRING_SURJECTIVE_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "kres")] THEN
  (* Its Gauss prolongation. *)
  MP_TAC(ISPECL
   [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`; `v:B->bool`; `m:B->bool`;
    `kv:((B#B->bool)->bool) ring`; `res:B->(B#B->bool)->bool`]
    X0F_REGULAR_PROLONGATION_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "eqNq" (fun eq ->
    DISCH_THEN(X_CHOOSE_THEN
      `w1:(((1->num)->B)#((1->num)->B)->bool)->bool`
     (X_CHOOSE_THEN
       `r1:(((1->num)->B)#((1->num)->B)->bool)->
           (((1->num)->(B#B->bool)->bool)#
            ((1->num)->(B#B->bool)->bool)->bool)`
       (fun th ->
          let cl = CONJUNCTS(REWRITE_RULE[eq] th) in
          LABEL_TAC "vsw" (el 0 (CONJUNCTS
            (REWRITE_RULE[regular_prolongation] (el 0 cl)))) THEN
          LABEL_TAC "w1def" (el 1 cl))))) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `kv:((B#B->bool)->bool) ring`; `v:B->bool`;
    `red:B->A`; `res:B->(B#B->bool)->bool`; `N * q`]
    MODULAR_LOCALIZED_MONO_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "inc" o GEN_REWRITE_RULE I [SUBSET])] THEN
  USE_THEN "vsw" (fun th ->
    let cl = CONJUNCTS(REWRITE_RULE[valuation_subring] th) in
    LABEL_TAC "w1c" (GEN_REWRITE_RULE I [SUBSET]
      (MATCH_MP SUBRING_OF_IMP_SUBSET (el 1 cl))) THEN
    LABEL_TAC "w1v" (el 2 cl)) THEN
  (* Every element of w1 lies in the localized ring for red. *)
  SUBGOAL_THEN
   `!g. g IN w1
        ==> g IN modular_localized (k0:B ring,k:A ring) v red (N * q)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `g:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "w1c" (fun th ->
      ASSUME_TAC(MATCH_MP th
       (ASSUME `(g:((1->num)->B)#((1->num)->B)->bool) IN w1`))) THEN
    USE_THEN "w1def" (MP_TAC o
      SPEC `g:((1->num)->B)#((1->num)->B)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->B)#((1->num)->B)->bool`
     (X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool`
       STRIP_ASSUME_TAC)) THEN
    USE_THEN "inc" MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`kv:((B#B->bool)->bool) ring`; `k0:B ring`; `hq:real->B`; `N:num`;
      `q:num`; `v:B->bool`; `m:B->bool`; `res:B->(B#B->bool)->bool`;
      `g:((1->num)->B)#((1->num)->B)->bool`;
      `x:((1->num)->B)#((1->num)->B)->bool`;
      `y:((1->num)->B)#((1->num)->B)->bool`]
      X0NQ_INTEGRAL_FRACTION_LOCALIZED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`; `N * q`]
    X0N_GAUSS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "bpl" o el 6 o CONJUNCTS) THEN
  ASM_CASES_TAC
   `f:((1->num)->B)#((1->num)->B)->bool = ring_0(laurent_field k0)`
  THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "w1v" (MP_TAC o SPEC `f:((1->num)->B)#((1->num)->B)->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[X0_FUNCTION_FIELD_OPERATIONS]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN DISCH_TAC THEN
  USE_THEN "loc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := mg_x0model_localized_saved_interface;;
type_invention_error := mg_x0model_localized_saved_tie;;
