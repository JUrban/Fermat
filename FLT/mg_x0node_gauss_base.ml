(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: a Gauss step for the   *)
(* first valuation ring of a prolongation tuple.                             *)
(*                                                                           *)
(* Kf is a subfield of k0, v a valuation ring of k0.                         *)
(* LAURENT_INTEGRAL_COEFFS_PRIMITIVE_PART: a Laurent series with             *)
(* coefficients in a discrete valuation ring is a constant times a series    *)
(* with a coefficient 1.                                                     *)
(* NODE_FIELD_OVER_INTEGRAL_FRACTIONS: the field generated over Kf by j and  *)
(* j(q^n) consists of quotients of its series with coefficients in           *)
(* v INTER Kf.                                                               *)
(* X0NQ_TUPLE_PRIMITIVE_UNIT: a function of level N q with coefficients in v *)
(* one of which is 1 is a unit of the first valuation ring.                  *)
(* X0NQ_TUPLE_FIELD_OVER_FST_DIVISIBLE: a function of the field over Kf of   *)
(* level N q in the first valuation ring whose first residue is 0 is the     *)
(* constant vpi times an element of that ring, vpi an element of v INTER Kf  *)
(* whose multiples are the kernel of the reduction there.                    *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0node_gauss_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0node_width_base.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mf_constredgauss.ml";;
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
type_invention_error := true;;

let mg_x0node_gauss_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A Laurent series y, not 0, with coefficients in a subring s of a field k  *)
(* that is a discrete valuation ring is a constant c of s, not 0, times a    *)
(* series with coefficients in s one of which is 1 (the series is y divided  *)
(* by c).                                                                    *)
(* ------------------------------------------------------------------------- *)

let LAURENT_INTEGRAL_COEFFS_PRIMITIVE_PART = prove
 (`!(k:A ring) s y.
     field k /\ s subring_of k /\ DVR(subring_generated k s) /\
     y IN laurent_integral_coeffs k s /\ ~(y = ring_0(laurent_field k))
     ==> ?c y1. c IN s /\ ~(c = ring_0 k) /\
                y1 IN laurent_integral_coeffs k s /\
                ring_mul (laurent_field k) (laurent_const k c) y1 = y /\
                y1 = ring_mul (laurent_field k)
                       (laurent_const k (ring_inv k c)) y /\
                ?i. laurent_coeff k i y1 = ring_1 k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
  INTRO_TAC "fk ss dvr (yc yi) ynz" THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  INTRO_TAC "ch cc cf" THEN
  SUBGOAL_THEN `ring_carrier(subring_generated (k:A ring) s) = s`
  (LABEL_TAC "car") THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN s ==> x IN ring_carrier k` (LABEL_TAC "sc") THENL
   [USE_THEN "ss" (MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of]) THEN
    SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) s`;
                 `\i:int. laurent_coeff (k:A ring) i y`; `(:int)`]
    DVR_EXISTS_MEMBER_DIVIDING_FAMILY) THEN
  ASM_REWRITE_TAC[IN_UNIV; CONJUNCT2 SUBRING_GENERATED; ring_divides] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    USE_THEN "ynz" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_0; LRF_COEFF_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:int` (CONJUNCTS_THEN2 (LABEL_TAC "cnz")
    (LABEL_TAC "div"))) THEN
  SUBGOAL_THEN
   `laurent_coeff (k:A ring) j y IN s /\
    laurent_coeff (k:A ring) j y IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c:A = laurent_coeff k j y` THEN
  SUBGOAL_THEN
   `ring_inv k (c:A) IN ring_carrier k /\
    ring_mul k (ring_inv k c) c = ring_1 k /\
    ring_mul k c (ring_inv k c) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV; FIELD_MUL_RINV]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`c:A`; `ring_mul (laurent_field k) (laurent_const k (ring_inv k (c:A)))
              (y:((1->num)->A)#((1->num)->A)->bool)`] THEN
  SUBGOAL_THEN
   `!i. laurent_coeff k i
          (ring_mul (laurent_field k) (laurent_const k (ring_inv k (c:A))) y) =
        ring_mul k (ring_inv k c) (laurent_coeff k i y)`
  (LABEL_TAC "cm") THENL
   [GEN_TAC THEN MATCH_MP_TAC LAURENT_COEFF_CONST_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `laurent_const k (ring_inv k (c:A)) IN ring_carrier(laurent_field k) /\
    laurent_const k c IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    X_GEN_TAC `n:int` THEN
    USE_THEN "div" (X_CHOOSE_THEN `x:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o SPEC `n:int`) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
    ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
    USE_THEN "ch" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    USE_THEN "ch" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th; RING_MUL_LID]);
    EXISTS_TAC `j:int` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the field generated over Kf by j and j(q^n) is a         *)
(* quotient of two elements of that field whose Laurent coefficients lie in  *)
(* v INTER Kf, v a valuation ring of k0.                                     *)
(* ------------------------------------------------------------------------- *)

let NODE_FIELD_OVER_INTEGRAL_FRACTIONS = prove
 (`!(k0:B ring) (hq:real->B) n v Kf x.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ ~(n = 0) /\
     valuation_subring k0 v /\ Kf subfield_of k0 /\
     x IN node_field_over k0 n Kf
     ==> ?y z. y IN laurent_integral_coeffs k0 (coeff_subring v Kf) /\
               y IN node_field_over k0 n Kf /\
               z IN laurent_integral_coeffs k0 (coeff_subring v Kf) /\
               z IN node_field_over k0 n Kf /\
               ~(z = ring_0(laurent_field k0)) /\
               ring_mul (laurent_field k0) x z = y`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk hq nz vs kf xk" THEN
  USE_THEN "vs" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring])
      THEN
  USE_THEN "kf" (ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN `coeff_subring v Kf subring_of (k0:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[coeff_subring; SUBRING_OF_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(laurent_field (k0:B ring)) /\
    ~(ring_0(laurent_field k0) = ring_1(laurent_field (k0:B ring)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
    MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  INTRO_TAC "ch cc cf" THEN
  SUBGOAL_THEN `!c:B. c IN Kf ==> c IN ring_carrier k0` (LABEL_TAC "kc") THENL
   [USE_THEN "kf" (MP_TAC o CONJUNCT1 o REWRITE_RULE[subring_of] o
      MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
    SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `coeff_subring (v:B->bool) Kf`;
                 `n:num`] MODULAR_JBAR_JNBAR_IN_LAURENT_INTEGRAL_COEFFS) THEN
  ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFMAP;
               MODULAR_JQ_COEFFMAP_QEXPAND; FIELD_RATIONAL_FIELD] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN Kf ==> laurent_const (k0:B ring) c IN node_field_over k0 n Kf) /\
    modular_jq (k0:B ring) IN node_field_over k0 n Kf /\
    laurent_qexpand k0 n (modular_jq (k0:B ring)) IN node_field_over k0 n Kf`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[node_field_over] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[IN_INTER; IN_UNION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THENL
     [ASM_SIMP_TAC[] THEN DISJ1_TAC THEN EXISTS_TAC `c:B` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND];
      ASM_SIMP_TAC[MODULAR_JQ; LAURENT_QEXPAND]];
    ALL_TAC] THEN
  ABBREV_TAC
   `a1 = laurent_integral_coeffs k0 (coeff_subring v Kf) INTER
         node_field_over (k0:B ring) n Kf` THEN
  SUBGOAL_THEN `(a1:(((1->num)->B)#((1->num)->B)->bool)->bool) subring_of
      laurent_field k0`
  (LABEL_TAC "a1s") THENL
   [EXPAND_TAC "a1" THEN MATCH_MP_TAC SUBRING_OF_INTER THEN
    ASM_SIMP_TAC[LAURENT_INTEGRAL_COEFFS_SUBRING] THEN
    REWRITE_TAC[node_field_over] THEN MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF THEN
    MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN a1 ==> y IN ring_carrier(laurent_field (k0:B ring))) /\
    ring_1(laurent_field (k0:B ring)) IN a1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "a1s" MP_TAC THEN SIMP_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN a1
        ==> y IN ring_carrier(laurent_field k0) /\
            ?y' z. y' IN a1 /\ z IN a1 /\ ~(z = ring_0(laurent_field k0)) /\
                   ring_mul (laurent_field (k0:B ring)) y z = y'`
  (LABEL_TAC "frac") THENL
   [X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`y:((1->num)->B)#((1->num)->B)->bool`;
        `ring_1(laurent_field (k0:B ring))`] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d:B. d IN coeff_subring v Kf ==> laurent_const k0 d IN a1`
  (LABEL_TAC "cint") THENL
   [X_GEN_TAC `d:B` THEN REWRITE_TAC[coeff_subring; IN_INTER] THEN
    STRIP_TAC THEN EXPAND_TAC "a1" THEN
    REWRITE_TAC[IN_INTER; LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_0; coeff_subring; IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `node_field_over (k0:B ring) n Kf SUBSET
    {x | x IN ring_carrier(laurent_field k0) /\
         ?y z. y IN a1 /\ z IN a1 /\ ~(z = ring_0(laurent_field k0)) /\
               ring_mul (laurent_field k0) x z = y}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((1->num)->B)#((1->num)->B)->bool`) THEN
        ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "a1" THEN REWRITE_TAC[IN_INTER] THEN MESON_TAC[]] THEN
  REWRITE_TAC[node_field_over] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_OF_SUBRING_FRACTIONS] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_IN_INSERT;
              NOT_IN_EMPTY; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    CONJ_TAC THEN USE_THEN "frac" MATCH_MP_TAC THEN EXPAND_TAC "a1" THEN
    REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `c:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(c:B) IN v` THENL
   [USE_THEN "frac" MATCH_MP_TAC THEN USE_THEN "cint" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[coeff_subring; IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c = ring_0 (k0:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_0 (k0:B ring) IN v)` THEN
    ASM_SIMP_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k0 c IN coeff_subring (v:B->bool) Kf` ASSUME_TAC THENL
   [REWRITE_TAC[coeff_subring; IN_INTER] THEN ASM_SMT_TAC[IN_SUBFIELD_INV];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k0) (laurent_const k0 (c:B))
      (laurent_const k0 (ring_inv k0 c)) = ring_1(laurent_field k0)`
  (LABEL_TAC "pe") THENL
   [USE_THEN "ch" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_INV;
                   FIELD_MUL_RINV; MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_1(laurent_field (k0:B ring))`;
    `laurent_const k0 (ring_inv k0 (c:B))`] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN REMOVE_THEN "pe" MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Units of the first valuation ring of a prolongation tuple                 *)
(* ------------------------------------------------------------------------- *)

(* A function of level N q with coefficients in v one of which is 1 is a     *)
(* unit of the first valuation ring: its first residue is its                *)
(* coefficientwise reduction, which is not 0.                                *)
let X0NQ_TUPLE_PRIMITIVE_UNIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 y i.
     field k0 /\ field k /\ field kr /\ ~(N = 0) /\ valuation_subring k0 v /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     prolongation_tuple k k0 hq q N v red (kr,res)
         (redbar,iota,(w1,r1),(w2,r2)) /\
     y IN laurent_integral_coeffs k0 v /\ y IN
         ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
     laurent_coeff k0 i y = ring_1 k0
     ==> y IN w1 /\ ~(y = ring_0(modular_function_field_bar k0 hq (N * q))) /\
         ring_inv (modular_function_field_bar k0 hq (N * q)) y IN w1`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 fk fkr nz vs hred hres pt yi yf y1" THEN
  SUBGOAL_THEN `(v:B->bool) subring_of k0` ASSUME_TAC THENL
   [USE_THEN "vs" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
                 `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`;
                 `redbar:C->A`;
                     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))`;
                     `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`;
                     `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r2:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`;
                 `y:((1->num)->B)#((1->num)->B)->bool`]
                     X0NQ_TUPLE_INTEGRAL_RESIDUE) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yw") (LABEL_TAC "ry")) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `red:B->A`;
      `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_COEFFMAP_INTEGRAL) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(MP_TAC o SPEC `i:int` o CONJUNCT2) THEN
  USE_THEN "y1" SUBST1_TAC THEN
  USE_THEN "hred" (SUBST1_TAC o REWRITE_RULE[CONJUNCT2 SUBRING_GENERATED] o
    MATCH_MP RING_HOMOMORPHISM_1) THEN
  DISCH_THEN(LABEL_TAC "c1") THEN
  SUBGOAL_THEN
   `~(laurent_coeffmap ((k0:B ring),(k:A ring)) red
       (y:((1->num)->B)#((1->num)->B)->bool) =
      ring_0(x0_function_field (k:A ring) N))`
  (LABEL_TAC "rnz") THENL
   [REWRITE_TAC[x0_function_field; CONJUNCT2 SUBFIELD_GENERATED] THEN
    DISCH_TAC THEN REMOVE_THEN "c1" MP_TAC THEN ASM_SIMP_TAC[LRF_COEFF_0] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
                 `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`;
                 `redbar:C->A`;
                     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))`;
                     `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`;
                     `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r2:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`]
    X0NQ_TUPLE_RESIDUE_KERNELS) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(MP_TAC o SPEC `y:((1->num)->B)#((1->num)->B)->bool` o CONJUNCT1)
      THEN
  ASM_REWRITE_TAC[o_THM; DE_MORGAN_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The first side: divisibility by the uniformizer in the first valuation    *)
(* ring                                                                      *)
(* ------------------------------------------------------------------------- *)

(* Three identities of commutative rings for the proof below.                *)
let mg_x0ncv_inverse_identity = RING_RULE
 `!r (z:A) c ci d y1 y1i y2.
     z IN ring_carrier r /\ c IN ring_carrier r /\ ci IN ring_carrier r /\
     d IN ring_carrier r /\ y1 IN ring_carrier r /\ y1i IN ring_carrier r /\
     y2 IN ring_carrier r /\
     ring_mul r c ci = ring_1 r /\ ring_mul r y1 y1i = ring_1 r /\
     ring_mul r z (ring_mul r d y2) = ring_mul r c y1
     ==> ring_mul r z (ring_mul r (ring_mul r d ci) (ring_mul r y1i y2)) =
         ring_1 r`;;

let mg_x0ncv_quotient_identity = RING_RULE
 `!r (z:A) c d di y1 y2 y2i p dd.
     z IN ring_carrier r /\ c IN ring_carrier r /\ d IN ring_carrier r /\
     di IN ring_carrier r /\ y1 IN ring_carrier r /\ y2 IN ring_carrier r /\
     y2i IN ring_carrier r /\ p IN ring_carrier r /\ dd IN ring_carrier r /\
     ring_mul r d di = ring_1 r /\ ring_mul r y2 y2i = ring_1 r /\
     ring_mul r z (ring_mul r d y2) = ring_mul r c y1 /\
     ring_mul r c di = ring_mul r p dd
     ==> z = ring_mul r p (ring_mul r dd (ring_mul r y1 y2i))`;;

let mg_x0ncv_pair_identity = RING_RULE
 `!r (c:A) ci d di.
     c IN ring_carrier r /\ ci IN ring_carrier r /\ d IN ring_carrier r /\
     di IN ring_carrier r /\
     ring_mul r c ci = ring_1 r /\ ring_mul r d di = ring_1 r
     ==> ring_mul r (ring_mul r d ci) (ring_mul r c di) = ring_1 r`;;

(* A function z of the field over Kf of level N q that lies in the first     *)
(* valuation ring and has first residue 0 is the constant vpi times an       *)
(* element of that ring: z is (c / d) (y1 / y2) with c, d in v INTER Kf and  *)
(* units y1, y2 of the first valuation ring; d / c cannot lie in v (z would  *)
(* be a unit), so c / d lies in v, is killed by the reduction, and is vpi    *)
(* times an element of v INTER Kf.                                           *)
let X0NQ_TUPLE_FIELD_OVER_FST_DIVISIBLE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q N v (red:B->A) (kr:C ring)
    (res:B->C) redbar iota w1 r1 w2 r2 Kf vpi z.
     field k0 /\ ring_homomorphism(rational_field,k0) hq /\ field k /\
     field kr /\ ~(N = 0) /\ ~(q = 0) /\ valuation_subring k0 v /\
     ring_homomorphism(subring_generated k0 v,k) red /\
     ring_homomorphism(subring_generated k0 v,kr) res /\
     (!a. a IN v ==> (red a = ring_0 k <=> a = ring_0 k0 \/ ~(ring_inv k0 a IN
         v))) /\ prolongation_tuple k k0 hq q N v red (kr,res)
         (redbar,iota,(w1,r1),(w2,r2)) /\
     Kf subfield_of k0 /\ DVR(subring_generated k0 (coeff_subring v Kf)) /\
     vpi IN coeff_subring v Kf /\ (!d. d IN coeff_subring v Kf ==> (red d =
         ring_0 k <=> ?d'. d' IN coeff_subring v Kf /\ d = ring_mul k0 vpi d'))
         /\
     z IN node_field_over k0 (N * q) Kf /\ z IN w1 /\
     iota(r1 z) = ring_0(x0_function_field k N)
     ==> ?b. b IN w1 /\ z = ring_mul (modular_function_field_bar k0 hq (N * q))
         (laurent_const k0 vpi) b`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 hq fk fkr nz qz vs hred hres hker pt kf dvr vp unif zk zw \
             rz" THEN
  USE_THEN "vs" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th) in
    ASSUME_TAC(el 1 cs) THEN LABEL_TAC "val" (el 2 cs)) THEN
  SUBGOAL_THEN `~(ring_0 (k0:B ring) = ring_1 k0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN v ==> x IN ring_carrier k0` (LABEL_TAC "vc") THENL
   [UNDISCH_TAC `(v:B->bool) subring_of k0` THEN SIMP_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  USE_THEN "kf" (ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN `coeff_subring (v:B->bool) Kf subring_of k0` (LABEL_TAC "cs")
  THENL [ASM_SIMP_TAC[coeff_subring; SUBRING_OF_INTER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B. d IN coeff_subring v Kf
          ==> d IN v /\ d IN Kf /\ d IN ring_carrier k0`
  (LABEL_TAC "csm") THENL
   [GEN_TAC THEN REWRITE_TAC[coeff_subring; IN_INTER] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  USE_THEN "fe" (ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_extension]) THEN
  USE_THEN "fe" (LABEL_TAC "ch" o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM)
  THEN
  STRIP_ASSUME_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
    MODULAR_FUNCTION_FIELD_BAR_OPERATIONS) THEN
  USE_THEN "pt" (MP_TAC o GEN_REWRITE_RULE I [PROLONGATION_TUPLE]) THEN
  REWRITE_TAC[regular_prolongation] THEN
  INTRO_TAC "t1 t2 t3 t4 (v1 c1 g1 i1 ke1 s1 e1) (v2 c2 g2 i2 ke2 s2 e2) \
             t7 t8 t9 t10 t11" THEN
  MAP_EVERY (fun l -> REMOVE_THEN l (K ALL_TAC))
   ["t7"; "t8"; "t9"; "t10"; "t11"] THEN
  SUBGOAL_THEN `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool) subring_of
      (modular_function_field_bar (k0:B ring) hq (N * q))` (LABEL_TAC "w1s")
      THENL
   [USE_THEN "v1" MP_TAC THEN SIMP_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN (w1:(((1->num)->B)#((1->num)->B)->bool)->bool) ==> x
      IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
      (LABEL_TAC "w1c")
  THENL [USE_THEN "w1s" MP_TAC THEN SIMP_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:B. c IN ring_carrier k0 ==> laurent_const k0 c IN
       ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  (LABEL_TAC "cc") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k0:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  mg_x0node_use "csm" [`vpi:B`] [] THEN STRIP_TAC THEN
  ASM_CASES_TAC `z = ring_0(modular_function_field_bar (k0:B ring) hq (N * q))`
      THENL
   [EXISTS_TAC `ring_0(modular_function_field_bar (k0:B ring) hq (N * q))` THEN
    ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
                 `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`;
                 `redbar:C->A`;
                     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))`;
                     `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`;
                     `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r2:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`]
    X0NQ_TUPLE_RESIDUE_KERNELS) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(MP_TAC o SPEC `z:((1->num)->B)#((1->num)->B)->bool` o CONJUNCT1)
      THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(LABEL_TAC "ninv") THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `Kf:B->bool`]
    NODE_FIELD_OVER_SUBSET_BAR) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[MULT_EQ_0] THEN
     UNDISCH_TAC `(Kf:B->bool) subring_of k0` THEN SIMP_TAC[subring_of];
     ALL_TAC]) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(LABEL_TAC "kb") THEN
  SUBGOAL_THEN
   `!u. u IN laurent_integral_coeffs k0 (coeff_subring v Kf)
        ==> u IN laurent_integral_coeffs (k0:B ring) v`
  (LABEL_TAC "iv") THENL
   [GEN_TAC THEN REWRITE_TAC[LAURENT_INTEGRAL_COEFFS; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:int` THEN
    mg_x0node_use "csm" [`laurent_coeff (k0:B ring) j u`] [] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`; `v:B->bool`;
                 `Kf:B->bool`; `z:((1->num)->B)#((1->num)->B)->bool`]
                     NODE_FIELD_OVER_INTEGRAL_FRACTIONS)
  THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:((1->num)->B)#((1->num)->B)->bool` (X_CHOOSE_THEN
      `y':((1->num)->B)#((1->num)->B)->bool` (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
     ["yi",0; "yk",1; "y'i",2; "y'k",3; "y'nz",4; "zy",5]))) THEN
  SUBGOAL_THEN
   `z IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\ y
       IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    y' IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(y = ring_0(modular_function_field_bar (k0:B ring) hq (N *
      q)))` (LABEL_TAC "ynz") THENL
   [REMOVE_THEN "zy" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `coeff_subring (v:B->bool) Kf`;
      `y:((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_INTEGRAL_COEFFS_PRIMITIVE_PART) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN
      `y1:((1->num)->B)#((1->num)->B)->bool` (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
     ["cS",0; "cnz",1; "y1i",2; "cy1",3; "y1d",4] THEN
    X_CHOOSE_THEN `i1:int` (LABEL_TAC "y11") (el 5 cs)))) THEN
  mg_x0node_use "csm" [`c:B`] [] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k0 (c:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `y1 IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N
      * q))` (LABEL_TAC "y1f") THENL
   [REMOVE_THEN "y1d" SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REMOVE_THEN "y1d" (K ALL_TAC) THEN
  mg_x0node_use "iv" [`y1:((1->num)->B)#((1->num)->B)->bool`] [] THEN DISCH_TAC
      THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
                 `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`;
                 `redbar:C->A`;
                     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))`;
                     `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`;
                     `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r2:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`;
                 `y1:((1->num)->B)#((1->num)->B)->bool`; `i1:int`]
                     X0NQ_TUPLE_PRIMITIVE_UNIT) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y1w") (CONJUNCTS_THEN2
    (LABEL_TAC "y1nz") (LABEL_TAC "y1v"))) THEN
  MP_TAC(ISPECL [`k0:B ring`; `coeff_subring (v:B->bool) Kf`;
      `y':((1->num)->B)#((1->num)->B)->bool`]
    LAURENT_INTEGRAL_COEFFS_PRIMITIVE_PART) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B` (X_CHOOSE_THEN
      `y2:((1->num)->B)#((1->num)->B)->bool` (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i cs))
     ["dS",0; "dnz",1; "y2i",2; "dy2",3; "y2d",4] THEN
    X_CHOOSE_THEN `i2:int` (LABEL_TAC "y21") (el 5 cs)))) THEN
  mg_x0node_use "csm" [`d:B`] [] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k0 (d:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `y2 IN ring_carrier(modular_function_field_bar (k0:B ring) hq (N
      * q))` (LABEL_TAC "y2f") THENL
   [REMOVE_THEN "y2d" SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REMOVE_THEN "y2d" (K ALL_TAC) THEN
  mg_x0node_use "iv" [`y2:((1->num)->B)#((1->num)->B)->bool`] [] THEN DISCH_TAC
      THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `N:num`;
                 `v:B->bool`; `red:B->A`; `kr:C ring`; `res:B->C`;
                 `redbar:C->A`;
                     `(iota:(((1->num)->C)#((1->num)->C)->bool)->
                     (((1->num)->A)#((1->num)->A)->bool))`;
                     `(w1:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r1:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`;
                     `(w2:(((1->num)->B)#((1->num)->B)->bool)->bool)`;
                     `(r2:(((1->num)->B)#((1->num)->B)->bool)->
                     (((1->num)->C)#((1->num)->C)->bool))`;
                 `y2:((1->num)->B)#((1->num)->B)->bool`; `i2:int`]
                     X0NQ_TUPLE_PRIMITIVE_UNIT) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "y2w") (CONJUNCTS_THEN2
    (LABEL_TAC "y2nz") (LABEL_TAC "y2v"))) THEN
  SUBGOAL_THEN
   `ring_mul k0 c (ring_inv k0 (c:B)) = ring_1 k0 /\
    ring_mul k0 d (ring_inv k0 (d:B)) = ring_1 k0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_const k0 (c:B) IN ring_carrier(modular_function_field_bar (k0:B
       ring) hq (N * q)) /\
    laurent_const k0 (d:B) IN ring_carrier(modular_function_field_bar (k0:B
        ring) hq (N * q)) /\
    laurent_const k0 (ring_inv k0 c) IN ring_carrier(modular_function_field_bar
        (k0:B ring) hq (N * q)) /\
    laurent_const k0 (ring_inv k0 d) IN ring_carrier(modular_function_field_bar
        (k0:B ring) hq (N * q)) /\
    ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) y1 IN
        ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) y2 IN
        ring_carrier(modular_function_field_bar (k0:B ring) hq (N * q))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) (laurent_const
       k0 c) (laurent_const k0 (ring_inv k0 c)) =
    ring_1(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) (laurent_const
        k0 d) (laurent_const k0 (ring_inv k0 d)) =
    ring_1(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) y1 (ring_inv
        (modular_function_field_bar (k0:B ring) hq (N * q)) y1) =
        ring_1(modular_function_field_bar (k0:B ring) hq (N * q)) /\
    ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) y2 (ring_inv
        (modular_function_field_bar (k0:B ring) hq (N * q)) y2) =
        ring_1(modular_function_field_bar (k0:B ring) hq (N * q))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ch" (fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   MATCH_MP RING_HOMOMORPHISM_1 th; FIELD_MUL_RINV]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k0 d (ring_inv k0 (c:B)) IN ring_carrier k0 /\
    ring_mul k0 c (ring_inv k0 (d:B)) IN ring_carrier k0 /\
    ring_mul k0 (ring_mul k0 d (ring_inv k0 c))
                (ring_mul k0 c (ring_inv k0 d)) = ring_1 k0`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ee")))
  THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k0:B ring`; `c:B`; `ring_inv k0 (c:B)`; `d:B`;
                   `ring_inv k0 (d:B)`] mg_x0ncv_pair_identity) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `e' = ring_mul k0 (d:B) (ring_inv k0 c)` THEN
  ABBREV_TAC `e = ring_mul k0 (c:B) (ring_inv k0 d)` THEN
  SUBGOAL_THEN `~((e':B) IN v)` (LABEL_TAC "nev") THENL
   [DISCH_TAC THEN REMOVE_THEN "ninv" MP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) z =
      ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
       (ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
           (laurent_const k0 d) (laurent_const k0 (ring_inv k0 c)))
       (ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) (ring_inv
           (modular_function_field_bar (k0:B ring) hq (N * q)) y1) y2)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_MUL] THEN
      MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
          `z:((1->num)->B)#((1->num)->B)->bool`; `laurent_const k0 (c:B)`;
                     `laurent_const k0 (ring_inv k0 (c:B))`;
                     `laurent_const k0 (d:B)`;
                        `y1:((1->num)->B)#((1->num)->B)->bool`;
                     `ring_inv (modular_function_field_bar (k0:B ring) hq (N *
                        q)) (y1:((1->num)->B)#((1->num)->B)->bool)`;
                        `y2:((1->num)->B)#((1->num)->B)->bool`]
        mg_x0ncv_inverse_identity) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q))
           (laurent_const k0 d)
          (laurent_const k0 (ring_inv k0 c)) = laurent_const k0 (e':B)`
      SUBST1_TAC THENL
       [USE_THEN "ch" (fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]);
        ALL_TAC] THEN
      mg_x0node_use "c1" [`e':B`] [] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B) IN v` ASSUME_TAC THENL
   [USE_THEN "val" (MP_TAC o SPEC `e':B`) THEN
    SUBGOAL_THEN `ring_inv k0 (e':B) = e` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "ee" MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(red:B->A) e = ring_0 k` ASSUME_TAC THENL
   [mg_x0node_use "hker" [`e:B`] [] THEN DISCH_THEN SUBST1_TAC THEN
    DISJ2_TAC THEN
    SUBGOAL_THEN `ring_inv k0 (e:B) = e'` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:B) IN coeff_subring v Kf` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[coeff_subring; IN_INTER] THEN EXPAND_TAC "e" THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "unif" (MP_TAC o SPEC `e:B`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':B` (CONJUNCTS_THEN2 (LABEL_TAC "d'S")
    (LABEL_TAC "ed'" o SYM))) THEN
  mg_x0node_use "csm" [`d':B`] [] THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) (laurent_const
       k0 (d':B))
      (ring_mul (modular_function_field_bar (k0:B ring) hq (N * q)) y1
          (ring_inv (modular_function_field_bar (k0:B ring) hq (N * q)) y2))`
          THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [mg_x0node_use "c1" [`d':B`] [] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`modular_function_field_bar (k0:B ring) hq (N * q)`;
      `z:((1->num)->B)#((1->num)->B)->bool`; `laurent_const k0 (c:B)`;
                 `laurent_const k0 (d:B)`;
                 `laurent_const k0 (ring_inv k0 (d:B))`;
                     `y1:((1->num)->B)#((1->num)->B)->bool`;
                 `y2:((1->num)->B)#((1->num)->B)->bool`; `ring_inv
                     (modular_function_field_bar (k0:B ring) hq (N * q))
                     (y2:((1->num)->B)#((1->num)->B)->bool)`;
                 `laurent_const k0 (vpi:B)`; `laurent_const k0 (d':B)`]
    mg_x0ncv_quotient_identity) THEN
  (ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]]) THEN
  ASM_SIMP_TAC[] THEN
  USE_THEN "ch" (fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]));;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag as they were.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_x0node_gauss_base_saved_interface;;
type_invention_error := mg_x0node_gauss_base_saved_tie;;
