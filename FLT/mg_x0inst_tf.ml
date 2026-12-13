(* ========================================================================= *)
(* THE TORSION OF J_0(N q) AT A PRIME q NOT DIVIDING N: THE INERTIA GROUP.   *)
(*                                                                           *)
(* k is an algebraic closure of the rationals (through h), (v,m) a valuation *)
(* ring of k with its maximal ideal over the prime q, N a level prime to q.  *)
(* The function field of X_0(N q) over k has a covering by two charts with   *)
(* annuli over the supersingular places (X0NQ_COVERING_PARAMETERS), for      *)
(* every residue field of v and every absolute value with unit ball v.       *)
(*                                                                           *)
(*  - VALUATION_SUBRING_RESIDUE_COSET_PRESENTATION: the                      *)
(*    quotient of a valuation ring by its maximal ideal is a field, the      *)
(*    coset map is a homomorphism onto it, and its kernel is the set of the  *)
(*    nonunits.                                                              *)
(*  - X0NQ_SETTING_EXISTS: the base of the covering exists: a residue field  *)
(*    of v on the cosets of m and an absolute value with unit ball v.        *)
(*  - JZERO_INERTIA_MONODROMY_INVARIANT: for a class x of J_0(N q) of order  *)
(*    prime to q and sg in the inertia group at (v,m), the class sg x / x is *)
(*    fixed by the whole inertia group. By the monodromy theorem of a        *)
(*    covering by two charts at the witnesses of the covering                *)
(*    (X0NQ_INERTIA_MONODROMY_FIXED).                                        *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_tf_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_group_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_cover.ml";;
type_invention_error := false;;
needs "FLT/mg_x0node_attach.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_params.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_corr_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_hom.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one_push.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_one_corr.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ribbon.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
type_invention_error := false;;
needs "FLT/mg_abv_exists.ml";;
type_invention_error := false;;
needs "FLT/mg_x0inst_torsion.ml";;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_x0inst_descent.ml";;
type_invention_error := true;;

let mg_x0inst_tf_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The residue field of a valuation ring as the quotient by its maximal      *)
(* ideal.                                                                    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_RESIDUE_COSET_PRESENTATION = prove
 (`!(k:A ring) v m.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m
        ==> field(quotient_ring (subring_generated k v) m) /\
            ring_homomorphism
              (subring_generated k v,quotient_ring (subring_generated k v) m)
              (ring_coset (subring_generated k v) m) /\
            IMAGE (ring_coset (subring_generated k v) m) v =
            ring_carrier(quotient_ring (subring_generated k v) m) /\
            (!a. a IN v
                 ==> (ring_coset (subring_generated k v) m a =
                      ring_0 (quotient_ring (subring_generated k v) m) <=>
                      a = ring_0 k \/ ~(ring_inv k a IN v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_carrier(subring_generated k v) = (v:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING; RING_HOMOMORPHISM_RING_COSET] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING] THEN SET_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ========================================================================= *)
(* THE BASE OF THE COVERING.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A valuation ring (v,m) over q of an algebraic closure of the rationals    *)
(* has a residue field on the cosets of m and is the unit ball of an         *)
(* absolute value: the antecedent of X0NQ_COVERING_PARAMETERS.               *)
(* ------------------------------------------------------------------------- *)

let X0NQ_SETTING_EXISTS = prove
 (`!(k0:B ring) (hq:real->B) N q v m.
        algebraically_closed_field k0 /\
        algebraic_extension (rational_field,k0) hq /\
        ~(N = 0) /\ prime q /\ ~(q divides N) /\
        valuation_lies_over k0 (v,m) q
        ==> ?(k:(B->bool) ring) red abv.
              field k0 /\ algebraically_closed_field k0 /\
              algebraic_extension(rational_field,k0) hq /\ prime q /\
              ~(N = 0) /\ ~(q divides N) /\
              valuation_lies_over k0 (v,m) q /\
              field k /\ ring_homomorphism(subring_generated k0 v,k) red /\
              IMAGE red v = ring_carrier k /\
              (!a. a IN v ==> (red a = ring_0 k <=>
                               a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
              absolute_value k0 abv /\
              (!a. a IN ring_carrier k0 ==> (a IN v <=> abv a <= &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_RESIDUE_COSET_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`; `m:B->bool`]
    QBAR_VALUATION_LIES_OVER_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `abv:B->real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`quotient_ring (subring_generated (k0:B ring) v) m`;
    `ring_coset (subring_generated (k0:B ring) v) m`; `abv:B->real`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[algebraically_closed_field]);;

(* ========================================================================= *)
(* THE INERTIA GROUP ON THE CLASSES OF ORDER PRIME TO q.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a class x of J_0(N q) of order prime to q and sg in the inertia group *)
(* at (v,m), the class sg x / x is fixed by every element of the inertia     *)
(* group.                                                                    *)
(* ------------------------------------------------------------------------- *)

let JZERO_INERTIA_MONODROMY_INVARIANT = prove
 (`!(k:B ring) (h:real->B) (N:num) (q:num) v m sg x.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(N = 0) /\ prime q /\ ~(q divides N) /\
    valuation_lies_over k (v,m) q /\
    sg IN group_carrier(inertia_group (rational_field,k) h
                          (subring_generated k v) m) /\
    x IN group_carrier(jzero k h (N * q)) /\
    prime_to_torsion q (jzero k h (N * q)) x
    ==> let jq = jzero k h (N * q)
        and gal = \s. IMAGE (frag_extend (frag_of o
                         IMAGE (laurent_coeffmap (k,k) s))) in
        !s. s IN group_carrier(inertia_group (rational_field,k) h
                                 (subring_generated k v) m)
            ==> gal s (group_mul jq (gal sg x) (group_inv jq x)) =
                group_mul jq (gal sg x) (group_inv jq x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `m:B->bool`] X0NQ_SETTING_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:(B->bool) ring` (X_CHOOSE_THEN
    `red:B->(B->bool)` (X_CHOOSE_THEN `abv:B->real` (LABEL_TAC "set")))) THEN
  (* the covering with its witnesses *)
  MG_X8_SPECL_TAC
   [Xv "kk"; Xv "k"; Xv "h"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"] X0NQ_COVERING_PARAMETERS THEN
  ANTS_TAC THENL [USE_THEN "set" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  (* the monodromy at these witnesses *)
  MG_X8_SPECL_TAC
   [Xv "kk"; Xv "k"; Xv "h"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
    Xv "abv"; Xv "sp"; Xv "sppic"; Xv "kk"; Xv "red"; Xv "redbar";
    Xv "iota"; Xv "w1"; Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom";
    Xv "t1"; Xv "t2"; Xv "qe"; Xv "wd"; Xv "xs"; Xv "sg"; Xv "x"]
   X0NQ_INERTIA_MONODROMY_FIXED THEN
  ANTS_TAC THENL
   [USE_THEN "set" (fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> ACCEPT_TAC th ORELSE
                         (MP_TAC th THEN SIMP_TAC[]))]);;

the_interface := mg_x0inst_tf_saved_interface;;
type_invention_error := mg_x0inst_tf_saved_tie;;
