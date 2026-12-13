(* ========================================================================= *)
(* THE MODULAR CURVE X_0(N q) AT A PRIME q NOT DIVIDING N: THE RESIDUE FIELD *)
(* AND THE RESIDUE CURVE OF A VALUATION OVER q.                              *)
(*                                                                           *)
(* For a valuation ring v over q of an algebraically closed field k0 that is *)
(* algebraic over the rationals, with residue field (k,red):                 *)
(*  - q lies in v, is not 0 and not a unit of v; k is algebraically closed   *)
(*    of characteristic q; red vanishes exactly on the nonunits of v         *)
(*    (X0NQ_COVER_RESIDUE_FIELD);                                            *)
(*  - the function field of X_0(N) over k, with constants through red, is a  *)
(*    curve over the image of its constants and finitely generated over it,  *)
(*    and its genus there is its genus over k (X0NQ_COVER_RESIDUE_CURVE);    *)
(*  - the node integers of a prolongation tuple are functions of level N q   *)
(*    (X0NQ_COVER_NODE_INTEGERS_CARRIER).                                    *)
(* A product with a factor in a proper ideal is not a unit                   *)
(* (RING_UNIT_PRODUCT_NOT_IN_PROPER_IDEAL); an element whose absolute value  *)
(* is that of p^n is a unit of the unit ball times p^n                       *)
(* (ABSOLUTE_VALUE_EQ_POW_UNIT).                                             *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 5 theorems of this file are kept.    *)

let mg_x0model_cover_base_saved_tie = !type_invention_error;;
(* The needs lines. The covering vocabulary comes first: its files of        *)
(* glued curves use the name places as a variable and must be read before    *)
(* ANT/number_field_places.ml, which the files of the model bring.           *)
type_invention_error := false;;
needs "FLT/mg_cover_defs.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
(* The homes of the theorems of the tree that the proofs cite, each file     *)
(* read under the numeral priorities of its own fresh load.                  *)
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvegoodred.ml";;
type_invention_error := false;;
needs "FLT/curvebcdivisible.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "100/green.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefinitefield.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstlspace.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstfibre.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstgenus.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curveconstdescent.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/curvepathintegral.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefrobfixed.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvefrobendo.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
needs "FLT/curvefrobdivisor.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/curvepic0finite.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_ffbar.ml";;
type_invention_error := false;;
needs "FLT/modcurve_ssuniformiser.ml";;
type_invention_error := false;;
needs "FLT/modcurve_frobssplaces.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/curveannulusabv.ml";;
type_invention_error := false;;
needs "FLT/ssplacesfinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := true;;

let mg_x0model_cover_base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An element whose absolute value is that of p^n is a unit of the unit ball *)
(* times p^n.                                                                *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_EQ_POW_UNIT = prove
 (`!(k:A ring) v abv a p n.
        field k /\ absolute_value k abv /\
        (!c. c IN ring_carrier k ==> (c IN v <=> abv c <= &1)) /\
        a IN ring_carrier k /\ p IN ring_carrier k /\ ~(p = ring_0 k) /\
        abv a = abv p pow n
        ==> ?u. u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v /\
                a = ring_mul k u (ring_pow k p n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow k (p:A) n IN ring_carrier k /\ ~(ring_pow k p n = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) (ring_pow k p n) = abv p pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((abv:A->real) p pow n = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (ring_pow k (p:A) n) IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ABBREV_TAC `u:A = ring_mul k a (ring_inv k (ring_pow k p n))` THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) u = &1` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `a:A`;
                   `ring_inv k (ring_pow k (p:A) n)`] ABSOLUTE_VALUE_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `ring_pow k (p:A) n`]
      ABSOLUTE_VALUE_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV];
    ALL_TAC] THEN
  EXISTS_TAC `u:A` THEN
  SUBGOAL_THEN `(abv:A->real) (ring_inv k u) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `u:A`] ABSOLUTE_VALUE_INV) THEN
    ASM_REWRITE_TAC[REAL_INV_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; REAL_LE_REFL] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_EQ_0; RING_0; REAL_ARITH `~(&1 = &0)`];
    EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID]]);;

(* ========================================================================= *)
(* THE BASE: THE RESIDUE FIELD OF A VALUATION OVER q.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a valuation ring v over q of an algebraically closed field k0 that is *)
(* algebraic over the rationals, with residue field (k,red): q lies in v, is *)
(* not 0 and not a unit of v; k is algebraically closed (so perfect) of      *)
(* characteristic q; and red vanishes exactly on the nonunits of v.          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVER_RESIDUE_FIELD = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q v m (red:B->A).
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        valuation_lies_over k0 (v,m) q /\ field k /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v)))
        ==> valuation_subring k0 v /\ ring_of_num k0 q IN v /\
            ~(ring_of_num k0 q = ring_0 k0) /\
            ~(ring_inv k0 (ring_of_num k0 q) IN v) /\
            ring_char k = q /\ algebraically_closed_field k /\
            perfect_field k /\
            (!c. c IN v
                 ==> (red c = ring_0 k <=>
                      ~ring_unit (subring_generated k0 v) c))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk0 ac alg pq vl fk hr im ker" THEN
  USE_THEN "vl" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [valuation_lies_over]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `ring_char (k0:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `k0:B ring`; `hq:real->B`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_CHAR_EQ_0; RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES;
                REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k0:B ring) q = ring_0 k0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num (k0:B ring) q IN v /\
    ~(ring_inv k0 (ring_of_num k0 q) IN v)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
      VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_of_int (k0:B ring) (&q) IN m` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_INT_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (k:A ring) = q` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_of_num (k:A ring) q = ring_0 k` MP_TAC THENL
     [MP_TAC(ISPECL [`subring_generated (k0:B ring) v`; `k:A ring`;
                     `red:B->A`] RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "ker" (fun th -> ASM_SIMP_TAC[th]);
      REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
      ASM_MESON_TAC[prime; RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraically_closed_field (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `k:A ring`; `red:B->A`]
      VALUATION_SUBRING_RESIDUE_ALGCLOSED) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  X_GEN_TAC `c:B` THEN DISCH_TAC THEN
  USE_THEN "ker" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN `(c:B) IN ring_carrier k0` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_unit; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_CASES_TAC `c:B = ring_0 k0` THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_MUL_LZERO; FIELD_NONTRIVIAL; subring_of; SUBSET];
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [ASM_SMT_TAC[FIELD_MUL_RINV; RING_RINV_UNIQUE; subring_of; SUBSET];
      ASM_SMT_TAC[FIELD_MUL_RINV]]]);;

(* ------------------------------------------------------------------------- *)
(* The residue curve: the function field of X_0(N) over k, with constants    *)
(* through red, is a curve over the image of its constants and finitely      *)
(* generated over it, and its genus there is its genus over k. (The covering *)
(* speaks of the residue curve over the subfield generated by the image of   *)
(* v; the tree's theorems on the function field speak of it over k.)         *)
(* ------------------------------------------------------------------------- *)

let X0NQ_COVER_RESIDUE_CURVE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v (red:B->A) w r.
        field k0 /\ algebraically_closed_field k0 /\
        algebraic_extension(rational_field,k0) hq /\
        valuation_subring k0 v /\ field k /\ algebraically_closed_field k /\
        ~(N = 0) /\ prime q /\
        ring_homomorphism(subring_generated k0 v,k) red /\
        IMAGE red v = ring_carrier k /\
        (!a. a IN v ==> (red a = ring_0 k <=>
                         a = ring_0 k0 \/ ~(ring_inv k0 a IN v))) /\
        regular_prolongation
         (k0,modular_function_field_bar k0 hq (N * q)) (laurent_const k0) v
         (x0_function_field k N,laurent_const k o red) (w,r)
        ==> curve_over
             (subfield_generated (x0_function_field k N)
                (IMAGE (laurent_const k o red) v),x0_function_field k N) I /\
            finitely_generated_extension
             (subfield_generated (x0_function_field k N)
                (IMAGE (laurent_const k o red) v),x0_function_field k N) I /\
            curve_genus
             (subfield_generated (x0_function_field k N)
                (IMAGE (laurent_const k o red) v),x0_function_field k N) I =
            curve_genus (k,x0_function_field k N) (laurent_const k)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk0 ac alg vs fk ack nz pq hr im ker rp" THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  (LABEL_TAC "hh") THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension; ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`] X0_FUNCTION_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fe") THEN
  USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `IMAGE (laurent_const k o (red:B->A)) v =
    IMAGE (laurent_const k) (ring_carrier k)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[IMAGE_o]; ALL_TAC] THEN
  ABBREV_TAC
   `kb = subfield_generated (x0_function_field (k:A ring) N)
           (IMAGE (laurent_const k) (ring_carrier k))` THEN
  MP_TAC(ISPECL [`laurent_const (k:A ring)`; `k:A ring`;
                 `x0_function_field (k:A ring) N`]
    RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "iso" o CONJUNCT2) THEN
  SUBGOAL_THEN `field_extension (kb,x0_function_field (k:A ring) N) I`
  (LABEL_TAC "fb") THENL
   [EXPAND_TAC "kb" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraically_closed_field
     (kb:(((1->num)->A)#((1->num)->A)->bool) ring)`
  (LABEL_TAC "ackb") THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `laurent_const (k:A ring)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `c /\ (a /\ b) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `kb:(((1->num)->A)#((1->num)->A)->bool) ring`;
      `x0_function_field (k:A ring) N`; `laurent_const (k:A ring)`;
      `I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_const (k:A ring)`]
     CURVE_GENUS_PIC0_CONSTANT_FIELD_TRANSPORT) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `v:B->bool`;
    `x0_function_field (k:A ring) N`; `laurent_const k o (red:B->A)`;
    `w:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `r:(((1->num)->B)#((1->num)->B)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`]
   REGULAR_PROLONGATION_RESIDUE_CURVE_OVER) THEN
  ASM_REWRITE_TAC[IMAGE_o] THEN ANTS_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_EXTENSION THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "ker" (fun th -> FIRST_ASSUM(fun av ->
      REWRITE_TAC[GSYM(MATCH_MP th av)])) THEN
    MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "im" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
    MATCH_MP_TAC MODULAR_FUNCTION_FIELD_BAR_TRANSCENDENTAL_FINITE THEN
    ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SMT_TAC[PRIME_0];
    REWRITE_TAC[algebraic_extension] THEN
    DISCH_THEN(MP_TAC o SPEC `modular_jq (k:A ring)` o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `N:num`]
      X0_FUNCTION_FIELD_JQ_TRANSCENDENTAL) THEN
    ASM_REWRITE_TAC[transcendental_over] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`laurent_const (k:A ring)`;
      `I:(((1->num)->A)#((1->num)->A)->bool)->
         (((1->num)->A)#((1->num)->A)->bool)`;
      `k:A ring`; `kb:(((1->num)->A)#((1->num)->A)->bool) ring`;
      `x0_function_field (k:A ring) N`; `modular_jq (k:A ring)`]
     ALGEBRAIC_OVER_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension; ring_monomorphism]; SIMP_TAC[]]]);;

the_interface := mg_x0model_cover_base_saved_interface;;
type_invention_error := mg_x0model_cover_base_saved_tie;;
