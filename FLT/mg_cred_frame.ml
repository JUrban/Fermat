(* ========================================================================= *)
(* THE FRAME OF A CONSTANT REDUCTION OF A CURVE.                             *)
(*                                                                           *)
(* A CONSTANT REDUCTION: a function field l of one variable over an          *)
(* algebraically closed field k with a valuation ring v, a regular           *)
(* prolongation (w,r) of v to l (FLT/curveprolong.ml) whose residue          *)
(* field fb is a curve over its constants kb = subfield_generated fb         *)
(* (IMAGE s v), and a map pm from the places of l to the places of fb with   *)
(* THE DIVISOR LAW: for f in w with r f not 0 the push forward by pm of the  *)
(* divisor of f is the divisor of r f. No covering, no chart with nodes, no  *)
(* absolute value: this is what a constant reduction in the sense of         *)
(* FLT/curvebcreduction.ml gives. Nothing is special to modular curves.      *)
(*                                                                           *)
(* A FRAME: a finite set u of places of fb in general position (a function   *)
(* with at most simple poles on u and no other pole is constant), as many    *)
(* as the genus, and a place P0 y of l over every y of u; D0 = the sum of    *)
(* the P0 y, D0s = the sum of the places of u.                               *)
(*                                                                           *)
(* THE THREE RESULTS:                                                        *)
(*  CURVE_CRED_RESIDUE_DISC  a function x of w that is regular on the whole  *)
(*     fibre of a place y of fb and whose residue has order 1 at y is a      *)
(*     coordinate: the fibre of y is a residue disc with x (residue_disc,    *)
(*     FLT/curveresiduedisc.ml);                                             *)
(*  CURVE_CRED_CLASSES  every divisor d of degree 0 whose reduction is       *)
(*     principal is equivalent to (the sum of the Q y) - D0 for exactly one  *)
(*     family of places Q y over the y of u (u in general position);         *)
(*  CURVE_CRED_BASIS  L(3 D0) has a basis of 2 g + 1 elements of w, with 1   *)
(*     among them, whose residues are a basis of L(3 D0s) (equal genera; no  *)
(*     general position).                                                    *)
(* Each is stated on what it uses; CURVE_CRED_FRAME_DISC, _FRAME_CLASSES and *)
(* _FRAME_BASIS are corollaries in a longer form, with clauses that the      *)
(* proofs do not use (finitely generated, equal genera; the frame            *)
(* with a disc and a coordinate z y over every y of u, P0 y its place with   *)
(* z y = 0).                                                                 *)
(*                                                                           *)
(* HOW THE PROOFS GO. The divisor law read on one fibre is the degree law    *)
(* of FLT/mg_cover_one_laws.ml (CURVE_CRED_DEGREE_LAW); with it              *)
(* CHART_FIBRE_REGULAR_OF_DEGREE, CHART_FIBRE_POINTWISE and CHART_FIBRE_DISC *)
(* of FLT/mg_x0model_fibres.ml give the disc. One inequality carries         *)
(* the rest (CURVE_CRED_FIBRE_ORD_LE): if g of w has no pole on the fibre    *)
(* of pm P other than at P, then ord_P g <= ord_(pm P) (r g). The classes:   *)
(* existence is the proof of CURVE_CHART_SECTION (FLT/mg_cover_one.ml)       *)
(* without a covering: a section f of d + D0 by Riemann's inequality, the    *)
(* residue of a scaling of f times a function with the divisor red d has at  *)
(* most simple poles on u, so it is a constant, and the effective divisor    *)
(* div f + d + D0 has the reduction D0s: it is a sum of places Q y over the  *)
(* y of u (FRAG_EXTEND_EFFECTIVE_POINTS). Uniqueness: for a family Q over u  *)
(* a function with at most simple poles on the Q y and no other pole is      *)
(* constant (CURVE_CRED_LIFT_GENERAL_POSITION: subtract its value at a place *)
(* over a place off u; the residue of a scaling of the difference would be   *)
(* a constant with a zero). The basis: 2 g + 1 places q of fb off u with     *)
(* L(3 D0s - their sum) = 0 (CURVE_RR_INFINITE_POINTS_ELL_ZERO), lifts Pq;   *)
(* for all but one of them, q0, a section f_q of 3 D0 - (the sum of the      *)
(* other Pq) (degree g: Riemann's inequality), scaled into w. By the         *)
(* inequality the residue of f_q vanishes at the other places and so not at  *)
(* q; hence the f_q and their residues are independent (CURVE_PLACES_RING_   *)
(* INDEPENDENT), 1 is not in their spans (they vanish at Pq0, at q0), and    *)
(* 2 g + 1 independent elements of a space of dimension 2 g + 1 (Riemann-    *)
(* Roch on both curves, equal genera) span it. No evaluation at points and   *)
(* no function with equal degrees is used.                                   *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS; 1 the setting; 2 the degree law and the         *)
(* inequality; 3 the disc; 4 the classes; 5 the basis.                       *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_cred_frame_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_one_laws.ml";;
type_invention_error := false;;
needs "FLT/curvebcnewplaces.ml";;
type_invention_error := true;;

let mg_cred_frame_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The functions that vanish at a place are closed under linear              *)
(* combinations: a span of functions that vanish at P consists of functions  *)
(* that vanish at P.                                                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_POS_RING_SPAN = prove
 (`!k l (h:A->B) P t.
        field_extension (k,l) h /\ curve_place (k,l) h P /\
        (!x. x IN t /\ x IN ring_carrier l
             ==> x = ring_0 l \/ &0 < curve_ord l P x)
        ==> !x. x IN ring_span (k,l) h t
                ==> x = ring_0 l \/ &0 < curve_ord l P x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `l:B ring`; `t:B->bool`;
    `{x:B | x IN ring_carrier l /\
            (x = ring_0 l \/ &0 < curve_ord l (P:B->bool) x)}`]
   RING_SPAN_MINIMAL) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INTER] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  REWRITE_TAC[RING_0] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ox"))
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "oy"))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    ASM_CASES_TAC `x:B = ring_0 l` THENL
     [REMOVE_THEN "oy" MP_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO];
      ALL_TAC] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THENL
     [REMOVE_THEN "ox" MP_TAC THEN ASM_SIMP_TAC[RING_ADD_RZERO];
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_add l (x:B) y = ring_0 l` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`;
                   `y:B`] CURVE_ORD_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "ox" MP_TAC THEN REMOVE_THEN "oy" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ox"))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    ASM_CASES_TAC `x:B = ring_0 l` THENL
     [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
    ASM_CASES_TAC `a:A = ring_0 k` THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 th; RING_MUL_LZERO]);
      ALL_TAC] THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `a:A`;
                   `x:B`] CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "ox" MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Independence by places: a set of functions is linearly independent over   *)
(* the constants when each of its elements has a place at which it has no    *)
(* zero and all the others vanish.                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACES_RING_INDEPENDENT = prove
 (`!k l (h:A->B) t.
        field_extension (k,l) h /\ t SUBSET ring_carrier l /\
        (!x. x IN t
             ==> ?P. curve_place (k,l) h P /\ ~(x = ring_0 l) /\
                     curve_ord l P x <= &0 /\
                     (!x'. x' IN t /\ ~(x' = x)
                           ==> x' = ring_0 l \/ &0 < curve_ord l P x'))
        ==> ring_independent (k,l) h t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ring_independent; ring_dependent] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `t DELETE (a:B)`] CURVE_ORD_POS_RING_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_DELETE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:B`) THEN ASM_REWRITE_TAC[] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a sum of distinct points given by a family (the form  *)
(* for a set is DEST_FRAG_ITERATE_FRAG_OF of FLT/curvelinsys.ml).            *)
(* ------------------------------------------------------------------------- *)

let DEST_FRAG_ITERATE_FRAG_OF_INJ = prove
 (`!(q:K->A) u a.
        FINITE u /\ (!y y'. y IN u /\ y' IN u /\ q y = q y' ==> y = y')
        ==> dest_frag (iterate frag_add u (\y. frag_of (q y))) a =
            if a IN IMAGE q u then &1 else &0`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DEST_FRAG_SUM; DEST_FRAG_OF] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `y0:K` STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `isum u (\y:K. if y = y0 then &1 else &0:int)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[];
      ASM_REWRITE_TAC[ISUM_DELTA]];
    MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An effective chain whose push forward by a map pm is a sum of distinct    *)
(* points is a sum of points, one over each of them.                         *)
(* ------------------------------------------------------------------------- *)

let FRAG_EXTEND_EFFECTIVE_POINTS = prove
 (`!(pm:A->B) u de.
        FINITE u /\ (!a. &0 <= dest_frag de a) /\
        (!y. dest_frag (frag_extend (frag_of o pm) de) y =
             if y IN u then &1 else &0)
        ==> ?q. (!y. y IN u ==> q y IN frag_support de /\ pm (q y) = y) /\
                de = iterate frag_add u (\y. frag_of (q y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
  INTRO_TAC "fu pos red" THEN
  SUBGOAL_THEN
   `!y:B. FINITE {x:A | x IN frag_support de /\ pm x = y}`
  (LABEL_TAC "fin") THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (de:A frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN u
          ==> ?a:A. {x | x IN frag_support de /\ pm x = y} = {a} /\
                    dest_frag de a = &1`
  MP_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC CHART_FIBRE_ISUM_GE1 THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    USE_THEN "pos" (MP_TAC o SPEC `x:A`) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->A` (LABEL_TAC "q")) THEN
  SUBGOAL_THEN
   `!y:B. y IN u ==> (q:B->A) y IN frag_support de /\ pm (q y) = y`
  (LABEL_TAC "qy") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "q" (fun th ->
      MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `(y:B) IN u`)))) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `(q:B->A) y`) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN frag_support de ==> (pm:A->B) x IN u`
  (LABEL_TAC "inu") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(pm:A->B) x IN u` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`dest_frag (de:A frag)`;
                   `{z:A | z IN frag_support de /\ (pm:A->B) z = pm x}`]
      ISUM_POS_EQ_0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    UNDISCH_TAC `(x:A) IN frag_support de` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `q:B->A` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
  ASM_SIMP_TAC[DEST_FRAG_SUM; DEST_FRAG_OF] THEN
  ASM_CASES_TAC `(a:A) IN frag_support de` THENL
   [SUBGOAL_THEN `(pm:A->B) a IN u` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:B->A) (pm a) = a` ASSUME_TAC THENL
     [USE_THEN "q" (fun th ->
        MP_TAC(CONJUNCT1(MATCH_MP th (ASSUME `(pm:A->B) a IN u`)))) THEN
      GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
      DISCH_THEN(MP_TAC o SPEC `a:A`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `isum u (\y:B. if y = (pm:A->B) a then &1 else &0:int)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[ISUM_DELTA] THEN
      USE_THEN "q" (fun th ->
        MP_TAC(CONJUNCT2(MATCH_MP th (ASSUME `(pm:A->B) a IN u`)))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SMT_TAC[]];
    SUBGOAL_THEN `dest_frag (de:A frag) a = &0` SUBST1_TAC THENL
     [UNDISCH_TAC `~((a:A) IN frag_support de)` THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_EQ_0 THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In a subspace of finite dimension, an independent set with at least as    *)
(* many elements as the dimension spans (the exchange step is the proof of   *)
(* RING_SPAN_OF_LARGE_INDEPENDENT of FLT/mg_ffk_red.ml, whose file lies      *)
(* outside the closure of this one).                                         *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_SUBSET_RING_SPAN_INDEPENDENT = prove
 (`!k l (h:A->B) s t.
        field_extension (k,l) h /\
        submodule k (algebra_module (k,l) h) s /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h) s) /\
        FINITE t /\ t SUBSET s /\ ring_independent (k,l) h t /\
        module_dimension k
         (submodule_generated k (algebra_module (k,l) h) s) <= CARD t
        ==> s SUBSET ring_span (k,l) h t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->bool`]
    SUBMODULE_GENERATED_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sp") (LABEL_TAC "dm"))))) THEN
  SUBGOAL_THEN
   `(b:B->bool) SUBSET ring_carrier l /\ (t:B->bool) SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET s` ASSUME_TAC THENL
   [USE_THEN "sp" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET ring_span (k,l) (h:A->B) t`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ x IN s` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((x:B) IN t)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((x:B) IN ring_span (k,l) (h:A->B) t)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `(x:B) INSERT t`;
                   `b:B->bool`] RING_INDEPENDENT_LE_SPAN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INSERT_SUBSET] THEN
      ASM_SIMP_TAC[RING_INDEPENDENT_INSERT];
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT] THEN
      REMOVE_THEN "dm" MP_TAC THEN
      UNDISCH_TAC
       `module_dimension k
         (submodule_generated k (algebra_module (k,l) (h:A->B)) s) <=
        CARD(t:B->bool)` THEN
      ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "sp" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `ring_span (k,l) (h:A->B) (ring_span (k,l) h t)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SPAN_MONO THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_SPAN_SPAN; SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* Riemann-Roch in large degree with the genus of the curve: over an         *)
(* algebraically closed field L(d) has dimension deg d + 1 - g for           *)
(* deg d > 2 g - 2 (CURVE_RR_GENUS_ALGCLOSED with CURVE_RR_HYPOTHESIS_ELL).  *)
(* ------------------------------------------------------------------------- *)

let CURVE_LSPACE_DIMENSION_LARGE_DEGREE = prove
 (`!k l (h:A->B) d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        &2 * &(curve_genus (k,l) h) - &2 < curve_divisor_degree (k,l) h d
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d)) /\
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) =
            curve_divisor_degree (k,l) h d + &1 - &(curve_genus (k,l) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
   (X_CHOOSE_THEN `kc:(B->bool)frag` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CURVE_LSPACE_ZERO_FINITE_CONSTANTS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_RR_HYPOTHESIS_ELL THEN
    EXISTS_TAC `kc:(B->bool)frag` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Places that kill an L-space: for a divisor d and a finite set b of        *)
(* places there are dim L(d) places outside b whose sum t has L(d - t) = 0   *)
(* (the set form of CURVE_RR_INFINITE_POINTS_ELL_ZERO of                     *)
(* FLT/curvelinsys.ml with the genus of the curve).                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_LSPACE_POINTS_KILL = prove
 (`!k l (h:A->B) d b.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        FINITE b
        ==> ?t. FINITE t /\
                (!w. w IN t ==> curve_place (k,l) h w /\ ~(w IN b)) /\
                CARD t =
                module_dimension k
                 (submodule_generated k (algebra_module (k,l) h)
                   (curve_lspace (k,l) h d)) /\
                curve_lspace (k,l) h
                 (frag_sub d (iterate frag_add t frag_of)) = {ring_0 l}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RR_GENUS_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
   (X_CHOOSE_THEN `kc:(B->bool)frag`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rr")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h frag_0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_ZERO_FINITE_CONSTANTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `INFINITE {w | curve_place (k,l) (h:A->B) w}` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_PLACES_INFINITE THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE] THEN
    MATCH_MP_TAC CURVE_PLACE_EXISTS_ALGCLOSED THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
    `curve_genus (k,l) (h:A->B)`; `d:(B->bool)frag`;
    `{w | curve_place (k,l) (h:A->B) w} DIFF b`]
   CURVE_RR_INFINITE_POINTS_ELL_ZERO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBSET_DIFF; INFINITE_DIFF_FINITE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:(B->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w. w IN t ==> curve_place (k,l) (h:A->B) w /\ ~(w IN b)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(t:(B->bool)->bool) SUBSET {w | curve_place (k,l) (h:A->B) w} DIFF b`
    THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0_SING THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC `free_abelian_group {w | curve_place (k,l) (h:A->B) w}`
          CARRIER_SUBGROUP_OF)) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
  ASM_SIMP_TAC[SUBSET; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Independence of 1 and functions with prescribed zeros: let pl y be a      *)
(* place for every y of a set tb, y0 one of its elements, and f y, for y     *)
(* other than y0, a function that vanishes at the pl y' for y' other than y  *)
(* and not at pl y. Then 1 and the f y are linearly independent, 1 is none   *)
(* of the f y, and f is one to one (CURVE_PLACES_RING_INDEPENDENT; 1 is not  *)
(* in the span of the f y, which vanish at pl y0).                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACES_RING_INDEPENDENT_ONE = prove
 (`!k l (h:A->B) (tb:K->bool) y0 (pl:K->B->bool) (f:K->B).
        field_extension (k,l) h /\ y0 IN tb /\
        (!y. y IN tb ==> curve_place (k,l) h (pl y)) /\
        (!y. y IN tb /\ ~(y = y0)
             ==> f y IN ring_carrier l /\ ~(f y = ring_0 l) /\
                 curve_ord l (pl y) (f y) <= &0) /\
        (!y y'. y IN tb /\ y' IN tb /\ ~(y' = y) /\ ~(y = y0)
                ==> &0 < curve_ord l (pl y') (f y))
        ==> ring_independent (k,l) h
             (ring_1 l INSERT IMAGE f (tb DELETE y0)) /\
            ~(ring_1 l IN IMAGE f (tb DELETE y0)) /\
            (!y y'. y IN tb /\ y' IN tb /\ ~(y = y0) /\ ~(y' = y0) /\
                    f y = f y'
                    ==> y = y')`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe y0 pl fy fz" THEN
  USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  USE_THEN "fe" (ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!y y'. y IN tb /\ y' IN tb /\ ~(y = y0) /\ ~(y' = y0) /\
           (f:K->B) y = f y'
           ==> y = y'`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THEN
    USE_THEN "fz" (MP_TAC o SPECL [`y':K`; `y:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "fy" (MP_TAC o SPEC `y:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(pl:K->B->bool) y0`;
                 `IMAGE (f:K->B) (tb DELETE y0)`]
    CURVE_ORD_POS_RING_SPAN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_DELETE] THEN
    X_GEN_TAC `y:K` THEN REPEAT STRIP_TAC THEN DISJ2_TAC THEN
    USE_THEN "fz" MATCH_MP_TAC THEN ASM_SMT_TAC[];
    DISCH_THEN(LABEL_TAC "sp")] THEN
  SUBGOAL_THEN
   `~(ring_1 l IN ring_span (k,l) (h:A->B) (IMAGE (f:K->B) (tb DELETE y0)))`
  (LABEL_TAC "one") THENL
   [DISCH_THEN(fun th -> USE_THEN "sp" (MP_TAC o C MATCH_MP th)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(pl:K->B->bool) y0`]
      CURVE_ORD_1) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; INT_LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `IMAGE (f:K->B) (tb DELETE y0)`]
    CURVE_PLACES_RING_INDEPENDENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      X_GEN_TAC `y:K` THEN STRIP_TAC THEN
      EXISTS_TAC `(pl:K->B->bool) y` THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_DELETE] THEN
      X_GEN_TAC `y':K` THEN REPEAT STRIP_TAC THEN DISJ2_TAC THEN
      USE_THEN "fz" MATCH_MP_TAC THEN ASM_SMT_TAC[]];
    DISCH_THEN(LABEL_TAC "ind")] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                   `IMAGE (f:K->B) (tb DELETE y0)`; `ring_1 l:B`]
      RING_INDEPENDENT_INSERT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1; SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN USE_THEN "one" MP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[RING_1];
    USE_THEN "inj" ACCEPT_TAC]);;

(* ========================================================================= *)
(* 1. THE SETTING: THE FACTS OF A CONSTANT REDUCTION.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The facts that are not clauses (in the order of CURVE_ONE_COMPONENT_      *)
(* COVERING_FACTS of FLT/mg_cover_one.ml): 0 field k, 1 field l, 2 h a       *)
(* homomorphism, 3 principal divisors on l, 4 places of l of degree 1, 5     *)
(* field fb, 6 fb over its constants, 7 the constants algebraically closed,  *)
(* 8 the constants are s(v), 9 principal divisors on fb, 10 places of fb of  *)
(* degree 1, 11 v inside k, 12 every place of fb has a place of l over it    *)
(* (CURVE_CONSTANT_REDUCTION_PLACE_SURJECTIVE), 13 fb has infinitely many    *)
(* places.                                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_FACTS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f))
     ==> field k /\ field l /\ ring_homomorphism (k,l) h /\
         curve_has_principal_divisors (k,l) h /\
         (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
         field fb /\
         field_extension (subfield_generated fb (IMAGE s v),fb) I /\
         algebraically_closed_field (subfield_generated fb (IMAGE s v)) /\
         ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
         curve_has_principal_divisors
          (subfield_generated fb (IMAGE s v),fb) I /\
         (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
              ==> curve_place_degree
                   (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
         (!a. a IN v ==> a IN ring_carrier k) /\
         (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
              ==> ?P. curve_place (k,l) h P /\ pm P = y) /\
         INFINITE {y | curve_place
                        (subfield_generated fb (IMAGE s v),fb) I y}`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe ac co vs rp rc rf dl" THEN
  USE_THEN "fe" (fun th ->
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_extension] th) THEN
    ASSUME_TAC(MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `I:C->C`] CURVE_OVER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    REGULAR_PROLONGATION_RESIDUE_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[valuation_subring; subring_of; SUBSET];
    USE_THEN "rp" (STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [regular_prolongation]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `subfield_generated fb (IMAGE (s:A->C) v)`;
      `fb:C ring`; `h:A->B`; `I:C->C`; `w:B->bool`; `r:B->C`;
      `pm:(B->bool)->(C->bool)`]
     CURVE_CONSTANT_REDUCTION_PLACE_SURJECTIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `IMAGE (r:B->C) w = ring_carrier fb` THEN SET_TAC[];
      DISCH_THEN ACCEPT_TAC];
    MATCH_MP_TAC CURVE_OVER_PLACES_INFINITE THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_INFINITE THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC CURVE_PLACE_EXISTS_ALGCLOSED THEN ASM_REWRITE_TAC[]]]);;

(* ========================================================================= *)
(* 2. THE DEGREE LAW ON ONE FIBRE AND THE INEQUALITY.                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The divisor law read on the fibre of a place y of the residue curve: the  *)
(* orders of g at the places over y add up to the order of r g at y (the     *)
(* degree law of FLT/mg_cover_one_laws.ml). The constants of the             *)
(* residue curve are any field kb here.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_DEGREE_LAW = prove
 (`!k l (h:A->B) (kb:C ring) fb w r pm.
     curve_has_principal_divisors (k,l) h /\
     w SUBSET ring_carrier l /\ r (ring_0 l) = ring_0 fb /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (kb,fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f))
     ==> !g y. g IN w /\ ~(r g = ring_0 fb) /\ curve_place (kb,fb) I y
               ==> isum {P | curve_place (k,l) h P /\ pm P = y /\
                             ~(curve_ord l P g = &0)}
                        (\P. curve_ord l P g) =
                   curve_ord fb y (r g)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pd wc r0 dl" THEN
  MAP_EVERY X_GEN_TAC [`g:B`; `y:C->bool`] THEN INTRO_TAC "gw rg yp" THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l /\ ~(g = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[]]; ALL_TAC] THEN
  USE_THEN "pd" (MP_TAC o SPEC `g:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dg:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dc")
     (CONJUNCTS_THEN2 (LABEL_TAC "dp") (K ALL_TAC)))) THEN
  USE_THEN "dc" (LABEL_TAC "ds" o
    REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support]) THEN
  SUBGOAL_THEN
   `{P | curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool) /\
         ~(curve_ord l P (g:B) = &0)} =
    {P | P IN frag_support (dg:(B->bool)frag) /\ pm P = y}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) P` THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC TAUT;
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  USE_THEN "dl" (MP_TAC o SPECL [`g:B`; `dg:(B->bool)frag`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `P:B->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; frag_support] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN USE_THEN "dp" MATCH_MP_TAC THEN
  USE_THEN "ds" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE INEQUALITY. If g of w has no pole on the fibre of pm P1 other than    *)
(* at P1, then the order of g at P1 is at most the order of r g at pm P1     *)
(* (for g regular on the whole fibre this is the lemma ord_le inside         *)
(* CURVE_CONSTANT_REDUCTION_POINTWISE of FLT/curvebcpointwise.ml).           *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_FIBRE_ORD_LE = prove
 (`!k l (h:A->B) (kb:C ring) fb w r pm g P1.
     curve_has_principal_divisors (k,l) h /\
     w SUBSET ring_carrier l /\ r (ring_0 l) = ring_0 fb /\
     (!P. curve_place (k,l) h P ==> curve_place (kb,fb) I (pm P)) /\
     (!g y. g IN w /\ ~(r g = ring_0 fb) /\ curve_place (kb,fb) I y
            ==> isum {P | curve_place (k,l) h P /\ pm P = y /\
                          ~(curve_ord l P g = &0)}
                     (\P. curve_ord l P g) =
                curve_ord fb y (r g)) /\
     g IN w /\ ~(r g = ring_0 fb) /\ curve_place (k,l) h P1 /\
     (!P. curve_place (k,l) h P /\ pm P = pm P1 /\ ~(P = P1)
          ==> &0 <= curve_ord l P g)
     ==> curve_ord l P1 g <= curve_ord fb (pm P1) (r g)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pd wc r0 pl dg gw rg p1 nn" THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l /\ ~(g = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[]]; ALL_TAC] THEN
  ABBREV_TAC
   `t = {P | curve_place (k,l) (h:A->B) P /\
             pm P = (pm:(B->bool)->(C->bool)) P1 /\
             ~(curve_ord l P (g:B) = &0)}` THEN
  SUBGOAL_THEN `FINITE (t:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | curve_place (k,l) (h:A->B) P /\ ~(curve_ord l P (g:B) = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_ORD_FINITE_SUPPORT THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "dg" (MP_TAC o SPECL [`g:B`; `(pm:(B->bool)->(C->bool)) P1`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `(P1:B->bool) IN t` THENL
   [MP_TAC(ISPECL [`\P:B->bool. curve_ord l P (g:B)`; `t:(B->bool)->bool`;
                   `P1:B->bool`] ISUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= d ==> d = s - a ==> a <= (s:int)`) THEN
    MATCH_MP_TAC ISUM_POS_LE THEN X_GEN_TAC `P:B->bool` THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    STRIP_TAC THEN USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `curve_ord l (P1:B->bool) (g:B) = &0` SUBST1_TAC THENL
     [UNDISCH_TAC `~((P1:B->bool) IN t)` THEN EXPAND_TAC "t" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    MATCH_MP_TAC ISUM_POS_LE THEN X_GEN_TAC `P:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN USE_THEN "nn" MATCH_MP_TAC THEN
    UNDISCH_TAC `(P:B->bool) IN t` THEN
    UNDISCH_TAC `~((P1:B->bool) IN t)` THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The inequality under the clauses of a constant reduction.                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_ORD_LE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f))
     ==> !g P1. g IN w /\ ~(r g = ring_0 fb) /\ curve_place (k,l) h P1 /\
                (!P. curve_place (k,l) h P /\ pm P = pm P1 /\ ~(P = P1)
                     ==> &0 <= curve_ord l P g)
                ==> curve_ord l P1 g <= curve_ord fb (pm P1) (r g)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe ac co vs rp rc rf pl dl" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "pd" (el 3 (CONJUNCTS th))) THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    LABEL_TAC "wc" (el 2 ths) THEN LABEL_TAC "r0" (el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_DEGREE_LAW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dg")] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_CRED_FIBRE_ORD_LE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `subfield_generated fb (IMAGE (s:A->C) v)`;
    `w:B->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The orders of a residue from the orders of the function. Let q y be a     *)
(* place over y for every y of a set u of places of the residue curve, and   *)
(* let g of w, with r g not 0, have no pole outside the q y and order at     *)
(* least m at the q y. Then r g has no pole outside u and order at least m   *)
(* on u, and at a place P over a place outside u the order of g is at most   *)
(* the order of r g at pm P.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_RESIDUE_BOUNDS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u q m g.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     (!y. y IN u ==> curve_place (k,l) h (q y) /\ pm (q y) = y) /\
     g IN w /\ ~(r g = ring_0 fb) /\
     (!P. curve_place (k,l) h P /\ ~(P IN IMAGE q u)
          ==> &0 <= curve_ord l P g) /\
     (!P. P IN IMAGE q u ==> m <= curve_ord l P g)
     ==> (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
              ~(y IN u)
              ==> &0 <= curve_ord fb y (r g)) /\
         (!y. y IN u ==> m <= curve_ord fb y (r g)) /\
         (!P. curve_place (k,l) h P /\ ~(pm P IN u)
              ==> curve_ord l P g <= curve_ord fb (pm P) (r g))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co vs rp rc rf pl dl qu gw rg g0 g1" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "sj" (el 12 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_ORD_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ole")] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ ~(pm P IN (u:(C->bool)->bool))
        ==> curve_ord l P (g:B) <= curve_ord fb (pm P) ((r:B->C) g)`
  (LABEL_TAC "p3") THENL
   [X_GEN_TAC `R:B->bool` THEN STRIP_TAC THEN
    USE_THEN "ole" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':C->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "qu" (MP_TAC o SPEC `y':C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    USE_THEN "sj" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:B->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "p3" (MP_TAC o SPEC `R:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "g0" (MP_TAC o SPEC `R:B->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y':C->bool` STRIP_ASSUME_TAC) THEN
      USE_THEN "qu" (MP_TAC o SPEC `y':C->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "qu" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN u`))) THEN
    USE_THEN "ole" (MP_TAC o SPECL [`g:B`; `(q:(C->bool)->(B->bool)) y`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y':C->bool` STRIP_ASSUME_TAC) THEN
      USE_THEN "qu" (MP_TAC o SPEC `y':C->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[] THEN
      USE_THEN "g1" (MP_TAC o SPEC `(q:(C->bool)->(B->bool)) y`) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]; INT_ARITH_TAC]]]);;

(* ========================================================================= *)
(* 3. THE DISC.                                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The laws of a chart on the fibre of a place y of the residue curve:       *)
(* finitely many zeros and poles, the degree law, and THE POINTWISE LAW: a   *)
(* function f of w that is regular on the fibre has a residue regular at y,  *)
(* integral values on the fibre, and the value of r f at y is the residue    *)
(* of the value of f at every place of the fibre (the steps of FLT/          *)
(* mg_cover_one_laws.ml; CHART_FIBRE_REGULAR_OF_DEGREE, CHART_FIBRE_         *)
(* POINTWISE).                                                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_FIBRE_LAWS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f))
     ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> (!f. f IN ring_carrier l /\ ~(f = ring_0 l)
                      ==> FINITE {P | curve_place (k,l) h P /\ pm P = y /\
                                      ~(curve_ord l P f = &0)}) /\
                 (!f. f IN w /\ ~(r f = ring_0 fb)
                      ==> isum {P | curve_place (k,l) h P /\ pm P = y /\
                                    ~(curve_ord l P f = &0)}
                               (\P. curve_ord l P f) =
                          curve_ord fb y (r f)) /\
                 (!P f. curve_place (k,l) h P /\ pm P = y /\ f IN w /\
                        (!P'. curve_place (k,l) h P' /\ pm P' = y
                              ==> f IN P')
                        ==> r f IN y /\ curve_eval (k,l) h P f IN v /\
                            (r f = s(curve_eval (k,l) h P f) \/
                             ~(ring_inv fb
                                (ring_sub fb (s(curve_eval (k,l) h P f))
                                             (r f)) IN y)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe ac co vs rp rc rf pl dl" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "pd" (el 3 ths) THEN LABEL_TAC "d1" (el 4 ths)) THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    LABEL_TAC "wc" (el 2 ths) THEN LABEL_TAC "r0" (el 6 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                 `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_DEGREE_LAW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dg")] THEN
  X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f:B. f IN ring_carrier l /\ ~(f = ring_0 l)
          ==> FINITE {P | curve_place (k,l) (h:A->B) P /\
                          pm P = (y:C->bool) /\ ~(curve_ord l P f = &0)}`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC `f:B` THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | curve_place (k,l) (h:A->B) P /\ ~(curve_ord l P (f:B) = &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_ORD_FINITE_SUPPORT THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN w /\ ~(r f = ring_0 (fb:C ring))
          ==> isum {P | curve_place (k,l) (h:A->B) P /\
                        pm P = (y:C->bool) /\ ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb y (r f)`
  (LABEL_TAC "deg") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B. f IN w /\
          (!P. curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool) ==> f IN P)
          ==> (r:B->C) f IN y`
  (LABEL_TAC "reg") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `y:C->bool`;
      `{P | curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool)}`]
     CHART_FIBRE_REGULAR_OF_DEGREE) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`;
    `{P | curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool)}`]
   CHART_FIBRE_POINTWISE) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Units on a fibre: a function g of w that is regular on the fibre of y     *)
(* and whose residue has order 0 at y has unit values on the fibre (from     *)
(* the pointwise law; the form for the eval map of a constant reduction is   *)
(* CURVE_CONSTANT_REDUCTION_EVAL_UNIT of FLT/curvebcpointwise.ml).           *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_FIBRE_UNIT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm y g P.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
     (!P f. curve_place (k,l) h P /\ pm P = y /\ f IN w /\
            (!P'. curve_place (k,l) h P' /\ pm P' = y ==> f IN P')
            ==> r f IN y /\ curve_eval (k,l) h P f IN v /\
                (r f = s(curve_eval (k,l) h P f) \/
                 ~(ring_inv fb
                    (ring_sub fb (s(curve_eval (k,l) h P f)) (r f)) IN y))) /\
     g IN w /\ ~(r g = ring_0 fb) /\ curve_ord fb y (r g) = &0 /\
     (!P'. curve_place (k,l) h P' /\ pm P' = y ==> g IN P') /\
     curve_place (k,l) h P /\ pm P = y
     ==> curve_eval (k,l) h P g IN v /\
         ~(curve_eval (k,l) h P g = ring_0 k) /\
         ring_inv k (curve_eval (k,l) h P g) IN v`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe vs rp yp pt gw rg oy gr pp py" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `y:C->bool`]
    CHART_FIBRE_RESIDUE_PLACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`]
    CHART_FIBRE_REGPRO_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "s0")) THEN
  USE_THEN "rp" (fun th ->
    LABEL_TAC "rc"
     (el 5 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th)))) THEN
  SUBGOAL_THEN `(r:B->C) g IN ring_carrier fb` ASSUME_TAC THENL
   [USE_THEN "rc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPECL [`P:B->bool`; `g:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a = curve_eval (k,l) (h:A->B) P g` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "near"))) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "s0" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(s:A->C) a = ring_0 fb` THENL
   [DISCH_THEN(K ALL_TAC) THEN
    REMOVE_THEN "near" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    ASM_SIMP_TAC[RING_SUB_LZERO] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_inv fb (ring_neg fb ((r:B->C) g))`]
     CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV; RING_NEG] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_neg fb ((r:B->C) g)`] CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[RING_NEG] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) g`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The unit clause of a disc: a function without zero or pole on the fibre   *)
(* of y has, up to one constant factor, unit values on the fibre (scale it   *)
(* into w with residue not 0: REGULAR_PROLONGATION_SCALING_EXISTS; the       *)
(* residue has order 0 at y by the degree law; CURVE_CRED_FIBRE_UNIT).       *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_UNIT_CLAUSE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm y.
     field_extension (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
     (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
     (!f. f IN w /\ ~(r f = ring_0 fb)
          ==> isum {P | curve_place (k,l) h P /\ pm P = y /\
                        ~(curve_ord l P f = &0)}
                   (\P. curve_ord l P f) =
              curve_ord fb y (r f)) /\
     (!P f. curve_place (k,l) h P /\ pm P = y /\ f IN w /\
            (!P'. curve_place (k,l) h P' /\ pm P' = y ==> f IN P')
            ==> r f IN y /\ curve_eval (k,l) h P f IN v /\
                (r f = s(curve_eval (k,l) h P f) \/
                 ~(ring_inv fb
                    (ring_sub fb (s(curve_eval (k,l) h P f)) (r f)) IN y)))
     ==> !f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
             (!P. curve_place (k,l) h P /\ pm P = y
                  ==> curve_ord l P f = &0)
             ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                     !P. curve_place (k,l) h P /\ pm P = y
                         ==> ~(curve_eval (k,l) h P f = ring_0 k) /\
                             ring_div k (curve_eval (k,l) h P f) c IN v /\
                             ring_div k c (curve_eval (k,l) h P f) IN v`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe vs rp yp d1 deg pt" THEN
  X_GEN_TAC `f:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fo"))) THEN
  USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  USE_THEN "fe" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN(LABEL_TAC "hc") THEN
  USE_THEN "rp" (fun th ->
   LABEL_TAC "wc" (el 2 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  ABBREV_TAC `fz = ring_mul l ((h:A->B) c) f` THEN
  INTRO_TAC "cc c0 fw fn" THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ (fz:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      USE_THEN "wc" MP_TAC THEN USE_THEN "fw" MP_TAC THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool)
        ==> curve_ord l P (fz:B) = &0 /\ f IN P /\ fz IN P /\ h c IN P`
  (LABEL_TAC "fib") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_ord l (P:B->bool) (f:B) = &0` ASSUME_TAC THENL
     [USE_THEN "fo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l (P:B->bool) (fz:B) = &0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`;
                     `f:B`] CURVE_ORD_SMUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `fz:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        CURVE_PLACE_IMP) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord fb (y:C->bool) ((r:B->C) fz) = &0`
  (LABEL_TAC "oy") THENL
   [USE_THEN "deg" (MP_TAC o SPEC `fz:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC ISUM_EQ_0 THEN
    X_GEN_TAC `P:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool)
        ==> curve_eval (k,l) h P fz IN v /\
            ~(curve_eval (k,l) h P fz = ring_0 k) /\
            ring_inv k (curve_eval (k,l) h P fz) IN v /\
            curve_eval (k,l) h P fz = ring_mul k c (curve_eval (k,l) h P f)`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
      `fz:B`; `P:B->bool`] CURVE_CRED_FIBRE_UNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `(h:A->B) c`; `f:B`] CURVE_EVAL_MUL) THEN
    ASM_SIMP_TAC[CURVE_EVAL_CONST];
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv k (c:A)` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  USE_THEN "ev" (MP_TAC o SPEC `P:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
    CURVE_EVAL_IN_CARRIER) THEN
  SPEC_TAC(`curve_eval (k,l) (h:A->B) P f`,`b:A`) THEN
  SPEC_TAC(`curve_eval (k,l) (h:A->B) P fz`,`a:A`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(b:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_mul k c (ring_0 k:A) = ring_0 k)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN
   `ring_mul k b (ring_inv k (ring_inv k c)) = ring_mul k c (b:A) /\
    ring_mul k (ring_inv k c) (ring_inv k b) = ring_inv k (ring_mul k c b)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_INV_MUL THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE DISC: a function x of w that is regular on the whole fibre of y and   *)
(* whose residue has order 1 at y is a coordinate: the fibre is a residue    *)
(* disc with it. The coordinate clauses are CHART_FIBRE_DISC; the unit       *)
(* clause: a function without zero or pole on the fibre, scaled into w with  *)
(* residue not 0, has a residue of order 0 at y (the degree law), so unit    *)
(* values (CURVE_CRED_FIBRE_UNIT).                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_RESIDUE_DISC = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm y x.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
     x IN w /\
     (!P. curve_place (k,l) h P /\ pm P = y ==> x IN P) /\
     curve_ord fb y (r x) = &1
     ==> residue_disc (k,l) h v (fb,s) (w,r) y
          {P | curve_place (k,l) h P /\ pm P = y} x`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co vs rp rc rf pl dl yp xw xr xo" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "pd" (el 3 ths) THEN LABEL_TAC "d1" (el 4 ths)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FIBRE_LAWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin")
   (CONJUNCTS_THEN2 (LABEL_TAC "deg") (LABEL_TAC "pt"))) THEN
  REWRITE_TAC[residue_disc] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[residue_disc_coord; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `y:C->bool`;
      `{P | curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool)}`; `x:B`]
     CHART_FIBRE_DISC) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va")
     (CONJUNCTS_THEN2 (LABEL_TAC "un") (LABEL_TAC "si"))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CURVE_CRED_UNIT_CLAUSE THEN
    MAP_EVERY EXISTS_TAC
     [`fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[residue_disc_pointwise; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN X_GEN_TAC `f:B` THEN
    STRIP_TAC THEN USE_THEN "pt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[residue_disc_degree; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B` THEN STRIP_TAC THEN X_GEN_TAC `e:(B->bool)frag` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e0")) THEN
    USE_THEN "deg" (MP_TAC o SPEC `g:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `frag_support (e:(B->bool)frag) =
      {P | curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool) /\
           ~(curve_ord l P (g:B) = &0)}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `P:B->bool` THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
      ASM_CASES_TAC
       `curve_place (k,l) (h:A->B) P /\ pm P = (y:C->bool)` THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `P:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "e1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The disc in a longer form, a corollary (the same statement                *)
(* with the two clauses of a constant reduction that the disc                *)
(* does not use, finitely generated and equal genera).                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_FRAME_DISC = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm y x.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I
     /\ curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
     x IN w /\
     (!P. curve_place (k,l) h P /\ pm P = y ==> x IN P) /\
     curve_ord fb y (r x) = &1
     ==> residue_disc (k,l) h v (fb,s) (w,r) y
          {P | curve_place (k,l) h P /\ pm P = y} x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CURVE_CRED_RESIDUE_DISC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 4. THE CLASSES.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* General position lifts: let u be a finite set of places of the residue    *)
(* curve in general position and q y a place over y for every y of u. A      *)
(* function with at most simple poles at the q y and no other pole is a      *)
(* constant. (Take a place R over a place outside u and subtract the value   *)
(* at R; the residue of a scaling of the difference has at most simple       *)
(* poles on u, so it is a constant, and it vanishes at pm R.)                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_LIFT_GENERAL_POSITION = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u q.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     FINITE u /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u ==> curve_place (k,l) h (q y) /\ pm (q y) = y)
     ==> !g. g IN ring_carrier l /\
             (!P. curve_place (k,l) h P /\ ~(P IN IMAGE q u)
                  ==> &0 <= curve_ord l P g) /\
             (!P. P IN IMAGE q u ==> -- &1 <= curve_ord l P g)
             ==> ?c. c IN ring_carrier k /\ g = h c`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co vs rp rc rf pl dl fu gp qu" THEN
  X_GEN_TAC `g:B` THEN INTRO_TAC "gc g0 g1" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "d1" (el 4 ths) THEN LABEL_TAC "sj" (el 12 ths) THEN
    LABEL_TAC "inf" (el 13 ths)) THEN
  SUBGOAL_THEN
   `?R. curve_place (k,l) (h:A->B) R /\ ~(pm R IN (u:(C->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`{y | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y}`;
      `u:(C->bool)->bool`] INFINITE_DIFF_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INFINITE_NONEMPTY) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DIFF; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:C->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "sj" (MP_TAC o SPEC `y1:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `R:B->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `R:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN IMAGE (q:(C->bool)->(B->bool)) u
        ==> curve_place (k,l) (h:A->B) P /\ pm P IN u`
  (LABEL_TAC "on") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y':C->bool` THEN
    DISCH_TAC THEN
    USE_THEN "qu" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y':C->bool) IN u`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((R:B->bool) IN IMAGE (q:(C->bool)->(B->bool)) u)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:B) IN R` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) R g` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "fe" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN(LABEL_TAC "hc") THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_sub l (g:B) ((h:A->B) c) = ring_0 l` THENL
   [POP_ASSUM MP_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l (R:B->bool) (ring_sub l (g:B) ((h:A->B) c)) <= &0`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN REWRITE_TAC[INT_NOT_LE] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g:B`]
      CHART_FIBRE_EVAL_ORD) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l ((h:A->B) c) g = ring_neg l (ring_sub l g (h c))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_NEG_SUB THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`;
                   `ring_sub l (g:B) ((h:A->B) c)`] CURVE_ORD_NEG) THEN
    ASM_SIMP_TAC[RING_SUB; RING_NEG_EQ_0]] THEN
  ABBREV_TAC `g' = ring_sub l (g:B) ((h:A->B) c)` THEN
  SUBGOAL_THEN `(g':B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!P. curve_place (k,l) (h:A->B) P /\
         ~(P IN IMAGE (q:(C->bool)->(B->bool)) u)
         ==> &0 <= curve_ord l P (g':B)) /\
    (!P. P IN IMAGE (q:(C->bool)->(B->bool)) u
         ==> -- &1 <= curve_ord l P (g':B))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN
    STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g:B`;
                     `c:A`; `&0:int`] CURVE_ORD_SUB_CONST_LOWER) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
      USE_THEN "g0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g:B`;
                     `c:A`; `-- &1:int`] CURVE_ORD_SUB_CONST_LOWER) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `g':B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c':A` MP_TAC) THEN
  ABBREV_TAC `gz = ring_mul l ((h:A->B) c') g'` THEN
  INTRO_TAC "cc c0 zw zn" THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P (gz:B) = curve_ord l P g'`
  (LABEL_TAC "ogz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c':A`;
                   `g':B`] CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `q:(C->bool)->(B->bool)`; `-- &1:int`; `gz:B`]
   CURVE_CRED_RESIDUE_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b0")
   (CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b3"))) THEN
  USE_THEN "rp" (fun th -> LABEL_TAC "rcar"
    (el 5 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th)))) THEN
  USE_THEN "gp" (MP_TAC o SPEC `(r:B->C) gz`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `(pm:(B->bool)->(C->bool)) R`]
   CHART_FIBRE_RESIDUE_PLACE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o last o CONJUNCTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REMOVE_THEN "b3" (MP_TAC o SPEC `R:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE SECTION (the proof of CURVE_CHART_SECTION of FLT/mg_cover_one.ml      *)
(* without a covering). Let u be in general position with a place P0 y over  *)
(* every y of u, D0 the sum of the P0 y (of degree the genus), and d a       *)
(* divisor of degree 0 whose reduction is principal. Then there are a        *)
(* nonzero f and places Q y over the y of u with                             *)
(*   (the sum of the Q y) = div f + d + D0:                                  *)
(* by Riemann's inequality f exists with de = div f + d + D0 effective; the  *)
(* residue of a scaling of f times a function with the divisor red d has at  *)
(* most simple poles on u and no other pole, so it is a nonzero constant;    *)
(* hence the reduction of de is the sum of u, and de is a sum of places      *)
(* over the places of u (FRAG_EXTEND_EFFECTIVE_POINTS).                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_SECTION = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             curve_divisor_degree (k,l) h d = &0 /\
             frag_extend (frag_of o pm) d IN
             curve_principal_divisors
              (subfield_generated fb (IMAGE s v),fb) I
             ==> ?f Q. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                       (!y. y IN u
                            ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                       (!P. curve_place (k,l) h P
                            ==> dest_frag
                                 (iterate frag_add u (\y. frag_of (Q y))) P =
                                curve_ord l P f + dest_frag d P +
                                dest_frag
                                 (iterate frag_add u (\y. frag_of (P0 y)))
                                 P)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs rp rc rf pl dl fu cu gp p0" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN INTRO_TAC "dc dd rd" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "pd" (el 3 ths) THEN LABEL_TAC "d1" (el 4 ths)) THEN
  SUBGOAL_THEN
   `!y. y IN u
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y`
  (LABEL_TAC "pu") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "p0" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN u`))) THEN
    USE_THEN "pl" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `curve_place (k,l) (h:A->B) ((P0:(C->bool)->(B->bool)) y)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d0 = iterate frag_add u
          (\y:C->bool. frag_of ((P0:(C->bool)->(B->bool)) y))` THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC `free_abelian_group {P | curve_place (k,l) (h:A->B) P}`
          CARRIER_SUBGROUP_OF)) THEN
  DISCH_THEN(LABEL_TAC "cl" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `d0 IN group_carrier
           (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_degree (k,l) h d0 = &(CARD(u:(C->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_POINTS THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_add d (d0:(B->bool)frag)`]
   CURVE_RIEMANN_NONZERO_SECTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID; INT_LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[DEST_FRAG_ADD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eff")) THEN
  USE_THEN "pd" (MP_TAC o SPEC `f:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `df:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dfc")
     (CONJUNCTS_THEN2 (LABEL_TAC "dfp") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `f:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A` MP_TAC) THEN
  ABBREV_TAC `fz = ring_mul l ((h:A->B) c) f` THEN
  INTRO_TAC "cc c0 fw fn" THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P (fz:B) = curve_ord l P f`
  (LABEL_TAC "ofz") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`;
                   `f:B`] CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `de = frag_add df (frag_add d (d0:(B->bool)frag))` THEN
  SUBGOAL_THEN
   `de IN group_carrier
           (free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  (LABEL_TAC "dec") THENL
   [EXPAND_TAC "de" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "dec" (LABEL_TAC "des" o
    REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET]) THEN
  SUBGOAL_THEN `!a:B->bool. &0 <= dest_frag (de:(B->bool)frag) a`
  (LABEL_TAC "de0") THENL
   [X_GEN_TAC `P:B->bool` THEN
    ASM_CASES_TAC `curve_place (k,l) (h:A->B) P` THENL
     [EXPAND_TAC "de" THEN REWRITE_TAC[DEST_FRAG_ADD] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(INT_ARITH `x = &0 ==> &0 <= (x:int)`) THEN
      USE_THEN "des" (MP_TAC o SPEC `P:B->bool`) THEN
      UNDISCH_TAC `~curve_place (k,l) (h:A->B) P` THEN
      REWRITE_TAC[frag_support; IN_ELIM_THM] THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  USE_THEN "rd" (MP_TAC o REWRITE_RULE[IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `gg:C` MP_TAC)) THEN
  INTRO_TAC "ggc gg0 gdv" THEN
  USE_THEN "rp" (fun th -> LABEL_TAC "rcar"
    (el 5 (CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th)))) THEN
  SUBGOAL_THEN `(r:B->C) fz IN ring_carrier fb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o (pm:(B->bool)->(C->bool))) (d0:(B->bool)frag) =
    iterate frag_add u frag_of`
  (LABEL_TAC "rd0") THENL
   [EXPAND_TAC "d0" THEN ASM_SIMP_TAC[FRAG_EXTEND_SUM] THEN
    MATCH_MP_TAC(MATCH_MP ITERATE_EQ MONOIDAL_FRAG_ADD) THEN
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; FRAG_EXTEND_OF] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> dest_frag (frag_extend (frag_of o (pm:(B->bool)->(C->bool)))
                        (de:(B->bool)frag)) y =
            curve_ord fb y ((r:B->C) fz) + curve_ord fb y gg +
            (if y IN u then &1 else &0)`
  (LABEL_TAC "rde") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "dl" (MP_TAC o SPECL [`fz:B`; `df:(B->bool)frag`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "gdv" (MP_TAC o SPEC `y:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "de" THEN REWRITE_TAC[FRAG_EXTEND_ADD; DEST_FRAG_ADD] THEN
    USE_THEN "rd0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:C->bool.
        &0 <= dest_frag (frag_extend (frag_of o (pm:(B->bool)->(C->bool)))
                          (de:(B->bool)frag)) y`
  (LABEL_TAC "rdn") THENL
   [GEN_TAC THEN REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
    MATCH_MP_TAC ISUM_POS_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `{}:(C->bool)->bool`; `u:(C->bool)->bool`; `(r:B->C) fz`; `gg:C`]
   CURVE_ORD_MUL_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "rdn" (MP_TAC o SPEC `y:C->bool`) THEN
    USE_THEN "rde" (fun th -> REWRITE_TAC
     [MATCH_MP th (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`)]);
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b0") (LABEL_TAC "b1"))] THEN
  USE_THEN "gp" (MP_TAC o SPEC `ring_mul fb ((r:B->C) fz) gg`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> curve_ord fb y ((r:B->C) fz) + curve_ord fb y gg = &0`
  (LABEL_TAC "zz") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) fz`; `gg:C`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `y:C->bool`] CHART_FIBRE_RESIDUE_PLACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`; `de:(B->bool)frag`]
   FRAG_EXTEND_EFFECTIVE_POINTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C->bool` THEN
    ASM_CASES_TAC
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  (y:C->bool)`
    THENL
     [USE_THEN "rde" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME
         `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                      (y:C->bool)`)]) THEN
      USE_THEN "zz" (MP_TAC o C MATCH_MP (ASSUME
       `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    (y:C->bool)`)) THEN
      COND_CASES_TAC THEN INT_ARITH_TAC;
      SUBGOAL_THEN `~((y:C->bool) IN u)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[DEST_FRAG_EXTEND_FRAG_OF_O] THEN
      MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `P:B->bool` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(C->bool)->(B->bool)`
   (CONJUNCTS_THEN2 (LABEL_TAC "qs") (LABEL_TAC "deq"))) THEN
  MAP_EVERY EXISTS_TAC [`f:B`; `Q:(C->bool)->(B->bool)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "qs" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN u`))) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "des" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "deq" (SUBST1_TAC o SYM) THEN EXPAND_TAC "de" THEN
    REWRITE_TAC[DEST_FRAG_ADD] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness: two families of places over the places of u, in general       *)
(* position, whose sums differ by a principal divisor are equal (the         *)
(* quotient of the two functions has at most simple poles at the places of   *)
(* the first family, so it is a constant: CURVE_CRED_LIFT_GENERAL_POSITION). *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_CLASSES_UNIQUE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u Q Q' e0 d.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     FINITE u /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
     (!y. y IN u ==> curve_place (k,l) h (Q' y) /\ pm (Q' y) = y) /\
     frag_sub (frag_sub (iterate frag_add u (\y. frag_of (Q y))) e0) d IN
     curve_principal_divisors (k,l) h /\
     frag_sub (frag_sub (iterate frag_add u (\y. frag_of (Q' y))) e0) d IN
     curve_principal_divisors (k,l) h
     ==> !y. y IN u ==> Q' y = Q y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co vs rp rc rf pl dl fu gp q1 q2 a1 a2" THEN
  USE_THEN "a1" (MP_TAC o REWRITE_RULE[IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `a:B` MP_TAC)) THEN
  INTRO_TAC "xc xn xd" THEN
  USE_THEN "a2" (MP_TAC o REWRITE_RULE[IN_CURVE_PRINCIPAL_DIVISORS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `a':B` MP_TAC)) THEN
  INTRO_TAC "yc yn yd" THEN
  USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN
   `(!P. dest_frag (iterate frag_add u
                     (\y. frag_of ((Q:(C->bool)->(B->bool)) y))) P =
         if P IN IMAGE Q u then &1 else &0) /\
    (!P. dest_frag (iterate frag_add u
                     (\y. frag_of ((Q':(C->bool)->(B->bool)) y))) P =
         if P IN IMAGE Q' u then &1 else &0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN
    MATCH_MP_TAC DEST_FRAG_ITERATE_FRAG_OF_INJ THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P (ring_div l (a':B) a) =
            (if P IN IMAGE (Q':(C->bool)->(B->bool)) u then &1 else &0) -
            (if P IN IMAGE (Q:(C->bool)->(B->bool)) u then &1 else &0)`
  (LABEL_TAC "od") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `a':B`;
                   `a:B`] CURVE_ORD_DIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "xd" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`))]) THEN
    USE_THEN "yd" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`))]) THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN
    USE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `Q:(C->bool)->(B->bool)`] CURVE_CRED_LIFT_GENERAL_POSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_div l (a':B) a`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN
    STRIP_TAC THENL
     [USE_THEN "od" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC;
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
       [UNDISCH_TAC `(P:B->bool) IN IMAGE (Q:(C->bool)->(B->bool)) u` THEN
        REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      USE_THEN "od" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> (P IN IMAGE (Q':(C->bool)->(B->bool)) u <=>
             P IN IMAGE (Q:(C->bool)->(B->bool)) u)`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "od" (MP_TAC o C MATCH_MP
     (ASSUME `curve_place (k,l) (h:A->B) P`)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c0:A`]
      CURVE_ORD_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `(P:B->bool) IN IMAGE (Q':(C->bool)->(B->bool)) u` THEN
    ASM_CASES_TAC `(P:B->bool) IN IMAGE (Q:(C->bool)->(B->bool)) u` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
  USE_THEN "q2" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN u`))) THEN
  USE_THEN "eq" (MP_TAC o C MATCH_MP (ASSUME
   `curve_place (k,l) (h:A->B) ((Q':(C->bool)->(B->bool)) y)`)) THEN
  REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE CLASSES: every divisor d of degree 0 whose reduction is principal is  *)
(* equivalent to (the sum of the Q y) - D0 for exactly one family of places  *)
(* Q y over the y of u (CURVE_CRED_SECTION, CURVE_CRED_CLASSES_UNIQUE). No   *)
(* disc and no coordinate is asked of the frame, only the places P0 y.       *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_CLASSES = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             curve_divisor_degree (k,l) h d = &0 /\
             frag_extend (frag_of o pm) d IN
             curve_principal_divisors
              (subfield_generated fb (IMAGE s v),fb) I
             ==> ?Q. (!y. y IN u
                          ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                     frag_sub
                      (frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                                (iterate frag_add u (\y. frag_of (P0 y))))
                      d IN curve_principal_divisors (k,l) h /\
                     !Q'. (!y. y IN u
                               ==> curve_place (k,l) h (Q' y) /\
                                   pm (Q' y) = y) /\
                          frag_sub
                           (frag_sub
                             (iterate frag_add u (\y. frag_of (Q' y)))
                             (iterate frag_add u (\y. frag_of (P0 y))))
                           d IN curve_principal_divisors (k,l) h
                          ==> !y. y IN u ==> Q' y = Q y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs rp rc rf pl dl fu cu gp p1" THEN
  X_GEN_TAC `d:(B->bool)frag` THEN INTRO_TAC "dc dd rd" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `P0:(C->bool)->(B->bool)`] CURVE_CRED_SECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B`
   (X_CHOOSE_THEN `Q:(C->bool)->(B->bool)` MP_TAC)) THEN
  INTRO_TAC "fc f0 qq qd" THEN
  EXISTS_TAC `Q:(C->bool)->(B->bool)` THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC `free_abelian_group {P | curve_place (k,l) (h:A->B) P}`
          CARRIER_SUBGROUP_OF)) THEN
  DISCH_THEN(LABEL_TAC "cl" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `frag_sub
     (frag_sub
       (iterate frag_add u (\y. frag_of ((Q:(C->bool)->(B->bool)) y)))
       (iterate frag_add u (\y. frag_of ((P0:(C->bool)->(B->bool)) y))))
     d IN curve_principal_divisors (k,l) (h:A->B)`
  (LABEL_TAC "pr") THENL
   [REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN CONJ_TAC THENL
     [USE_THEN "cl" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cl" MATCH_MP_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[DEST_FRAG_SUB] THEN
      USE_THEN "qd" (fun th -> REWRITE_TAC
       [MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) P`)]) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q':(C->bool)->(B->bool)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `Q:(C->bool)->(B->bool)`; `Q':(C->bool)->(B->bool)`;
    `iterate frag_add u (\y. frag_of ((P0:(C->bool)->(B->bool)) y))`;
    `d:(B->bool)frag`] CURVE_CRED_CLASSES_UNIQUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The classes in a longer form, a corollary (the same statement for         *)
(* the frame with its discs and coordinates z, P0 y the                      *)
(* place of the disc of y with z y = 0).                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_FRAME_CLASSES = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> residue_disc (k,l) h v (fb,s) (w,r) y
               {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y /\
              curve_eval (k,l) h (P0 y) (z y) = ring_0 k)
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             curve_divisor_degree (k,l) h d = &0 /\
             frag_extend (frag_of o pm) d IN
             curve_principal_divisors
              (subfield_generated fb (IMAGE s v),fb) I
             ==> ?Q. (!y. y IN u
                          ==> curve_place (k,l) h (Q y) /\ pm (Q y) = y) /\
                     frag_sub
                      (frag_sub (iterate frag_add u (\y. frag_of (Q y)))
                                (iterate frag_add u (\y. frag_of (P0 y))))
                      d IN curve_principal_divisors (k,l) h /\
                     !Q'. (!y. y IN u
                               ==> curve_place (k,l) h (Q' y) /\
                                   pm (Q' y) = y) /\
                          frag_sub
                           (frag_sub
                             (iterate frag_add u (\y. frag_of (Q' y)))
                             (iterate frag_add u (\y. frag_of (P0 y))))
                           d IN curve_principal_divisors (k,l) h
                          ==> !y. y IN u ==> Q' y = Q y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs rp rc rf pl dl ge fu cu pu gp di p0" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `P0:(C->bool)->(B->bool)`] CURVE_CRED_CLASSES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* 5. THE BASIS.                                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* THE SECTIONS. Let u be a set of as many places of the residue curve as    *)
(* the genus, with a place P0 y over every y of u, D0 the sum of the P0 y    *)
(* and D0s the sum of u. There are 2 g + 1 places tb of the residue curve    *)
(* outside u with L(3 D0s - their sum) = 0 (CURVE_LSPACE_POINTS_KILL), a     *)
(* place lf y over every y of tb, one place y0 of tb, and for the other y    *)
(* of tb a function sc y of w in L(3 D0) with residue in L(3 D0s), such      *)
(* that sc y vanishes at the lf y' and its residue at the y', y' other than  *)
(* y, and neither sc y vanishes at lf y nor its residue at y: sc y is a      *)
(* section of 3 D0 - (the sum of the lf y', y' other than y), of degree g    *)
(* (Riemann's inequality), scaled into w; the orders of its residue by       *)
(* CURVE_CRED_RESIDUE_BOUNDS; a residue that vanished at y too would lie in  *)
(* L(3 D0s - the sum of tb) = 0.                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_FRAME_SECTIONS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y)
     ==> ?tb y0 lf sc.
           FINITE tb /\ CARD tb = 2 * curve_genus (k,l) h + 1 /\
           y0 IN tb /\
           (!y. y IN tb
                ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    curve_place (k,l) h (lf y)) /\
           (!y. y IN tb /\ ~(y = y0)
                ==> sc y IN w /\
                    sc y IN
                    curve_lspace (k,l) h
                     (frag_cmul (&3)
                       (iterate frag_add u (\y. frag_of (P0 y)))) /\
                    ~(sc y = ring_0 l) /\
                    r (sc y) IN
                    curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                     (frag_cmul (&3) (iterate frag_add u frag_of)) /\
                    ~(r (sc y) = ring_0 fb) /\
                    curve_ord l (lf y) (sc y) <= &0 /\
                    curve_ord fb y (r (sc y)) <= &0) /\
           (!y y'. y IN tb /\ y' IN tb /\ ~(y' = y) /\ ~(y = y0)
                   ==> &0 < curve_ord l (lf y') (sc y) /\
                       &0 < curve_ord fb y' (r (sc y)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs rp rc rf pl dl ge fu cu p0" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "d1" (el 4 ths) THEN LABEL_TAC "feb" (el 6 ths) THEN
    LABEL_TAC "acb" (el 7 ths) THEN LABEL_TAC "d1b" (el 10 ths) THEN
    LABEL_TAC "sj" (el 12 ths)) THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    LABEL_TAC "wc" (el 2 ths) THEN LABEL_TAC "rcar" (el 5 ths) THEN
    LABEL_TAC "r0" (el 6 ths)) THEN
  ABBREV_TAC `gn = curve_genus (k,l) (h:A->B)` THEN
  REMOVE_THEN "ge" (ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `!y. y IN u
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y`
  (LABEL_TAC "pu") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "p0" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN u`))) THEN
    USE_THEN "pl" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `curve_place (k,l) (h:A->B) ((P0:(C->bool)->(B->bool)) y)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN IMAGE (P0:(C->bool)->(B->bool)) u
        ==> curve_place (k,l) (h:A->B) P /\ pm P IN u`
  (LABEL_TAC "m1") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `y:C->bool` THEN
    DISCH_TAC THEN
    USE_THEN "p0" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN u`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d0 = iterate frag_add u
          (\y:C->bool. frag_of ((P0:(C->bool)->(B->bool)) y))` THEN
  ABBREV_TAC `d0s:(C->bool)frag = iterate frag_add u frag_of` THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC `free_abelian_group {P | curve_place (k,l) (h:A->B) P}`
          CARRIER_SUBGROUP_OF)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "cls") (LABEL_TAC "clc")))) THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC
     `free_abelian_group
       {y | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y}`
     CARRIER_SUBGROUP_OF)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "clsb") (LABEL_TAC "clcb")))) THEN
  SUBGOAL_THEN
   `d0 IN group_carrier
           (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
    curve_divisor_degree (k,l) h d0 = &gn /\
    (!P. dest_frag (d0:(B->bool)frag) P =
         if P IN IMAGE (P0:(C->bool)->(B->bool)) u then &1 else &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      USE_THEN "cu" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_POINTS THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `P:B->bool` THEN
      MATCH_MP_TAC DEST_FRAG_ITERATE_FRAG_OF_INJ THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d0s IN group_carrier
           (free_abelian_group
             {y | curve_place
                   (subfield_generated fb (IMAGE (s:A->C) v),fb) I y}) /\
    curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
     d0s = &gn /\
    (!y. dest_frag (d0s:(C->bool)frag) y = if y IN u then &1 else &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d0s" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
      USE_THEN "cu" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_SET THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `frag_cmul (&3) (d0s:(C->bool)frag)`]
   CURVE_LSPACE_DIMENSION_LARGE_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
    MP_TAC(SPEC `gn:num` INT_POS) THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fgb") (LABEL_TAC "dmb"))] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `frag_cmul (&3) (d0s:(C->bool)frag)`; `u:(C->bool)->bool`]
   CURVE_LSPACE_POINTS_KILL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:(C->bool)->bool` MP_TAC) THEN
  INTRO_TAC "ft pt ct kt" THEN
  SUBGOAL_THEN `CARD(tb:(C->bool)->bool) = 2 * gn + 1` (LABEL_TAC "ct2")
  THENL
   [USE_THEN "ct" SUBST1_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_MUL] THEN
    USE_THEN "dmb" SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ct" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `?lf:(C->bool)->(B->bool).
        !y. y IN tb ==> curve_place (k,l) (h:A->B) (lf y) /\ pm (lf y) = y`
  (X_CHOOSE_THEN `lf:(C->bool)->(B->bool)` (LABEL_TAC "lf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "sj" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y0:C->bool. y0 IN tb` (X_CHOOSE_TAC `y0:C->bool`) THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ct2" MP_TAC THEN REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y P. P IN IMAGE (lf:(C->bool)->(B->bool)) (tb DELETE y)
          ==> curve_place (k,l) (h:A->B) P /\ pm P IN tb /\ ~(pm P = y) /\
              ~(pm P IN u)`
  (LABEL_TAC "m2") THENL
   [GEN_TAC THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_DELETE] THEN
    X_GEN_TAC `y':C->bool` THEN STRIP_TAC THEN
    USE_THEN "lf" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y':C->bool) IN tb`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN tb
        ==> ?f. f IN w /\ ~((r:B->C) f = ring_0 fb) /\
                (!P. curve_place (k,l) (h:A->B) P
                     ==> &0 <= curve_ord l P f +
                               &3 * (if P IN IMAGE (P0:(C->bool)->(B->bool)) u
                                     then &1 else &0) -
                               (if P IN IMAGE (lf:(C->bool)->(B->bool))
                                              (tb DELETE y)
                                then &1 else &0))`
  MP_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    ABBREV_TAC
     `ey = frag_sub (frag_cmul (&3) (d0:(B->bool)frag))
            (iterate frag_add (tb DELETE y)
              (\y':C->bool. frag_of ((lf:(C->bool)->(B->bool)) y')))` THEN
    SUBGOAL_THEN `CARD(tb DELETE (y:C->bool)) = 2 * gn` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARD_DELETE] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ey IN group_carrier
             (free_abelian_group {P | curve_place (k,l) (h:A->B) P}) /\
      curve_divisor_degree (k,l) h ey = &gn /\
      (!P. dest_frag (ey:(B->bool)frag) P =
           &3 * (if P IN IMAGE (P0:(C->bool)->(B->bool)) u
                 then &1 else &0) -
           (if P IN IMAGE (lf:(C->bool)->(B->bool)) (tb DELETE y)
            then &1 else &0))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "ey" THEN REPEAT CONJ_TAC THENL
       [USE_THEN "cls" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "clc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP THEN
          REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
        REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_CMUL] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `lf:(C->bool)->(B->bool)`;
          `tb DELETE (y:C->bool)`] CURVE_DIVISOR_DEGREE_ITERATE_POINTS) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE];
          DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC;
        X_GEN_TAC `P:B->bool` THEN
        REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_CMUL] THEN
        ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
        MATCH_MP_TAC DEST_FRAG_ITERATE_FRAG_OF_INJ THEN
        ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `ey:(B->bool)frag`]
     CURVE_RIEMANN_NONZERO_SECTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[INT_LE_REFL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eff")) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `x:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul l ((h:A->B) c) x` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`;
                   `x:B`] CURVE_ORD_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "eff" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sc:(C->bool)->B` (LABEL_TAC "sc")) THEN
  SUBGOAL_THEN
   `!y. y IN tb
        ==> (!P. curve_place (k,l) (h:A->B) P /\
                 ~(P IN IMAGE (P0:(C->bool)->(B->bool)) u)
                 ==> &0 <= curve_ord l P ((sc:(C->bool)->B) y)) /\
            (!P. P IN IMAGE (P0:(C->bool)->(B->bool)) u
                 ==> -- &3 <= curve_ord l P (sc y)) /\
            (!y'. y' IN tb /\ ~(y' = y)
                  ==> &1 <= curve_ord l ((lf:(C->bool)->(B->bool)) y')
                                        (sc y))`
  (LABEL_TAC "lo") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "sc" (fun th -> LABEL_TAC "ef"
      (el 2 (CONJUNCTS(MATCH_MP th (ASSUME `(y:C->bool) IN tb`))))) THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      USE_THEN "ef" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `curve_place (k,l) (h:A->B) P`))) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC;
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "m1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
       (ASSUME `(P:B->bool) IN IMAGE (P0:(C->bool)->(B->bool)) u`))) THEN
      SUBGOAL_THEN
       `~((P:B->bool) IN IMAGE (lf:(C->bool)->(B->bool)) (tb DELETE y))`
      ASSUME_TAC THENL
       [DISCH_THEN(fun th -> USE_THEN "m2" (MP_TAC o C MATCH_MP th)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "ef" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `curve_place (k,l) (h:A->B) P`))) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      X_GEN_TAC `y':C->bool` THEN STRIP_TAC THEN
      USE_THEN "lf" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
       (ASSUME `(y':C->bool) IN tb`))) THEN
      SUBGOAL_THEN
       `(lf:(C->bool)->(B->bool)) y' IN IMAGE lf (tb DELETE y) /\
        ~(lf y' IN IMAGE (P0:(C->bool)->(B->bool)) u)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN EXISTS_TAC `y':C->bool` THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(fun th -> USE_THEN "m1" (MP_TAC o C MATCH_MP th)) THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      USE_THEN "ef" (fun th -> MP_TAC(MATCH_MP th (ASSUME
       `curve_place (k,l) (h:A->B) ((lf:(C->bool)->(B->bool)) y')`))) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN tb
        ==> (!q. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                             q /\
                 ~(q IN u)
                 ==> &0 <= curve_ord fb q
                            ((r:B->C) ((sc:(C->bool)->B) y))) /\
            (!q. q IN u ==> -- &3 <= curve_ord fb q (r (sc y))) /\
            (!P. curve_place (k,l) (h:A->B) P /\ ~(pm P IN u)
                 ==> curve_ord l P (sc y) <= curve_ord fb (pm P) (r (sc y)))`
  (LABEL_TAC "rb") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "sc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN tb`))) THEN
    USE_THEN "lo" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN tb`))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
      `P0:(C->bool)->(B->bool)`; `-- &3:int`; `(sc:(C->bool)->B) y`]
     CURVE_CRED_RESIDUE_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y y'. y IN tb /\ y' IN tb /\ ~(y' = y)
           ==> &1 <= curve_ord fb y' ((r:B->C) (sc y))`
  (LABEL_TAC "rz") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "lf" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
     (ASSUME `(y':C->bool) IN tb`))) THEN
    USE_THEN "rb" (fun th -> MP_TAC(SPEC `(lf:(C->bool)->(B->bool)) y'`
     (el 2 (CONJUNCTS(MATCH_MP th (ASSUME `(y:C->bool) IN tb`)))))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "lo" (fun th -> MP_TAC(SPEC `y':C->bool`
     (el 2 (CONJUNCTS(MATCH_MP th (ASSUME `(y:C->bool) IN tb`)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN tb ==> curve_ord fb y ((r:B->C) (sc y)) <= &0`
  (LABEL_TAC "re") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    USE_THEN "sc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN tb`))) THEN
    USE_THEN "rb" (fun th ->
      let ths = CONJUNCTS(MATCH_MP th (ASSUME `(y:C->bool) IN tb`)) in
      LABEL_TAC "r1" (el 0 ths) THEN LABEL_TAC "r2" (el 1 ths)) THEN
    SUBGOAL_THEN
     `(r:B->C) (sc (y:C->bool)) IN
      curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
       (frag_sub (frag_cmul (&3) d0s) (iterate frag_add tb frag_of))`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_SING]] THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "rcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISJ2_TAC THEN X_GEN_TAC `q:C->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_CMUL] THEN
    ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF] THEN
    ASM_CASES_TAC `(q:C->bool) IN u` THENL
     [SUBGOAL_THEN `~((q:C->bool) IN tb)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "r2" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `(q:C->bool) IN u`))) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(q:C->bool) IN tb` THENL
     [ASM_CASES_TAC `q:C->bool = y` THENL
       [UNDISCH_THEN `q:C->bool = y` SUBST_ALL_TAC THEN
        UNDISCH_TAC `&0 < curve_ord fb y ((r:B->C) (sc y))` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        USE_THEN "rz" (MP_TAC o SPECL [`y:C->bool`; `q:C->bool`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
      USE_THEN "r1" (MP_TAC o SPEC `q:C->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN tb
        ==> curve_ord l ((lf:(C->bool)->(B->bool)) y)
                        ((sc:(C->bool)->B) y) <= &0`
  (LABEL_TAC "le") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "lf" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
     (ASSUME `(y:C->bool) IN tb`))) THEN
    USE_THEN "rb" (fun th -> MP_TAC(SPEC `(lf:(C->bool)->(B->bool)) y`
     (el 2 (CONJUNCTS(MATCH_MP th (ASSUME `(y:C->bool) IN tb`)))))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "re" (fun th -> MP_TAC(MATCH_MP th
     (ASSUME `(y:C->bool) IN tb`))) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`tb:(C->bool)->bool`; `y0:C->bool`; `lf:(C->bool)->(B->bool)`;
    `sc:(C->bool)->B`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    USE_THEN "sc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN tb`))) THEN
    USE_THEN "lo" (fun th ->
      let ths = CONJUNCTS(MATCH_MP th (ASSUME `(y:C->bool) IN tb`)) in
      LABEL_TAC "l1" (el 0 ths) THEN LABEL_TAC "l2" (el 1 ths)) THEN
    USE_THEN "rb" (fun th ->
      let ths = CONJUNCTS(MATCH_MP th (ASSUME `(y:C->bool) IN tb`)) in
      LABEL_TAC "r1" (el 0 ths) THEN LABEL_TAC "r2" (el 1 ths)) THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN CONJ_TAC THENL
       [USE_THEN "wc" MP_TAC THEN
        UNDISCH_TAC `(sc:(C->bool)->B) y IN w` THEN SET_TAC[];
        ALL_TAC] THEN
      DISJ2_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[DEST_FRAG_CMUL] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [USE_THEN "l2" (fun th -> MP_TAC(MATCH_MP th (ASSUME
         `(P:B->bool) IN IMAGE (P0:(C->bool)->(B->bool)) u`))) THEN
        INT_ARITH_TAC;
        USE_THEN "l1" (MP_TAC o SPEC `P:B->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC]];
      ASM_SMT_TAC[];
      REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN CONJ_TAC THENL
       [USE_THEN "rcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISJ2_TAC THEN X_GEN_TAC `q:C->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[DEST_FRAG_CMUL] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [USE_THEN "r2" (fun th -> MP_TAC(MATCH_MP th (ASSUME
         `(q:C->bool) IN u`))) THEN
        INT_ARITH_TAC;
        USE_THEN "r1" (MP_TAC o SPEC `q:C->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; INT_ARITH_TAC]]];
    MAP_EVERY X_GEN_TAC [`y:C->bool`; `y':C->bool`] THEN STRIP_TAC THEN
    USE_THEN "rz" (MP_TAC o SPECL [`y:C->bool`; `y':C->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "lo" (fun th -> MP_TAC(SPEC `y':C->bool`
     (el 2 (CONJUNCTS(MATCH_MP th (ASSUME `(y:C->bool) IN tb`)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE BASIS: L(3 D0) has a basis t of 2 g + 1 elements of w, with 1 among   *)
(* them, whose residues are a basis of L(3 D0s): t = 1 and the sections      *)
(* sc y of CURVE_CRED_FRAME_SECTIONS, y other than y0. They are independent, *)
(* and so are their residues (CURVE_PLACES_RING_INDEPENDENT_ONE at the       *)
(* places lf y of l and at the places y of fb); both L-spaces have dimension *)
(* 2 g + 1 (CURVE_LSPACE_DIMENSION_LARGE_DEGREE, equal genera), so both sets *)
(* span (SUBMODULE_SUBSET_RING_SPAN_INDEPENDENT). Neither general position   *)
(* nor a disc or a coordinate is asked of the frame, only the places P0 y.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_BASIS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y)
     ==> ?t. FINITE t /\ CARD t = 2 * curve_genus (k,l) h + 1 /\
             ring_1 l IN t /\ t SUBSET w /\
             t SUBSET
             curve_lspace (k,l) h
              (frag_cmul (&3) (iterate frag_add u (\y. frag_of (P0 y)))) /\
             curve_lspace (k,l) h
              (frag_cmul (&3) (iterate frag_add u (\y. frag_of (P0 y))))
             SUBSET ring_span (k,l) h t /\
             (!a b. a IN t /\ b IN t /\ r a = r b ==> a = b) /\
             ring_independent (subfield_generated fb (IMAGE s v),fb) I
              (IMAGE r t) /\
             curve_lspace (subfield_generated fb (IMAGE s v),fb) I
              (frag_cmul (&3) (iterate frag_add u frag_of))
             SUBSET
             ring_span (subfield_generated fb (IMAGE s v),fb) I (IMAGE r t)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs rp rc rf pl dl ge fu cu p1" THEN
  SUBGOAL_THEN
   `!y. y IN u
        ==> curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y`
  (LABEL_TAC "pu") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    USE_THEN "p1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C->bool) IN u`))) THEN
    USE_THEN "pl" (fun th -> MP_TAC(MATCH_MP th (ASSUME
     `curve_place (k,l) (h:A->B) ((P0:(C->bool)->(B->bool)) y)`))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `P0:(C->bool)->(B->bool)`] CURVE_CRED_FRAME_SECTIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `tb:(C->bool)->bool`
   (X_CHOOSE_THEN `y0:C->bool`
     (X_CHOOSE_THEN `lf:(C->bool)->(B->bool)`
       (X_CHOOSE_THEN `sc:(C->bool)->B` MP_TAC)))) THEN
  INTRO_TAC "ft ct y0 pt sp sz" THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`]
    CURVE_CRED_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 5 ths] THEN
    LABEL_TAC "d1" (el 4 ths) THEN LABEL_TAC "feb" (el 6 ths) THEN
    LABEL_TAC "acb" (el 7 ths) THEN LABEL_TAC "d1b" (el 10 ths)) THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CHART_FIBRE_REGPRO_RING th) in
    LABEL_TAC "w1" (el 4 ths) THEN LABEL_TAC "rcar" (el 5 ths) THEN
    LABEL_TAC "r1" (el 7 ths)) THEN
  USE_THEN "feb" (ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `gn = curve_genus (k,l) (h:A->B)` THEN
  REMOVE_THEN "ge" (ASSUME_TAC o SYM) THEN
  ABBREV_TAC
   `d0 = iterate frag_add u
          (\y:C->bool. frag_of ((P0:(C->bool)->(B->bool)) y))` THEN
  ABBREV_TAC `d0s:(C->bool)frag = iterate frag_add u frag_of` THEN
  SUBGOAL_THEN
   `d0 IN group_carrier
           (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h d0 = &gn /\
    (!P. dest_frag (d0:(B->bool)frag) P =
         if P IN IMAGE (P0:(C->bool)->(B->bool)) u then &1 else &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      USE_THEN "cu" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_POINTS THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `P:B->bool` THEN
      MATCH_MP_TAC DEST_FRAG_ITERATE_FRAG_OF_INJ THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d0s IN group_carrier
           (free_abelian_group
             {w | curve_place
                   (subfield_generated fb (IMAGE (s:A->C) v),fb) I w}) /\
    curve_divisor_degree (subfield_generated fb (IMAGE (s:A->C) v),fb) I
     d0s = &gn /\
    (!y. dest_frag (d0s:(C->bool)frag) y = if y IN u then &1 else &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d0s" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ITERATE_FRAG_OF_SET_IN_FREE_ABELIAN_GROUP THEN
      ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
      USE_THEN "cu" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CURVE_DIVISOR_DEGREE_ITERATE_SET THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[DEST_FRAG_ITERATE_FRAG_OF]];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC `free_abelian_group {w | curve_place (k,l) (h:A->B) w}`
          CARRIER_SUBGROUP_OF)) THEN
  DISCH_THEN(LABEL_TAC "clc" o last o CONJUNCTS) THEN
  MP_TAC(MATCH_MP FREE_ABELIAN_SUBGROUP_FRAG_CLOSED
   (ISPEC
     `free_abelian_group
       {w | curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I w}`
     CARRIER_SUBGROUP_OF)) THEN
  DISCH_THEN(LABEL_TAC "clcb" o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_cmul (&3) (d0:(B->bool)frag)`]
   CURVE_LSPACE_DIMENSION_LARGE_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
    MP_TAC(SPEC `gn:num` INT_POS) THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fgl") (LABEL_TAC "dml"))] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `frag_cmul (&3) (d0s:(C->bool)frag)`]
   CURVE_LSPACE_DIMENSION_LARGE_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
    MP_TAC(SPEC `gn:num` INT_POS) THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fgb") (LABEL_TAC "dmb"))] THEN
  SUBGOAL_THEN
   `module_dimension k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_cmul (&3) d0))) = 2 * gn + 1 /\
    module_dimension (subfield_generated fb (IMAGE (s:A->C) v))
     (submodule_generated (subfield_generated fb (IMAGE s v))
       (algebra_module (subfield_generated fb (IMAGE s v),fb) I)
       (curve_lspace (subfield_generated fb (IMAGE s v),fb) I
         (frag_cmul (&3) d0s))) = 2 * gn + 1`
  (CONJUNCTS_THEN2 (LABEL_TAC "dl2") (LABEL_TAC "db2")) THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `tb:(C->bool)->bool`; `y0:C->bool`;
    `lf:(C->bool)->(B->bool)`; `sc:(C->bool)->B`]
   CURVE_PLACES_RING_INDEPENDENT_ONE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fe" ACCEPT_TAC;
      USE_THEN "y0" ACCEPT_TAC;
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
      USE_THEN "sp" (fun th -> MP_TAC(MATCH_MP th (CONJ
       (ASSUME `(y:C->bool) IN tb`) (ASSUME `~(y:C->bool = y0)`)))) THEN
      REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`y:C->bool`; `y':C->bool`] THEN STRIP_TAC THEN
      USE_THEN "sz" (MP_TAC o SPECL [`y:C->bool`; `y':C->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "il")
     (CONJUNCTS_THEN2 (LABEL_TAC "ol") (LABEL_TAC "jl")))] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `tb:(C->bool)->bool`; `y0:C->bool`; `\y:C->bool. y`;
    `\y:C->bool. (r:B->C) (sc y)`]
   CURVE_PLACES_RING_INDEPENDENT_ONE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "feb" ACCEPT_TAC;
      USE_THEN "y0" ACCEPT_TAC;
      ASM_SIMP_TAC[];
      X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
      USE_THEN "sp" (fun th -> MP_TAC(MATCH_MP th (CONJ
       (ASSUME `(y:C->bool) IN tb`) (ASSUME `~(y:C->bool = y0)`)))) THEN
      REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`y:C->bool`; `y':C->bool`] THEN STRIP_TAC THEN
      USE_THEN "sz" (MP_TAC o SPECL [`y:C->bool`; `y':C->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ib")
     (CONJUNCTS_THEN2 (LABEL_TAC "ob") (LABEL_TAC "jb")))] THEN
  SUBGOAL_THEN
   `!y. y IN tb /\ ~(y = y0)
        ==> ~((r:B->C) ((sc:(C->bool)->B) y) = ring_1 fb)`
  (LABEL_TAC "ob'") THENL
   [X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN DISCH_TAC THEN
    USE_THEN "ob" MP_TAC THEN REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN
    EXISTS_TAC `y:C->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_1 l INSERT IMAGE (sc:(C->bool)->B) (tb DELETE y0) /\
          b IN ring_1 l INSERT IMAGE sc (tb DELETE y0) /\
          (r:B->C) a = r b
          ==> a = b`
  (LABEL_TAC "rinj") THENL
   [REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_DELETE] THEN
    USE_THEN "r1" MP_TAC THEN USE_THEN "ob'" MP_TAC THEN
    USE_THEN "jb" MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (r:B->C) (ring_1 l INSERT IMAGE (sc:(C->bool)->B) (tb DELETE y0)) =
    ring_1 fb INSERT IMAGE (\y. r (sc y)) (tb DELETE y0)`
  (LABEL_TAC "it") THENL
   [REWRITE_TAC[IMAGE_CLAUSES; GSYM IMAGE_o; o_DEF] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (ring_1 l INSERT IMAGE (sc:(C->bool)->B) (tb DELETE y0)) /\
    CARD (ring_1 l INSERT IMAGE (sc:(C->bool)->B) (tb DELETE y0)) =
    2 * gn + 1`
  (CONJUNCTS_THEN2 (LABEL_TAC "tf") (LABEL_TAC "tc")) THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_DELETE; CARD_CLAUSES] THEN
    MP_TAC(ISPECL [`sc:(C->bool)->B`; `tb DELETE (y0:C->bool)`]
      CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
      USE_THEN "jl" MP_TAC THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CARD_DELETE] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_1 l INSERT IMAGE (sc:(C->bool)->B) (tb DELETE y0) SUBSET w /\
    ring_1 l INSERT IMAGE (sc:(C->bool)->B) (tb DELETE y0) SUBSET
    curve_lspace (k,l) (h:A->B) (frag_cmul (&3) d0) /\
    ring_1 fb INSERT IMAGE (\y. (r:B->C) (sc y)) (tb DELETE y0) SUBSET
    curve_lspace (subfield_generated fb (IMAGE (s:A->C) v),fb) I
     (frag_cmul (&3) d0s)`
  (CONJUNCTS_THEN2 (LABEL_TAC "tw")
    (CONJUNCTS_THEN2 (LABEL_TAC "tl") (LABEL_TAC "tr"))) THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_DELETE] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "w1" ACCEPT_TAC;
      X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
      USE_THEN "sp" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `(y:C->bool) IN tb /\ ~(y = y0)`))) THEN
      SIMP_TAC[];
      REWRITE_TAC[curve_lspace; IN_ELIM_THM; RING_1] THEN DISJ2_TAC THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
        CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[DEST_FRAG_CMUL] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN INT_ARITH_TAC;
      X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
      USE_THEN "sp" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `(y:C->bool) IN tb /\ ~(y = y0)`))) THEN
      SIMP_TAC[];
      REWRITE_TAC[curve_lspace; IN_ELIM_THM; RING_1] THEN DISJ2_TAC THEN
      X_GEN_TAC `q:C->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `q:C->bool`] CURVE_ORD_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[DEST_FRAG_CMUL] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN INT_ARITH_TAC;
      X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
      USE_THEN "sp" (fun th -> MP_TAC(MATCH_MP th
       (ASSUME `(y:C->bool) IN tb /\ ~(y = y0)`))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `t = ring_1 l INSERT IMAGE (sc:(C->bool)->B) (tb DELETE y0)` THEN
  EXISTS_TAC `t:B->bool` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "tf" ACCEPT_TAC;
    USE_THEN "tc" ACCEPT_TAC;
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_INSERT];
    USE_THEN "tw" ACCEPT_TAC;
    USE_THEN "tl" ACCEPT_TAC;
    MATCH_MP_TAC SUBMODULE_SUBSET_RING_SPAN_INDEPENDENT THEN
    ASM_REWRITE_TAC[LE_REFL] THEN
    MATCH_MP_TAC CURVE_LSPACE_SUBMODULE THEN ASM_REWRITE_TAC[];
    USE_THEN "rinj" ACCEPT_TAC;
    USE_THEN "it" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "ib" ACCEPT_TAC;
    MATCH_MP_TAC SUBMODULE_SUBSET_RING_SPAN_INDEPENDENT THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "feb" ACCEPT_TAC;
      MATCH_MP_TAC CURVE_LSPACE_SUBMODULE THEN ASM_REWRITE_TAC[];
      USE_THEN "fgb" ACCEPT_TAC;
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      USE_THEN "it" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "tr" ACCEPT_TAC;
      USE_THEN "it" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ib" ACCEPT_TAC;
      MP_TAC(ISPECL [`r:B->C`; `t:B->bool`] CARD_IMAGE_INJ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "rinj" MP_TAC THEN MESON_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[LE_REFL]]]);;

(* ------------------------------------------------------------------------- *)
(* The basis in a longer form, a corollary (the same statement for           *)
(* the frame in general position with its discs and                          *)
(* coordinates z).                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_CRED_FRAME_BASIS = prove
 (`!k l (h:A->B) v (fb:C ring) s w r pm u z P0.
     field_extension (k,l) h /\ algebraically_closed_field k /\
     curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
     valuation_subring k v /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_over (subfield_generated fb (IMAGE s v),fb) I /\
     finitely_generated_extension (subfield_generated fb (IMAGE s v),fb) I /\
     (!P. curve_place (k,l) h P
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I (pm P)) /\
     (!f d. f IN w /\ ~(r f = ring_0 fb) /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!P. curve_place (k,l) h P ==> dest_frag d P = curve_ord l P f)
            ==> !q. curve_place (subfield_generated fb (IMAGE s v),fb) I q
                    ==> dest_frag (frag_extend (frag_of o pm) d) q =
                        curve_ord fb q (r f)) /\
     curve_genus (k,l) h =
     curve_genus (subfield_generated fb (IMAGE s v),fb) I /\
     FINITE u /\ CARD u = curve_genus (k,l) h /\
     (!y. y IN u
          ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y) /\
     (!x. x IN ring_carrier fb /\
          (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
               ~(y IN u)
               ==> &0 <= curve_ord fb y x) /\
          (!y. y IN u ==> -- &1 <= curve_ord fb y x)
          ==> x IN IMAGE s v) /\
     (!y. y IN u
          ==> residue_disc (k,l) h v (fb,s) (w,r) y
               {P | curve_place (k,l) h P /\ pm P = y} (z y)) /\
     (!y. y IN u
          ==> curve_place (k,l) h (P0 y) /\ pm (P0 y) = y /\
              curve_eval (k,l) h (P0 y) (z y) = ring_0 k)
     ==> ?t. FINITE t /\ CARD t = 2 * curve_genus (k,l) h + 1 /\
             ring_1 l IN t /\ t SUBSET w /\
             t SUBSET
             curve_lspace (k,l) h
              (frag_cmul (&3) (iterate frag_add u (\y. frag_of (P0 y)))) /\
             curve_lspace (k,l) h
              (frag_cmul (&3) (iterate frag_add u (\y. frag_of (P0 y))))
             SUBSET ring_span (k,l) h t /\
             (!a b. a IN t /\ b IN t /\ r a = r b ==> a = b) /\
             ring_independent (subfield_generated fb (IMAGE s v),fb) I
              (IMAGE r t) /\
             curve_lspace (subfield_generated fb (IMAGE s v),fb) I
              (frag_cmul (&3) (iterate frag_add u frag_of))
             SUBSET
             ring_span (subfield_generated fb (IMAGE s v),fb) I (IMAGE r t)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe ac co fg vs rp rc rf pl dl ge fu cu pu gp di p0" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `P0:(C->bool)->(B->bool)`] CURVE_CRED_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cred_frame_saved_interface;;
type_invention_error := mg_cred_frame_saved_tie;;
