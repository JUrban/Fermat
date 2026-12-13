(* ========================================================================= *)
(* ONE CHART AND ONE FIBRE: the polar part of the residue of a function      *)
(* that is close to 1.                                                       *)
(*                                                                           *)
(* Setting: a component chart (w,r) (dom,nodes,pm) of a function field l     *)
(* over k with residue curve fb (FLT/curveresiduedisc.ml), the               *)
(* valuation ring v of k being the unit ball of an absolute value abv; a     *)
(* place y of fb off the nodes; z in w whose residue u = r z has order 1 at  *)
(* y. Nothing else of a covering is used: no second chart, no annulus, no    *)
(* genus.                                                                    *)
(*                                                                           *)
(* NO CANCELLATION (REGULAR_PROLONGATION_NO_CANCELLATION_SUM). If finitely   *)
(* many elements xf i of w have residues, not 0, of pairwise different       *)
(* orders at y, and a combination of them with coefficients al i in k lies   *)
(* in w, then every al i lies in v and the residue of the combination is the *)
(* combination of the residues with the coefficients s (al i). (For two      *)
(* terms: REGULAR_PROLONGATION_NO_CANCELLATION of FLT/mg_cover_sp.ml.)       *)
(* It rests on CURVE_ORD_RING_SUM_DISTINCT: a finite sum of functions whose  *)
(* nonzero terms have pairwise different orders at a place has the least of  *)
(* these orders, and is not 0 unless all terms are.                          *)
(*                                                                           *)
(* THE POLAR PART (COMPONENT_CHART_FIBRE_POLAR_PART). Let f = 1 + c eps      *)
(* with eps in w and c a nonzero non-unit of v, and let nf, df in w have the *)
(* residue u^n and satisfy ord_P f + ord_P df = ord_P nf at the places P of  *)
(* the fibre of y, and nf - df = the sum over 1 <= i <= n of gam i z^(n-i).  *)
(* Then gam i / c lies in v for all i, and                                   *)
(*    r eps = rg + the sum over 1 <= i <= n of s (gam i / c) / u^i           *)
(* with rg regular at y. (Proof: f df / nf has no zero or pole on the fibre  *)
(* and residue 1; write df (f - 1) = (f df / nf - 1) nf + (nf - df), divide  *)
(* by c and apply NO CANCELLATION to the n + 1 terms.)                       *)
(*                                                                           *)
(* THE TWO CASES in which it is used, for a coordinate z of the fibre (z     *)
(* regular on the fibre with values in the maximal ideal of v; [a] denotes   *)
(* the place of the fibre where z has the value a):                          *)
(*  COMPONENT_CHART_FIBRE_POLAR_PART_ADD: the divisor [a] + [a'] - [a''] -   *)
(*    [0] of f on the fibre gives |a'' - a - a'| <= |c|, |a a'| <= |c| and   *)
(*    r eps = rg + s ((a'' - a - a') / c) / u + s (a a' / c) / u^2;          *)
(*  COMPONENT_CHART_FIBRE_POLAR_PART_POW: the divisor p [a] - [b] - (p - 1)  *)
(*    [0] gives the n = p statement with gam 1 = b - p a and gam i = binom   *)
(*    (p,i) (- a)^i; COMPONENT_CHART_FIBRE_POLAR_PART_PRIME: for a prime p   *)
(*    with |p| |a|^2 < |c|: |b - p a| <= |c|, |a|^p <= |c| and               *)
(*    r eps = rg + s ((b - p a) / c) / u + s ((- a)^p / c) / u^p.            *)
(*  COMPONENT_CHART_FIBRE_COORDINATE_SHIFT moves the base point: z - a0 is   *)
(*  again a coordinate of the fibre.                                         *)
(*                                                                           *)
(* HOW f = 1 + c eps ARISES (REGULAR_PROLONGATIONS_UNIT_RESIDUE_SCALING): a  *)
(* function, not 1, that is integral with residue 1 for two regular          *)
(* prolongations is 1 + c eps with c a nonzero non-unit of v and eps         *)
(* integral for both, not both residues of eps zero; eps is regular, and     *)
(* vanishes, where f is regular, and takes the value 1                       *)
(* (CURVE_PLACE_SCALED_DIFFERENCE).                                          *)
(*                                                                           *)
(* The needs line is read as in a fresh load of that file. The text is       *)
(* priority-robust (num on top, then real, then int); the interface and      *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_cover_fibre_local_saved_tie = !type_invention_error;;
(* The one needs line is read as in a fresh load of that file.               *)
type_invention_error := false;;
needs "FLT/mg_cover_sp.ml";;
needs "Library/fieldtheory_lemmas.ml";;
type_invention_error := true;;

let mg_cover_fibre_local_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Sums of functions with different orders at a place.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite sum of functions whose nonzero terms have pairwise different     *)
(* orders at a place: either all terms are 0, or the sum is not 0 and its    *)
(* order is the least order of a nonzero term.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_RING_SUM_DISTINCT = prove
 (`!k l (h:A->B) w (fam:N->B) u.
        curve_place (k,l) h w /\ FINITE u /\
        (!i. i IN u ==> fam i IN ring_carrier l) /\
        (!i j. i IN u /\ j IN u /\
               ~(fam i = ring_0 l) /\ ~(fam j = ring_0 l) /\
               curve_ord l w (fam i) = curve_ord l w (fam j)
               ==> i = j)
        ==> (!i. i IN u ==> fam i = ring_0 l) \/
            ~(ring_sum l u fam = ring_0 l) /\
            ?i. i IN u /\ ~(fam i = ring_0 l) /\
                curve_ord l w (ring_sum l u fam) = curve_ord l w (fam i) /\
                !j. j IN u /\ ~(fam j = ring_0 l)
                    ==> curve_ord l w (fam i) <= curve_ord l w (fam j)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  SPEC_TAC(`u:N->bool`,`u:N->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:N`; `u:N->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih")
   (CONJUNCTS_THEN2 (LABEL_TAC "nin") (LABEL_TAC "fin"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (LABEL_TAC "inj")) THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:N` THEN DISCH_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT];
      MAP_EVERY X_GEN_TAC [`i:N`; `j:N`] THEN STRIP_TAC THEN
      USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fam:N->B) a IN ring_carrier l` (LABEL_TAC "ca") THENL
   [USE_THEN "car" MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `a:N`; `fam:N->B`; `u:N->bool`]
    (CONJUNCT2 RING_SUM_CLAUSES)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (LABEL_TAC "z")
   (CONJUNCTS_THEN2 (LABEL_TAC "nz")
     (X_CHOOSE_THEN `i0:N` (CONJUNCTS_THEN2 (LABEL_TAC "i0u")
       (CONJUNCTS_THEN2 (LABEL_TAC "i0n")
         (CONJUNCTS_THEN2 (LABEL_TAC "i0o") (LABEL_TAC "i0m"))))))) THENL
   [SUBGOAL_THEN `ring_sum l u (fam:N->B) = ring_0 l` SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `ring_sum l u (\i:N. ring_0 l:B)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[] THEN
        USE_THEN "z" ACCEPT_TAC;
        REWRITE_TAC[RING_SUM_0]];
      ALL_TAC] THEN
    USE_THEN "ca" (fun th -> REWRITE_TAC[MATCH_MP RING_ADD_RZERO th]) THEN
    ASM_CASES_TAC `(fam:N->B) a = ring_0 l` THENL
     [DISJ1_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `a:N` THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `j:N` THEN
      ASM_CASES_TAC `j:N = a` THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      USE_THEN "z" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `ring_sum l u (fam:N->B) IN ring_carrier l`
   (LABEL_TAC "cs") THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:N = i0)` (LABEL_TAC "ai") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "nin" MP_TAC THEN USE_THEN "i0u" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ASM_CASES_TAC `(fam:N->B) a = ring_0 l` THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "cs" (fun th -> REWRITE_TAC[MATCH_MP RING_ADD_LZERO th]) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `i0:N` THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN X_GEN_TAC `j:N` THEN
    ASM_CASES_TAC `j:N = a` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "i0m" (ACCEPT_TAC o SPEC `j:N`);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(curve_ord l w ((fam:N->B) a) = curve_ord l w (fam i0))`
   (LABEL_TAC "ne") THENL
   [DISCH_TAC THEN USE_THEN "ai" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  DISJ_CASES_TAC(INT_ARITH
   `curve_ord l w ((fam:N->B) a) < curve_ord l w (fam i0) \/
    curve_ord l w (fam i0) <= curve_ord l w (fam a)`) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `(fam:N->B) a`; `ring_sum l u (fam:N->B)`]
      CURVE_ORD_ADD_STRICT_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `a:N` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
    X_GEN_TAC `j:N` THEN
    ASM_CASES_TAC `j:N = a` THEN ASM_REWRITE_TAC[INT_LE_REFL] THEN
    DISCH_THEN(fun th -> USE_THEN "i0m" (MP_TAC o C MATCH_MP th)) THEN
    UNDISCH_TAC
     `curve_ord l w ((fam:N->B) a) < curve_ord l w (fam i0)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l ((fam:N->B) a) (ring_sum l u fam) =
    ring_add l (ring_sum l u fam) (fam a)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
    `ring_sum l u (fam:N->B)`; `(fam:N->B) a`]
    CURVE_ORD_ADD_STRICT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `curve_ord l w ((fam:N->B) i0) <= curve_ord l w (fam a)` THEN
    USE_THEN "ne" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `i0:N` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
  X_GEN_TAC `j:N` THEN ASM_CASES_TAC `j:N = a` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "i0m" (ACCEPT_TAC o SPEC `j:N`));;

(* ========================================================================= *)
(* Finite sums under the residue map of a regular prolongation; no           *)
(* cancellation among finitely many terms.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A finite combination of integral elements with coefficients in v is       *)
(* integral, and its residue is the combination of the residues.             *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RING_SUM = prove
 (`!k l (h:A->B) v (fb:C ring) s w r (u:N->bool) be xf.
        valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        FINITE u /\
        (!i. i IN u ==> be i IN v /\ xf i IN w)
        ==> ring_sum l u (\i. ring_mul l (h (be i)) (xf i)) IN w /\
            r (ring_sum l u (\i. ring_mul l (h (be i)) (xf i))) =
            ring_sum fb u (\i. ring_mul fb (s (be i)) (r (xf i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vs")
   (CONJUNCTS_THEN2 (LABEL_TAC "rp") MP_TAC)) THEN
  USE_THEN "rp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS th) in
    LABEL_TAC "wc" (el 0 ths) THEN LABEL_TAC "w0" (el 1 ths) THEN
    LABEL_TAC "rc" (el 3 ths) THEN LABEL_TAC "r0" (el 4 ths) THEN
    LABEL_TAC "add" (el 6 ths) THEN LABEL_TAC "mul" (el 8 ths)) THEN
  USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    LABEL_TAC "hv" (CONJUNCT2(CONJUNCT2
     (MATCH_MP REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))))) THEN
  GEN_REWRITE_TAC I [IMP_CONJ] THEN
  SPEC_TAC(`u:N->bool`,`u:N->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[CONJUNCT1 RING_SUM_CLAUSES] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:N`; `u:N->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih")
   (CONJUNCTS_THEN2 (LABEL_TAC "nin") (LABEL_TAC "fin"))) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "bv") (LABEL_TAC "xw")) (LABEL_TAC "rest")) THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [USE_THEN "rest" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sw") (LABEL_TAC "sr")) THEN
  SUBGOAL_THEN
   `(h:A->B) (be (a:N)) IN w /\ (r:B->C) (h (be a)) = s (be a)`
   (CONJUNCTS_THEN2 (LABEL_TAC "hw") (LABEL_TAC "hr")) THENL
   [USE_THEN "hv" MATCH_MP_TAC THEN USE_THEN "bv" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) (be (a:N))) (xf a) IN w /\
    (r:B->C) (ring_mul l (h (be a)) (xf a)) =
    ring_mul fb (s (be a)) (r (xf a))`
   (CONJUNCTS_THEN2 (LABEL_TAC "fw") (LABEL_TAC "fr")) THENL
   [USE_THEN "hr" (SUBST1_TAC o SYM) THEN USE_THEN "mul" MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) (be (a:N))) (xf a) IN ring_carrier l`
   (LABEL_TAC "fc") THENL
   [USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "fw" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fb ((s:A->C) (be (a:N))) ((r:B->C) (xf a)) IN ring_carrier fb`
   (LABEL_TAC "gc") THENL
   [USE_THEN "fr" (SUBST1_TAC o SYM) THEN USE_THEN "rc" MATCH_MP_TAC THEN
    USE_THEN "fw" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `a:N`; `\i:N. ring_mul l ((h:A->B) (be i)) (xf i)`;
    `u:N->bool`] (CONJUNCT2 RING_SUM_CLAUSES))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`fb:C ring`; `a:N`;
    `\i:N. ring_mul fb ((s:A->C) (be i)) ((r:B->C) (xf i))`;
    `u:N->bool`] (CONJUNCT2 RING_SUM_CLAUSES))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "add" (fun th -> MP_TAC(SPECL
   [`ring_mul l ((h:A->B) (be (a:N))) (xf a)`;
    `ring_sum l u (\i:N. ring_mul l ((h:A->B) (be i)) (xf i))`] th)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A real function on a finite nonempty set has a largest value.             *)
(* ------------------------------------------------------------------------- *)

let REAL_FINITE_ARGMAX = prove
 (`!(f:N->real) u.
        FINITE u /\ ~(u = {})
        ==> ?i. i IN u /\ !j. j IN u ==> f j <= f i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:N->real) u` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* If integral elements xf i have residues, not 0, of pairwise different     *)
(* orders at a place y, and a combination of them with coefficients in v     *)
(* has the residue 0, then every coefficient has the residue 0.              *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_RESIDUE_SUM_ZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w r y (u:N->bool) be xf.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        FINITE u /\
        (!i. i IN u ==> be i IN v /\ xf i IN w /\ ~(r (xf i) = ring_0 fb)) /\
        (!i j. i IN u /\ j IN u /\
               curve_ord fb y (r (xf i)) = curve_ord fb y (r (xf j))
               ==> i = j) /\
        r (ring_sum l u (\i. ring_mul l (h (be i)) (xf i))) = ring_0 fb
        ==> !i. i IN u ==> s (be i) = ring_0 fb`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs rp ffb feb carb pl fin fam inj rz" THEN
  SUBGOAL_THEN
   `(!i:N. i IN u ==> (be:N->A) i IN v) /\
    (!i. i IN u ==> (xf:N->B) i IN w) /\
    (!i. i IN u ==> ~((r:B->C) (xf i) = ring_0 fb))`
   (CONJUNCTS_THEN2 (LABEL_TAC "famv")
     (CONJUNCTS_THEN2 (LABEL_TAC "famw") (LABEL_TAC "famr"))) THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "fam" (fun f ->
      REWRITE_TAC[MATCH_MP f th]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i:N. i IN u ==> (s:A->C) (be i) IN ring_carrier fb) /\
    (!i. i IN u ==> (r:B->C) (xf i) IN ring_carrier fb)`
   (CONJUNCTS_THEN2 (LABEL_TAC "sbc") (LABEL_TAC "rxc")) THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_THEN(LABEL_TAC "iu") THENL
     [USE_THEN "iu" (fun iu -> USE_THEN "famv" (fun fv ->
        USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs ->
          USE_THEN "rp" (fun rp -> ACCEPT_TAC(CONJUNCT2(MATCH_MP
           (CONJUNCT1(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS
             (CONJ fe (CONJ vs rp)))) (MATCH_MP fv iu))))))));
      USE_THEN "rp" (fun rp -> MATCH_MP_TAC(el 3 (CONJUNCTS
        (MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))) THEN
      USE_THEN "famw" MATCH_MP_TAC THEN USE_THEN "iu" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:N. i IN u /\
          ~(ring_mul fb ((s:A->C) (be i)) ((r:B->C) (xf i)) = ring_0 fb)
          ==> curve_ord fb y (ring_mul fb (s (be i)) (r (xf i))) =
              curve_ord fb y (r (xf i))`
   (LABEL_TAC "os") THENL
   [X_GEN_TAC `i:N` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iu") (LABEL_TAC "nz")) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(s:A->C) (be (i:N))`; `(r:B->C) (xf (i:N))`]
     CURVE_ORD_SMUL) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "famv" MATCH_MP_TAC THEN
      USE_THEN "iu" ACCEPT_TAC;
      DISCH_TAC THEN REMOVE_THEN "nz" MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN USE_THEN "rxc" MATCH_MP_TAC THEN
      USE_THEN "iu" ACCEPT_TAC;
      USE_THEN "rxc" MATCH_MP_TAC THEN USE_THEN "iu" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `u:N->bool`; `be:N->A`; `xf:N->B`]
   REGULAR_PROLONGATION_RING_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:N` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "famv" MATCH_MP_TAC; USE_THEN "famw" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "rz" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "sz" o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `\i:N. ring_mul fb ((s:A->C) (be i)) ((r:B->C) (xf i))`;
    `u:N->bool`] CURVE_ORD_RING_SUM_DISTINCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:N` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      CONJ_TAC THENL
       [USE_THEN "sbc" MATCH_MP_TAC; USE_THEN "rxc" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`i:N`; `j:N`] THEN
      INTRO_TAC "iu ju ni nj oe" THEN USE_THEN "inj" MATCH_MP_TAC THEN
      USE_THEN "iu" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ju" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "iu" (fun iu -> USE_THEN "ni" (fun ni -> USE_THEN "os"
       (fun os -> SUBST1_TAC(SYM(MATCH_MP os (CONJ iu ni)))))) THEN
      USE_THEN "ju" (fun ju -> USE_THEN "nj" (fun nj -> USE_THEN "os"
       (fun os -> SUBST1_TAC(SYM(MATCH_MP os (CONJ ju nj)))))) THEN
      USE_THEN "oe" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "sz" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "allz") THEN X_GEN_TAC `i:N` THEN
  DISCH_THEN(LABEL_TAC "iu") THEN
  USE_THEN "iu" (fun iu -> USE_THEN "allz" (fun az ->
    MP_TAC(MATCH_MP az iu))) THEN
  MP_TAC(ISPECL [`fb:C ring`; `(s:A->C) (be (i:N))`; `(r:B->C) (xf (i:N))`]
    FIELD_MUL_EQ_0) THEN
  ANTS_TAC THENL
   [USE_THEN "ffb" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "sbc" MATCH_MP_TAC; USE_THEN "rxc" MATCH_MP_TAC] THEN
    USE_THEN "iu" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "iu" (fun iu -> USE_THEN "famr" (fun fr ->
    REWRITE_TAC[MATCH_MP fr iu])));;

(* ------------------------------------------------------------------------- *)
(* NO CANCELLATION among finitely many terms. Let the integral elements      *)
(* xf i have residues, not 0, of pairwise different orders at a place y of   *)
(* the residue curve. If a combination of them with coefficients al i in k   *)
(* is integral, then every coefficient lies in v, and the residue of the     *)
(* combination is the combination of the residues. (Divide by a coefficient  *)
(* of largest absolute value: if it were not in v, the quotient would have   *)
(* the residue 0 and a coefficient 1.)                                       *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_NO_CANCELLATION_SUM = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r y (u:N->bool) al xf.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        FINITE u /\
        (!i. i IN u
             ==> al i IN ring_carrier k /\ xf i IN w /\
                 ~(r (xf i) = ring_0 fb)) /\
        (!i j. i IN u /\ j IN u /\
               curve_ord fb y (r (xf i)) = curve_ord fb y (r (xf j))
               ==> i = j) /\
        ring_sum l u (\i. ring_mul l (h (al i)) (xf i)) IN w
        ==> (!i. i IN u ==> al i IN v) /\
            r (ring_sum l u (\i. ring_mul l (h (al i)) (xf i))) =
            ring_sum fb u (\i. ring_mul fb (s (al i)) (r (xf i)))`,
  let lemma = prove
   (`!(r:B ring) ha hc x.
        ha IN ring_carrier r /\ hc IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r (ring_mul r ha hc) x =
            ring_mul r hc (ring_mul r ha x)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub rp ffb feb carb pl fin fam inj sw" THEN
  USE_THEN "fe" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th) in
    LABEL_TAC "fk" (el 0 ths) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    LABEL_TAC "wc" (el 0 ths) THEN LABEL_TAC "rc" (el 3 ths) THEN
    LABEL_TAC "mul" (el 8 ths)) THEN
  USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    LABEL_TAC "hv" (CONJUNCT2(CONJUNCT2
     (MATCH_MP REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))))) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS
               (CONJ fe (CONJ vs rp))) in
    LABEL_TAC "s1" (el 1 ths) THEN LABEL_TAC "sker" (el 3 ths)))) THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
   (LABEL_TAC "hc") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i:N. i IN u ==> (al:N->A) i IN ring_carrier k) /\
    (!i. i IN u ==> (xf:N->B) i IN w) /\
    (!i. i IN u ==> ~((r:B->C) (xf i) = ring_0 fb))`
   (CONJUNCTS_THEN2 (LABEL_TAC "famk")
     (CONJUNCTS_THEN2 (LABEL_TAC "famw") (LABEL_TAC "famr"))) THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "fam" (fun f ->
      REWRITE_TAC[MATCH_MP f th]));
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(LABEL_TAC "alv") THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `u:N->bool`; `al:N->A`; `xf:N->B`]
     REGULAR_PROLONGATION_RING_SUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:N` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "alv" MATCH_MP_TAC; USE_THEN "famw" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]] THEN
  X_GEN_TAC `i1:N` THEN DISCH_THEN(LABEL_TAC "i1u") THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_THEN(LABEL_TAC "nv") THEN
  MP_TAC(BETA_RULE(ISPECL [`\i:N. (abv:A->real) (al i)`; `u:N->bool`]
    REAL_FINITE_ARGMAX)) THEN
  ANTS_TAC THENL
   [USE_THEN "fin" (fun th -> REWRITE_TAC[th; GSYM MEMBER_NOT_EMPTY]) THEN
    EXISTS_TAC `i1:N` THEN USE_THEN "i1u" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:N`
   (CONJUNCTS_THEN2 (LABEL_TAC "i0u") (LABEL_TAC "max"))) THEN
  SUBGOAL_THEN `(al:N->A) i1 IN ring_carrier k /\ al i0 IN ring_carrier k`
   (CONJUNCTS_THEN2 (LABEL_TAC "a1k") (LABEL_TAC "a0k")) THENL
   [CONJ_TAC THEN USE_THEN "famk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (abv:A->real) (al (i0:N))` (LABEL_TAC "g0") THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `(abv:A->real) (al (i1:N))` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_NOT_LE] THEN
      USE_THEN "a1k" (fun ak -> USE_THEN "ub" (fun ub ->
        REWRITE_TAC[GSYM(MATCH_MP ub ak)])) THEN
      USE_THEN "nv" ACCEPT_TAC;
      USE_THEN "max" MATCH_MP_TAC THEN USE_THEN "i1u" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((al:N->A) i0 = ring_0 k)` (LABEL_TAC "a0n") THENL
   [DISCH_THEN(fun th -> REMOVE_THEN "g0" MP_TAC THEN REWRITE_TAC[th]) THEN
    USE_THEN "av" (fun th -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th]) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c0 = ring_inv k ((al:N->A) i0)` THEN
  SUBGOAL_THEN `(c0:A) IN ring_carrier k` (LABEL_TAC "c0k") THENL
   [EXPAND_TAC "c0" THEN MATCH_MP_TAC RING_INV THEN
    USE_THEN "a0k" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) c0 = inv(abv ((al:N->A) i0))`
   (LABEL_TAC "c0a") THENL
   [EXPAND_TAC "c0" THEN MATCH_MP_TAC ABSOLUTE_VALUE_INV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (abv:A->real) c0 /\ abv c0 < &1`
   (CONJUNCTS_THEN2 (LABEL_TAC "c0p") (LABEL_TAC "c0l")) THENL
   [USE_THEN "c0a" SUBST1_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN USE_THEN "g0" MP_TAC THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LT_1 THEN USE_THEN "g0" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c0:A = ring_0 k)` (LABEL_TAC "c0n") THENL
   [DISCH_THEN(fun th -> REMOVE_THEN "c0p" MP_TAC THEN REWRITE_TAC[th]) THEN
    USE_THEN "av" (fun th ->
      REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th; REAL_LT_REFL]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `c0:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  USE_THEN "c0l" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0v") (LABEL_TAC "c0i")) THEN
  SUBGOAL_THEN `(s:A->C) c0 = ring_0 fb` (LABEL_TAC "sc0") THENL
   [USE_THEN "c0v" (fun cv -> USE_THEN "sker" (fun sk ->
      REWRITE_TAC[MATCH_MP sk cv])) THEN
    DISJ2_TAC THEN USE_THEN "c0i" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:N. i IN u ==> ring_mul k ((al:N->A) i) c0 IN v`
   (LABEL_TAC "bev") THENL
   [X_GEN_TAC `i:N` THEN DISCH_THEN(LABEL_TAC "iu") THEN
    SUBGOAL_THEN `(al:N->A) i IN ring_carrier k` (LABEL_TAC "aik") THENL
     [USE_THEN "famk" MATCH_MP_TAC THEN USE_THEN "iu" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k ((al:N->A) i) c0 IN ring_carrier k`
     (LABEL_TAC "mk") THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "mk" (fun mk -> USE_THEN "ub" (fun ub ->
      REWRITE_TAC[MATCH_MP ub mk])) THEN
    USE_THEN "av" (fun av -> USE_THEN "aik" (fun ak ->
      USE_THEN "c0k" (fun ck -> REWRITE_TAC
       [MATCH_MP ABSOLUTE_VALUE_MUL (CONJ av (CONJ ak ck))]))) THEN
    USE_THEN "c0a" SUBST1_TAC THEN REWRITE_TAC[GSYM real_div] THEN
    MP_TAC(ISPECL [`(abv:A->real) (al (i:N))`; `&1:real`;
                   `(abv:A->real) (al (i0:N))`] REAL_LE_LDIV_EQ) THEN
    ANTS_TAC THENL
     [USE_THEN "g0" MP_TAC THEN REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID] THEN USE_THEN "max" MATCH_MP_TAC THEN
    USE_THEN "iu" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k ((al:N->A) i0) c0 = ring_1 k`
   (LABEL_TAC "b01") THENL
   [EXPAND_TAC "c0" THEN MATCH_MP_TAC FIELD_MUL_RINV THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l u (\i:N. ring_mul l ((h:A->B) (ring_mul k (al i) c0)) (xf i)) =
    ring_mul l (h c0) (ring_sum l u (\i. ring_mul l (h (al i)) (xf i)))`
   (LABEL_TAC "e1") THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum l u
       (\i:N. ring_mul l ((h:A->B) c0) (ring_mul l (h (al i)) (xf i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:N` THEN
      DISCH_THEN(LABEL_TAC "iu") THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(al:N->A) i IN ring_carrier k` (LABEL_TAC "aik") THENL
       [USE_THEN "famk" MATCH_MP_TAC THEN USE_THEN "iu" ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "hom" (fun hm -> USE_THEN "aik" (fun ak ->
        USE_THEN "c0k" (fun ck -> REWRITE_TAC
         [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hm) (CONJ ak ck)]))) THEN
      MATCH_MP_TAC lemma THEN REPEAT CONJ_TAC THENL
       [USE_THEN "hc" MATCH_MP_TAC THEN USE_THEN "aik" ACCEPT_TAC;
        USE_THEN "hc" MATCH_MP_TAC THEN USE_THEN "c0k" ACCEPT_TAC;
        USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "famw" MATCH_MP_TAC THEN
        USE_THEN "iu" ACCEPT_TAC];
      MP_TAC(BETA_RULE(ISPECL
       [`l:B ring`; `\i:N. ring_mul l ((h:A->B) (al i)) (xf i)`;
        `(h:A->B) c0`; `u:N->bool`] RING_SUM_LMUL)) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "hc" MATCH_MP_TAC THEN USE_THEN "c0k" ACCEPT_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "fin" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:N` THEN DISCH_THEN(LABEL_TAC "iu") THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [USE_THEN "hc" MATCH_MP_TAC THEN USE_THEN "famk" MATCH_MP_TAC THEN
        USE_THEN "iu" ACCEPT_TAC;
        USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "famw" MATCH_MP_TAC THEN
        USE_THEN "iu" ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c0 IN w /\ (r:B->C) (h c0) = s c0`
   (CONJUNCTS_THEN2 (LABEL_TAC "hcw") (LABEL_TAC "hcr")) THENL
   [USE_THEN "hv" MATCH_MP_TAC THEN USE_THEN "c0v" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `y:C->bool`; `u:N->bool`;
    `\i:N. ring_mul k ((al:N->A) i) c0`; `xf:N->B`]
   REGULAR_PROLONGATION_RESIDUE_SUM_ZERO)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:N` THEN DISCH_THEN(LABEL_TAC "iu") THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "bev" MATCH_MP_TAC; USE_THEN "famw" MATCH_MP_TAC;
        USE_THEN "famr" MATCH_MP_TAC] THEN
      USE_THEN "iu" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "mul" (fun th -> MP_TAC(SPECL
     [`(h:A->B) c0`;
      `ring_sum l u (\i:N. ring_mul l ((h:A->B) (al i)) (xf i))`] th)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "hcr" SUBST1_TAC THEN USE_THEN "sc0" SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN USE_THEN "rc" MATCH_MP_TAC THEN
    USE_THEN "sw" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "i0u" (fun iu -> MP_TAC(MATCH_MP th iu))) THEN
  USE_THEN "b01" SUBST1_TAC THEN USE_THEN "s1" SUBST1_TAC THEN
  USE_THEN "ffb" (fun th -> REWRITE_TAC[MATCH_MP FIELD_NONTRIVIAL th]));;

(* ========================================================================= *)
(* Polar parts in a field.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (1/x)^n x^(n - i) = (1/x)^i for i <= n.                                   *)
(* ------------------------------------------------------------------------- *)

let FIELD_POW_INV_CANCEL = prove
 (`!(r:C ring) x i n.
        field r /\ x IN ring_carrier r /\ ~(x = ring_0 r) /\ i <= n
        ==> ring_mul r (ring_pow r (ring_inv r x) n) (ring_pow r x (n - i)) =
            ring_pow r (ring_inv r x) i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv r (x:C) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (ring_inv r (x:C)) n =
    ring_mul r (ring_pow r (ring_inv r x) i)
               (ring_pow r (ring_inv r x) (n - i))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r (ring_inv r (x:C)) (n - i)) (ring_pow r x (n - i)) =
    ring_1 r`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; FIELD_MUL_LINV; RING_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* From x^n e = rg0 x^n + the sum of the a i x^(n - i) (1 <= i <= n) to      *)
(* e = rg0 + the sum of the a i / x^i.                                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_POLAR_PART_INV = prove
 (`!(r:C ring) x n a e rg0.
        field r /\ x IN ring_carrier r /\ ~(x = ring_0 r) /\
        e IN ring_carrier r /\ rg0 IN ring_carrier r /\
        (!i. 1 <= i /\ i <= n ==> a i IN ring_carrier r) /\
        ring_mul r (ring_pow r x n) e =
        ring_add r (ring_mul r rg0 (ring_pow r x n))
          (ring_sum r (1..n) (\i. ring_mul r (a i) (ring_pow r x (n - i))))
        ==> e = ring_add r rg0
                 (ring_sum r (1..n)
                   (\i. ring_mul r (a i) (ring_pow r (ring_inv r x) i)))`,
  let lemma1 = prove
   (`!(r:C ring) e rg0 uu xx sm.
        e IN ring_carrier r /\ rg0 IN ring_carrier r /\
        uu IN ring_carrier r /\ xx IN ring_carrier r /\
        sm IN ring_carrier r /\
        ring_mul r uu xx = ring_1 r /\
        ring_mul r xx e = ring_add r (ring_mul r rg0 xx) sm
        ==> e = ring_add r rg0 (ring_mul r uu sm)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma2 = prove
   (`!(r:C ring) ai uu xx.
        ai IN ring_carrier r /\ uu IN ring_carrier r /\ xx IN ring_carrier r
        ==> ring_mul r ai (ring_mul r uu xx) =
            ring_mul r uu (ring_mul r ai xx)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "fr xc xn ec gc ac eq" THEN
  SUBGOAL_THEN `ring_inv r (x:C) IN ring_carrier r` (LABEL_TAC "ic") THENL
   [MATCH_MP_TAC RING_INV THEN USE_THEN "xc" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r (ring_inv r (x:C)) n) (ring_pow r x n) = ring_1 r`
   (LABEL_TAC "ux") THENL
   [USE_THEN "ic" (fun ic -> USE_THEN "xc" (fun xc ->
      REWRITE_TAC[GSYM(MATCH_MP RING_MUL_POW (CONJ ic xc))])) THEN
    USE_THEN "fr" (fun fr -> USE_THEN "xc" (fun xc -> USE_THEN "xn" (fun xn ->
      REWRITE_TAC[MATCH_MP FIELD_MUL_LINV (CONJ fr (CONJ xc xn));
                  RING_POW_ONE])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r (1..n)
      (\i. ring_mul r ((a:num->C) i) (ring_pow r (ring_inv r x) i)) =
    ring_mul r (ring_pow r (ring_inv r x) n)
      (ring_sum r (1..n) (\i. ring_mul r (a i) (ring_pow r x (n - i))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum r (1..n)
        (\i. ring_mul r (ring_pow r (ring_inv r (x:C)) n)
               (ring_mul r ((a:num->C) i) (ring_pow r x (n - i))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN DISCH_THEN(LABEL_TAC "ii") THEN
      MP_TAC(ISPECL [`r:C ring`; `x:C`; `i:num`; `n:num`]
        FIELD_POW_INV_CANCEL) THEN
      ANTS_TAC THENL
       [USE_THEN "ii" (fun th -> REWRITE_TAC[th]) THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC lemma2 THEN REPEAT CONJ_TAC THENL
       [USE_THEN "ac" MATCH_MP_TAC THEN USE_THEN "ii" ACCEPT_TAC;
        MATCH_MP_TAC RING_POW THEN USE_THEN "ic" ACCEPT_TAC;
        MATCH_MP_TAC RING_POW THEN USE_THEN "xc" ACCEPT_TAC];
      MP_TAC(BETA_RULE(ISPECL
       [`r:C ring`;
        `\i:num. ring_mul r ((a:num->C) i) (ring_pow r (x:C) (n - i))`;
        `ring_pow r (ring_inv r (x:C)) n`; `1..n`] RING_SUM_LMUL)) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW THEN USE_THEN "ic" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ii") THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [USE_THEN "ac" MATCH_MP_TAC THEN USE_THEN "ii" ACCEPT_TAC;
        MATCH_MP_TAC RING_POW THEN USE_THEN "xc" ACCEPT_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma1 THEN EXISTS_TAC `ring_pow r (x:C) n` THEN
  REWRITE_TAC[RING_SUM] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "ec" ACCEPT_TAC;
    USE_THEN "gc" ACCEPT_TAC;
    MATCH_MP_TAC RING_POW THEN USE_THEN "ic" ACCEPT_TAC;
    MATCH_MP_TAC RING_POW THEN USE_THEN "xc" ACCEPT_TAC;
    USE_THEN "ux" ACCEPT_TAC;
    USE_THEN "eq" ACCEPT_TAC]);;

(* ========================================================================= *)
(* THE POLAR PART ON ONE FIBRE.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The quotient step. Let f = 1 + c eps (eps integral, c a nonzero non-unit  *)
(* of v) and let nf, df be integral with the residue u^n, u = r z not 0,     *)
(* such that f df / nf has no zero or pole on the fibre of y. Then           *)
(*    c df eps = c al0 x0 + (nf - df)                                        *)
(* with al0 in k and x0 integral of residue g0 u^n, g0 regular at y and not  *)
(* 0. (x0 = nf and al0 = 0 if f df = nf; otherwise f df / nf - 1 is scaled   *)
(* to an integral w2 with residue not 0, which is regular at y by the        *)
(* degree law of the chart, and x0 = w2 nf.)                                 *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_UNIT_QUOTIENT = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm y z n nf df c eps f.
        field_extension (k,l) h /\ valuation_subring k v /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        field fb /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        z IN w /\ ~(r z = ring_0 fb) /\
        nf IN w /\ df IN w /\
        r nf = ring_pow fb (r z) n /\ r df = ring_pow fb (r z) n /\
        c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
        eps IN w /\
        f = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
        (!P. P IN dom /\ pm P = y
             ==> curve_ord l P f + curve_ord l P df = curve_ord l P nf)
        ==> ?al0 x0 g0.
                al0 IN ring_carrier k /\ x0 IN w /\ g0 IN y /\
                ~(g0 = ring_0 fb) /\
                r x0 = ring_mul fb g0 (ring_pow fb (r z) n) /\
                ring_mul l (h c) (ring_mul l df eps) =
                ring_add l (ring_mul l (h c) (ring_mul l (h al0) x0))
                           (ring_sub l nf df)`,
  let lemma_i1 = prove
   (`!(r:B ring) fx dx nx ix.
        fx IN ring_carrier r /\ dx IN ring_carrier r /\
        nx IN ring_carrier r /\ ix IN ring_carrier r /\
        ring_mul r nx ix = ring_1 r
        ==> ring_mul r (ring_mul r fx (ring_mul r dx ix)) nx =
            ring_mul r fx dx`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma_c1 = prove
   (`!(r:B ring) hx ex dx nx ix fx.
        hx IN ring_carrier r /\ ex IN ring_carrier r /\
        dx IN ring_carrier r /\ nx IN ring_carrier r /\
        ix IN ring_carrier r /\ fx IN ring_carrier r /\
        fx = ring_add r (ring_1 r) (ring_mul r hx ex) /\
        ring_mul r nx ix = ring_1 r /\
        ring_mul r fx (ring_mul r dx ix) = ring_1 r
        ==> ring_mul r hx (ring_mul r dx ex) =
            ring_add r (ring_mul r hx (ring_mul r (ring_0 r) nx))
                       (ring_sub r nx dx)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma_c2 = prove
   (`!(r:B ring) hx ex dx nx ix fx ha hq.
        hx IN ring_carrier r /\ ex IN ring_carrier r /\
        dx IN ring_carrier r /\ nx IN ring_carrier r /\
        ix IN ring_carrier r /\ fx IN ring_carrier r /\
        ha IN ring_carrier r /\ hq IN ring_carrier r /\
        fx = ring_add r (ring_1 r) (ring_mul r hx ex) /\
        ring_mul r nx ix = ring_1 r /\
        ring_mul r hx (ring_mul r ha hq) = ring_1 r
        ==> ring_mul r hx (ring_mul r dx ex) =
            ring_add r
             (ring_mul r hx (ring_mul r ha
               (ring_mul r
                 (ring_mul r hq
                   (ring_sub r (ring_mul r fx (ring_mul r dx ix)) (ring_1 r)))
                 nx)))
             (ring_sub r nx dx)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma_k = prove
   (`!(r:A ring) a b q.
        a IN ring_carrier r /\ b IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_mul r a (ring_mul r b q) = ring_mul r b (ring_mul r q a)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fe vs ch hpd ffb pl ny zw zn nw dw rn rd cv cn ci ew fdef ord" THEN
  USE_THEN "ch" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "rp" (el 0 ths) THEN LABEL_TAC "dpl" (el 1 ths)) THEN
  USE_THEN "fe" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th) in
    LABEL_TAC "fk" (el 0 ths) THEN LABEL_TAC "fl" (el 1 ths) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    LABEL_TAC "wc" (el 0 ths) THEN LABEL_TAC "w1" (el 2 ths) THEN
    LABEL_TAC "rc" (el 3 ths) THEN LABEL_TAC "r0" (el 4 ths) THEN
    LABEL_TAC "r1" (el 5 ths) THEN LABEL_TAC "add" (el 6 ths) THEN
    LABEL_TAC "sub" (el 7 ths) THEN LABEL_TAC "mul" (el 8 ths)) THEN
  USE_THEN "rp" (fun rp -> LABEL_TAC "rker"
    (el 4 (CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] rp)))) THEN
  USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    LABEL_TAC "hv" (CONJUNCT2(CONJUNCT2
     (MATCH_MP REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))))) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS
               (CONJ fe (CONJ vs rp))) in
    LABEL_TAC "vk" (el 0 ths) THEN LABEL_TAC "sker" (el 3 ths)))) THEN
  USE_THEN "ffb" (fun th ->
    LABEL_TAC "one" (MATCH_MP FIELD_NONTRIVIAL th)) THEN
  SUBGOAL_THEN `!x:B. ~((r:B->C) x = ring_0 fb) ==> ~(x = ring_0 l)`
   (LABEL_TAC "nz") THENL
   [GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "r0" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` (LABEL_TAC "ck") THENL
   [USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP vk cv))));
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN w /\ (r:B->C) (h c) = ring_0 fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "hcw") (LABEL_TAC "hcr")) THENL
   [USE_THEN "cv" (fun cv -> USE_THEN "hv" (fun hv ->
      REWRITE_TAC[MATCH_MP hv cv])) THEN
    USE_THEN "cv" (fun cv -> USE_THEN "sker" (fun sk ->
      REWRITE_TAC[MATCH_MP sk cv])) THEN
    DISJ2_TAC THEN USE_THEN "ci" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) c) eps IN w /\
    (r:B->C) (ring_mul l (h c) eps) = ring_0 fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "hew") (LABEL_TAC "her")) THENL
   [USE_THEN "mul" (fun th -> MP_TAC(SPECL [`(h:A->B) c`; `eps:B`] th)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
    USE_THEN "hcr" SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    USE_THEN "rc" MATCH_MP_TAC THEN USE_THEN "ew" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B) IN w /\ (r:B->C) f = ring_1 fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "fw") (LABEL_TAC "fr")) THENL
   [USE_THEN "fdef" SUBST1_TAC THEN
    USE_THEN "add" (fun th -> MP_TAC(SPECL
     [`ring_1 l:B`; `ring_mul l ((h:A->B) c) eps`] th)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
    USE_THEN "r1" SUBST1_TAC THEN USE_THEN "her" SUBST1_TAC THEN
    MATCH_MP_TAC RING_ADD_RZERO THEN REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_pow fb ((r:B->C) z) n = ring_0 fb)`
   (LABEL_TAC "un") THENL
   [MP_TAC(ISPECL [`fb:C ring`; `(r:B->C) z`; `n:num`] FIELD_POW_EQ_0) THEN
    ANTS_TAC THENL
     [USE_THEN "ffb" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "rc" MATCH_MP_TAC THEN USE_THEN "zw" ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "zn" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC `ni = ring_inv l (nf:B)` THEN POP_ASSUM(LABEL_TAC "nidef") THEN
  SUBGOAL_THEN `~(nf:B = ring_0 l) /\ (ni:B) IN w`
   (CONJUNCTS_THEN2 (LABEL_TAC "nn0") (LABEL_TAC "niw")) THENL
   [USE_THEN "nidef" (SUBST1_TAC o SYM) THEN
    USE_THEN "nw" (fun nw -> USE_THEN "rker" (fun rk ->
      MP_TAC(MATCH_MP rk nw))) THEN
    USE_THEN "rn" SUBST1_TAC THEN
    USE_THEN "un" (fun th -> REWRITE_TAC[th; DE_MORGAN_THM]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ (eps:B) IN ring_carrier l /\
    (df:B) IN ring_carrier l /\ (nf:B) IN ring_carrier l /\
    (ni:B) IN ring_carrier l /\ (f:B) IN ring_carrier l`
   (CONJUNCTS_THEN2 (LABEL_TAC "hcc") (CONJUNCTS_THEN2 (LABEL_TAC "ec")
     (CONJUNCTS_THEN2 (LABEL_TAC "dc") (CONJUNCTS_THEN2 (LABEL_TAC "nc")
       (CONJUNCTS_THEN2 (LABEL_TAC "nic") (LABEL_TAC "fc")))))) THENL
   [REPEAT CONJ_TAC THEN USE_THEN "wc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (nf:B) ni = ring_1 l` (LABEL_TAC "nni") THENL
   [USE_THEN "nidef" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (df:B) ni IN w /\ (r:B->C) (ring_mul l df ni) = ring_1 fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "dnw") (LABEL_TAC "dnr")) THENL
   [USE_THEN "mul" (fun th -> MP_TAC(SPECL [`df:B`; `ni:B`] th)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
    USE_THEN "rd" SUBST1_TAC THEN USE_THEN "rn" (SUBST1_TAC o SYM) THEN
    USE_THEN "mul" (fun th -> MP_TAC(SPECL [`nf:B`; `ni:B`] th)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    USE_THEN "nni" SUBST1_TAC THEN USE_THEN "r1" ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `wf = ring_mul l (f:B) (ring_mul l df ni)` THEN
  POP_ASSUM(LABEL_TAC "wfdef") THEN
  SUBGOAL_THEN `(wf:B) IN w /\ (r:B->C) wf = ring_1 fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "wfw") (LABEL_TAC "wfr")) THENL
   [USE_THEN "wfdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "mul" (fun th -> MP_TAC(SPECL
     [`f:B`; `ring_mul l (df:B) ni`] th)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
    USE_THEN "fr" SUBST1_TAC THEN USE_THEN "dnr" SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_LID THEN REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(wf:B) IN ring_carrier l` (LABEL_TAC "wfc") THENL
   [USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "wfw" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l (wf:B) nf = ring_mul l f df` (LABEL_TAC "i1") THENL
   [USE_THEN "wfdef" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC lemma_i1 THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool. P IN dom /\ (pm:(B->bool)->(C->bool)) P = y
                ==> ring_sub l wf (ring_1 l) IN P`
   (LABEL_TAC "wreg") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pf") THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` (LABEL_TAC "plp") THENL
     [USE_THEN "dpl" MATCH_MP_TAC THEN
      USE_THEN "pf" (ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l (P:B->bool) wf = &0` (LABEL_TAC "ow") THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                     `wf:B`; `nf:B`] CURVE_ORD_MUL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "plp" ACCEPT_TAC;
          USE_THEN "wfc" ACCEPT_TAC;
          USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "wfr" SUBST1_TAC THEN
          USE_THEN "one" ACCEPT_TAC;
          USE_THEN "nc" ACCEPT_TAC;
          USE_THEN "nn0" ACCEPT_TAC];
        ALL_TAC] THEN
      USE_THEN "i1" SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                     `f:B`; `df:B`] CURVE_ORD_MUL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "plp" ACCEPT_TAC;
          USE_THEN "fc" ACCEPT_TAC;
          USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "fr" SUBST1_TAC THEN
          USE_THEN "one" ACCEPT_TAC;
          USE_THEN "dc" ACCEPT_TAC;
          USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "rd" SUBST1_TAC THEN
          USE_THEN "un" ACCEPT_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "pf" (fun pf -> USE_THEN "ord" (fun od ->
        SUBST1_TAC(MATCH_MP od pf))) THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "plp" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
      LABEL_TAC "psub" (el 2 ths) THEN LABEL_TAC "p1" (el 5 ths)) THEN
    MATCH_MP_TAC IN_SUBRING_SUB THEN
    CONJ_TAC THENL [USE_THEN "psub" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "p1" ACCEPT_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `wf:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "ow" SUBST1_TAC THEN REWRITE_TAC[INT_LE_REFL] THEN
    CONJ_TAC THENL [USE_THEN "plp" ACCEPT_TAC; USE_THEN "wfc" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 fb IN (y:C->bool)` (LABEL_TAC "y1") THENL
   [USE_THEN "pl" (fun th ->
      ACCEPT_TAC(el 5 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))));
    ALL_TAC] THEN
  ASM_CASES_TAC `wf:B = ring_1 l` THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `nf:B`; `ring_1 fb:C`] THEN
    REWRITE_TAC[RING_0] THEN
    USE_THEN "nw" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "one" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "y1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hom" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    CONJ_TAC THENL
     [USE_THEN "rn" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_LID THEN MATCH_MP_TAC RING_POW THEN
      USE_THEN "rc" MATCH_MP_TAC THEN USE_THEN "zw" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (f:B) (ring_mul l df ni) = ring_1 l`
     (LABEL_TAC "w1eq") THENL
     [USE_THEN "wfdef" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) c`; `eps:B`; `df:B`; `nf:B`;
                   `ni:B`; `f:B`] lemma_c1) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (wf:B) (ring_1 l) IN w /\
    ~(ring_sub l wf (ring_1 l) = ring_0 l)`
   (CONJUNCTS_THEN2 (LABEL_TAC "wmw") (LABEL_TAC "wmn")) THENL
   [CONJ_TAC THENL
     [USE_THEN "sub" (fun th -> MP_TAC(SPECL [`wf:B`; `ring_1 l:B`] th)) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      MP_TAC(ISPECL [`l:B ring`; `wf:B`; `ring_1 l:B`] RING_SUB_EQ_0) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[RING_1] THEN USE_THEN "wfc" ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (wf:B) (ring_1 l) IN ring_carrier l`
   (LABEL_TAC "wmc") THENL
   [USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "wmw" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `ring_sub l (wf:B) (ring_1 l)`]
   REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` (CONJUNCTS_THEN2 (LABEL_TAC "c1k")
   (CONJUNCTS_THEN2 (LABEL_TAC "c1n")
     (CONJUNCTS_THEN2 (LABEL_TAC "w2w") (LABEL_TAC "w2r"))))) THEN
  ABBREV_TAC `w2 = ring_mul l ((h:A->B) c1) (ring_sub l wf (ring_1 l))` THEN
  POP_ASSUM(LABEL_TAC "w2def") THEN
  SUBGOAL_THEN `(r:B->C) w2 IN y` (LABEL_TAC "g0y") THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `(r:B->C) w2`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "pl" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "rc" MATCH_MP_TAC THEN USE_THEN "w2w" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `w2:B`;
      `y:C->bool`] COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "ch" ACCEPT_TAC; USE_THEN "hpd" ACCEPT_TAC;
      USE_THEN "w2w" ACCEPT_TAC; USE_THEN "w2r" ACCEPT_TAC;
      USE_THEN "pl" ACCEPT_TAC; USE_THEN "ny" ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pf") THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` (LABEL_TAC "plp") THENL
     [USE_THEN "dpl" MATCH_MP_TAC THEN
      USE_THEN "pf" (ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    USE_THEN "w2def" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c1:A`;
                   `ring_sub l (wf:B) (ring_1 l)`] CURVE_ORD_SMUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `ring_sub l (wf:B) (ring_1 l)`] CURVE_PLACE_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "plp" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "wreg" MATCH_MP_TAC THEN USE_THEN "pf" ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `q0 = ring_mul k (c1:A) c` THEN POP_ASSUM(LABEL_TAC "q0def") THEN
  SUBGOAL_THEN `(q0:A) IN ring_carrier k /\ ~(q0 = ring_0 k)`
   (CONJUNCTS_THEN2 (LABEL_TAC "q0k") (LABEL_TAC "q0n")) THENL
   [USE_THEN "q0def" (SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `c1:A`; `c:A`] FIELD_MUL_EQ_0) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "c1n" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cn" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (q0:A) IN ring_carrier k` (LABEL_TAC "iqk") THENL
   [MATCH_MP_TAC RING_INV THEN USE_THEN "q0k" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_inv k q0) IN ring_carrier l /\ h c1 IN ring_carrier l`
   (CONJUNCTS_THEN2 (LABEL_TAC "hac") (LABEL_TAC "hqc")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN
    (CONJ_TAC THENL [USE_THEN "hom" ACCEPT_TAC; ALL_TAC]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l ((h:A->B) c) (ring_mul l (h (ring_inv k q0)) (h c1)) =
    ring_1 l`
   (LABEL_TAC "hinv") THENL
   [USE_THEN "hom" (fun hm -> USE_THEN "iqk" (fun a ->
      USE_THEN "c1k" (fun b -> REWRITE_TAC
       [GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hm) (CONJ a b))]))) THEN
    SUBGOAL_THEN `ring_mul k (ring_inv k (q0:A)) c1 IN ring_carrier k`
     (LABEL_TAC "mk") THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "hom" (fun hm -> USE_THEN "ck" (fun a ->
      USE_THEN "mk" (fun b -> REWRITE_TAC
       [GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hm) (CONJ a b))]))) THEN
    SUBGOAL_THEN
     `ring_mul k (c:A) (ring_mul k (ring_inv k q0) c1) = ring_1 k`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `c:A`; `ring_inv k (q0:A)`; `c1:A`]
        lemma_k) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "q0def" SUBST1_TAC THEN MATCH_MP_TAC FIELD_MUL_LINV THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hom" (fun hm ->
        ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_1 hm))];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_inv k (q0:A)`; `ring_mul l (w2:B) nf`; `(r:B->C) w2`] THEN
  USE_THEN "g0y" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "w2r" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [USE_THEN "iqk" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "mul" (fun th -> MP_TAC(SPECL [`w2:B`; `nf:B`] th)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC) THEN
  USE_THEN "rn" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "w2def" (SUBST1_TAC o SYM) THEN
  USE_THEN "wfdef" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(h:A->B) c`; `eps:B`; `df:B`; `nf:B`; `ni:B`; `f:B`;
    `(h:A->B) (ring_inv k q0)`; `(h:A->B) c1`] lemma_c2) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The orders that occur in the polar part. Let uu have order 1 at the place *)
(* y and let g0 be regular at y and not 0. The functions rx 0 = g0 uu^n and  *)
(* rx i = uu^(n - i) (1 <= i <= n) are not 0 and have pairwise different     *)
(* orders at y.                                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_UNIFORMIZER_POWERS_DISTINCT = prove
 (`!k l (h:A->B) y uu g0 n (rx:num->B).
        curve_place (k,l) h y /\
        uu IN ring_carrier l /\ curve_ord l y uu = &1 /\
        g0 IN y /\ ~(g0 = ring_0 l) /\
        rx 0 = ring_mul l g0 (ring_pow l uu n) /\
        (!i. 1 <= i /\ i <= n ==> rx i = ring_pow l uu (n - i))
        ==> (!i. i IN 0..n ==> ~(rx i = ring_0 l)) /\
            (!i j. i IN 0..n /\ j IN 0..n /\
                   curve_ord l y (rx i) = curve_ord l y (rx j)
                   ==> i = j)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pl uc uo gy gn r0 ri" THEN
  USE_THEN "pl" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "fl" (el 0 ths) THEN
    LABEL_TAC "ysub" (REWRITE_RULE[SUBSET] (el 3 ths))) THEN
  SUBGOAL_THEN `~(uu:B = ring_0 l)` (LABEL_TAC "un") THENL
   [DISCH_THEN(fun th -> USE_THEN "uo" MP_TAC THEN
      REWRITE_TAC[th; CURVE_ORD_0]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:B) IN ring_carrier l` (LABEL_TAC "gc") THENL
   [USE_THEN "ysub" MATCH_MP_TAC THEN USE_THEN "gy" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_pow l (uu:B) m IN ring_carrier l /\
        ~(ring_pow l uu m = ring_0 l) /\
        curve_ord l y (ring_pow l uu m) = &m`
   (LABEL_TAC "pw") THENL
   [X_GEN_TAC `m:num` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN USE_THEN "uc" ACCEPT_TAC;
      MP_TAC(ISPECL [`l:B ring`; `uu:B`; `m:num`] FIELD_POW_EQ_0) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "un" (fun th -> REWRITE_TAC[th]);
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`; `uu:B`;
                     `m:num`] CURVE_ORD_POW) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "uo" SUBST1_TAC THEN REWRITE_TAC[INT_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((rx:num->B) 0 = ring_0 l) /\ &n <= curve_ord l y (rx 0)`
   (CONJUNCTS_THEN2 (LABEL_TAC "x0n") (LABEL_TAC "x0o")) THENL
   [USE_THEN "r0" SUBST1_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `g0:B`; `ring_pow l (uu:B) n`]
        FIELD_MUL_EQ_0) THEN
      ANTS_TAC THENL
       [USE_THEN "fl" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "gc" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "pw" (fun pw -> ACCEPT_TAC(CONJUNCT1(SPEC `n:num` pw)));
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "gn" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pw" (fun pw ->
        ACCEPT_TAC(CONJUNCT1(CONJUNCT2(SPEC `n:num` pw))));
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`; `g0:B`;
                     `ring_pow l (uu:B) n`] CURVE_ORD_MUL) THEN
      ANTS_TAC THENL
       [USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "gc" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "gn" (fun th -> REWRITE_TAC[th]) THEN
        USE_THEN "pw" (fun pw -> REWRITE_TAC[SPEC `n:num` pw]);
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "pw" (fun pw ->
        REWRITE_TAC[CONJUNCT2(CONJUNCT2(SPEC `n:num` pw))]) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `y:B->bool`; `g0:B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; INT_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n
        ==> ~((rx:num->B) i = ring_0 l) /\
            curve_ord l y (rx i) = &n - &i`
   (LABEL_TAC "oi") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ii") THEN
    USE_THEN "ii" (fun ii -> USE_THEN "ri" (fun ri ->
      SUBST1_TAC(MATCH_MP ri ii))) THEN
    USE_THEN "pw" (fun pw -> REWRITE_TAC[SPEC `(n:num) - i` pw]) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_SUB THEN
    USE_THEN "ii" (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    DISCH_THEN(LABEL_TAC "il") THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (LABEL_TAC "i1")
     (ARITH_RULE `i = 0 \/ 1 <= i`) THENL
     [USE_THEN "x0n" ACCEPT_TAC;
      USE_THEN "i1" (fun i1 -> USE_THEN "il" (fun il -> USE_THEN "oi"
       (fun oi -> ACCEPT_TAC(CONJUNCT1(MATCH_MP oi (CONJ i1 il))))))];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "il")
   (CONJUNCTS_THEN2 (LABEL_TAC "jl") MP_TAC)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (LABEL_TAC "i1")
   (ARITH_RULE `i = 0 \/ 1 <= i`) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (LABEL_TAC "j1")
   (ARITH_RULE `j = 0 \/ 1 <= j`) THENL
   [REWRITE_TAC[];
    MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
    USE_THEN "j1" (fun j1 -> USE_THEN "jl" (fun jl -> USE_THEN "oi"
     (fun oi -> SUBST1_TAC(CONJUNCT2(MATCH_MP oi (CONJ j1 jl)))))) THEN
    USE_THEN "x0o" MP_TAC THEN
    USE_THEN "j1" (MP_TAC o REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
    INT_ARITH_TAC;
    MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
    USE_THEN "i1" (fun i1 -> USE_THEN "il" (fun il -> USE_THEN "oi"
     (fun oi -> SUBST1_TAC(CONJUNCT2(MATCH_MP oi (CONJ i1 il)))))) THEN
    USE_THEN "x0o" MP_TAC THEN
    USE_THEN "i1" (MP_TAC o REWRITE_RULE[GSYM INT_OF_NUM_LE]) THEN
    INT_ARITH_TAC;
    USE_THEN "i1" (fun i1 -> USE_THEN "il" (fun il -> USE_THEN "oi"
     (fun oi -> SUBST1_TAC(CONJUNCT2(MATCH_MP oi (CONJ i1 il)))))) THEN
    USE_THEN "j1" (fun j1 -> USE_THEN "jl" (fun jl -> USE_THEN "oi"
     (fun oi -> SUBST1_TAC(CONJUNCT2(MATCH_MP oi (CONJ j1 jl)))))) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The first term of a sum over 0..n.                                        *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_NUMSEG_0_SPLIT = prove
 (`!(r:B ring) (f:num->B) n.
        f 0 IN ring_carrier r
        ==> ring_sum r (0..n) f = ring_add r (f 0) (ring_sum r (1..n) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `f:num->B`; `0`; `n:num`]
    RING_SUM_CLAUSES_LEFT) THEN
  ASM_REWRITE_TAC[LE_0; ADD_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* THE POLAR PART. Let f = 1 + c eps (eps integral, c a nonzero non-unit of  *)
(* v), z integral with a residue u of order 1 at y, and nf, df integral      *)
(* with the residue u^n, such that ord_P f + ord_P df = ord_P nf on the      *)
(* fibre of y and nf - df = the sum over 1 <= i <= n of gam i z^(n - i).     *)
(* Then every gam i / c lies in v, and the residue of eps is a function      *)
(* regular at y plus the sum of the s (gam i / c) / u^i.                     *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_POLAR_PART = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r dom nodes pm y z n nf df
    gam c eps f.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        nf IN w /\ df IN w /\
        r nf = ring_pow fb (r z) n /\ r df = ring_pow fb (r z) n /\
        (!i. 1 <= i /\ i <= n ==> gam i IN ring_carrier k) /\
        ring_sub l nf df =
        ring_sum l (1..n)
          (\i. ring_mul l (h (gam i)) (ring_pow l z (n - i))) /\
        c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
        eps IN w /\
        f = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
        (!P. P IN dom /\ pm P = y
             ==> curve_ord l P f + curve_ord l P df = curve_ord l P nf)
        ==> (!i. 1 <= i /\ i <= n ==> ring_div k (gam i) c IN v) /\
            ?rg. rg IN y /\
                 r eps =
                 ring_add fb rg
                  (ring_sum fb (1..n)
                    (\i. ring_mul fb (s (ring_div k (gam i) c))
                           (ring_pow fb (ring_inv fb (r z)) i)))`,
  let lemma_d = prove
   (`!(r:A ring) a b.
        field r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        ~(b = ring_0 r)
        ==> ring_mul r b (ring_div r a b) = a`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`r:A ring`; `b:A`] FIELD_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv r (b:A) IN ring_carrier r` MP_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv r (b:A)`,`c:A`) THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN RING_TAC)
  and lemma_e = prove
   (`!(r:B ring) hx p q de.
        hx IN ring_carrier r /\ p IN ring_carrier r /\
        q IN ring_carrier r /\ de IN ring_carrier r /\
        ring_mul r hx de =
        ring_add r (ring_mul r hx p) (ring_mul r hx q)
        ==> ring_mul r hx de = ring_mul r hx (ring_add r p q)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fe vs av ub ch hpd ffb feb carb pl ny zw zo nw dw rn rd gk sd cv cn ci \
    ew fdef ord" THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb)` (LABEL_TAC "zn") THENL
   [DISCH_THEN(fun th -> USE_THEN "zo" MP_TAC THEN
      REWRITE_TAC[th; CURVE_ORD_0]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `y:C->bool`; `z:B`; `n:num`; `nf:B`; `df:B`;
    `c:A`; `eps:B`; `f:B`] COMPONENT_CHART_FIBRE_UNIT_QUOTIENT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al0:A` (X_CHOOSE_THEN `x0:B`
   (X_CHOOSE_THEN `g0:C` (CONJUNCTS_THEN2 (LABEL_TAC "a0k")
     (CONJUNCTS_THEN2 (LABEL_TAC "x0w") (CONJUNCTS_THEN2 (LABEL_TAC "g0y")
       (CONJUNCTS_THEN2 (LABEL_TAC "g0n") (CONJUNCTS_THEN2 (LABEL_TAC "rx0")
         (LABEL_TAC "e0"))))))))) THEN
  USE_THEN "ch" (fun th ->
    LABEL_TAC "rp" (el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th)))) THEN
  USE_THEN "fe" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th) in
    LABEL_TAC "fk" (el 0 ths) THEN LABEL_TAC "fl" (el 1 ths) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    LABEL_TAC "wc" (el 0 ths) THEN LABEL_TAC "rc" (el 3 ths) THEN
    LABEL_TAC "mul" (el 8 ths) THEN LABEL_TAC "pow" (el 9 ths)) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    LABEL_TAC "vk" (el 0 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_RESIDUE_FACTS (CONJ fe (CONJ vs rp)))))))) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` (LABEL_TAC "ck") THENL
   [USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP vk cv))));
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
   (CONJUNCTS_THEN2 (LABEL_TAC "hcc") (LABEL_TAC "hcn")) THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMAGE_NONZERO THEN
    EXISTS_TAC `k:A ring` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
   (LABEL_TAC "hc") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:B) IN ring_carrier l /\ (df:B) IN ring_carrier l /\
    (eps:B) IN ring_carrier l /\ (x0:B) IN ring_carrier l /\
    (h:A->B) al0 IN ring_carrier l`
   (CONJUNCTS_THEN2 (LABEL_TAC "zc") (CONJUNCTS_THEN2 (LABEL_TAC "dc")
     (CONJUNCTS_THEN2 (LABEL_TAC "ec") (CONJUNCTS_THEN2 (LABEL_TAC "x0c")
       (LABEL_TAC "ha0c"))))) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "zw" ACCEPT_TAC;
      USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "dw" ACCEPT_TAC;
      USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "ew" ACCEPT_TAC;
      USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "x0w" ACCEPT_TAC;
      USE_THEN "hc" MATCH_MP_TAC THEN USE_THEN "a0k" ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `tsum = ring_sum l (1..n)
      (\i. ring_mul l ((h:A->B) (ring_div k (gam i) c))
                      (ring_pow l z (n - i)))` THEN
  POP_ASSUM(LABEL_TAC "tdef") THEN
  SUBGOAL_THEN `(tsum:B) IN ring_carrier l` (LABEL_TAC "tc") THENL
   [USE_THEN "tdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (nf:B) df = ring_mul l ((h:A->B) c) tsum`
   (LABEL_TAC "sd2") THENL
   [USE_THEN "sd" SUBST1_TAC THEN USE_THEN "tdef" (SUBST1_TAC o SYM) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`;
      `\i:num. ring_mul l ((h:A->B) (ring_div k (gam i) c))
                          (ring_pow l z (n - i))`;
      `(h:A->B) c`; `1..n`] RING_SUM_LMUL)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      CONJ_TAC THENL [USE_THEN "hcc" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ii") THEN
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
       [USE_THEN "hc" MATCH_MP_TAC THEN MATCH_MP_TAC RING_DIV THEN
        CONJ_TAC THENL
         [USE_THEN "gk" MATCH_MP_TAC THEN USE_THEN "ii" ACCEPT_TAC;
          USE_THEN "ck" ACCEPT_TAC];
        MATCH_MP_TAC RING_POW THEN USE_THEN "zc" ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_THEN(LABEL_TAC "ii") THEN
    SUBGOAL_THEN `(gam:num->A) i IN ring_carrier k` (LABEL_TAC "gik") THENL
     [USE_THEN "gk" MATCH_MP_TAC THEN USE_THEN "ii" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_div k ((gam:num->A) i) c IN ring_carrier k`
     (LABEL_TAC "dik") THENL
     [MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) c) (h (ring_div k (gam (i:num)) c)) = h (gam i)`
     (LABEL_TAC "hh") THENL
     [USE_THEN "hom" (fun hm -> USE_THEN "ck" (fun a ->
        USE_THEN "dik" (fun b -> REWRITE_TAC
         [GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hm)
                        (CONJ a b))]))) THEN
      AP_TERM_TAC THEN MATCH_MP_TAC lemma_d THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `(h:A->B) c`; `(h:A->B) (ring_div k (gam (i:num)) c)`;
      `ring_pow l (z:B) (n - i)`] RING_MUL_ASSOC) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "hcc" ACCEPT_TAC;
        USE_THEN "hc" MATCH_MP_TAC THEN USE_THEN "dik" ACCEPT_TAC;
        MATCH_MP_TAC RING_POW THEN USE_THEN "zc" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "hh" SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (df:B) eps = ring_add l (ring_mul l ((h:A->B) al0) x0) tsum`
   (LABEL_TAC "deq") THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `(h:A->B) c`; `ring_mul l (df:B) eps`;
      `ring_add l (ring_mul l ((h:A->B) al0) x0) tsum`]
     INTEGRAL_DOMAIN_MUL_LCANCEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "fl" (fun th ->
      REWRITE_TAC[MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN th]) THEN
    USE_THEN "hcc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hcn" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `ring_mul l (df:B) eps IN ring_carrier l /\
      ring_mul l ((h:A->B) al0) x0 IN ring_carrier l`
     (CONJUNCTS_THEN2 (LABEL_TAC "dec") (LABEL_TAC "axc")) THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "dec" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC lemma_e THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "sd2" (SUBST1_TAC o SYM) THEN USE_THEN "e0" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?alf:num->A. alf 0 = al0 /\
                 !i. 1 <= i ==> alf i = ring_div k (gam i) c`
   (X_CHOOSE_THEN `alf:num->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "a0") (LABEL_TAC "ai"))) THENL
   [EXISTS_TAC `\i:num. if i = 0 then (al0:A) else ring_div k (gam i) c` THEN
    REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i = 0)` (fun th -> REWRITE_TAC[th]) THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?xff:num->B. xff 0 = x0 /\
                 !i. 1 <= i ==> xff i = ring_pow l z (n - i)`
   (X_CHOOSE_THEN `xff:num->B`
     (CONJUNCTS_THEN2 (LABEL_TAC "x0e") (LABEL_TAC "xi"))) THENL
   [EXISTS_TAC `\i:num. if i = 0 then (x0:B) else ring_pow l z (n - i)` THEN
    REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i = 0)` (fun th -> REWRITE_TAC[th]) THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l (0..n) (\i. ring_mul l ((h:A->B) (alf i)) (xff i)) =
    ring_mul l df eps`
   (LABEL_TAC "q") THENL
   [USE_THEN "deq" SUBST1_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `\i:num. ring_mul l ((h:A->B) (alf i)) (xff i)`; `n:num`]
     RING_SUM_NUMSEG_0_SPLIT)) THEN
    USE_THEN "a0" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "x0e" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN USE_THEN "tdef" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_THEN(LABEL_TAC "ii") THEN
    USE_THEN "ii" (fun ii -> USE_THEN "ai" (fun ai ->
      REWRITE_TAC[MATCH_MP ai (CONJUNCT1 ii)])) THEN
    USE_THEN "ii" (fun ii -> USE_THEN "xi" (fun xi ->
      REWRITE_TAC[MATCH_MP xi (CONJUNCT1 ii)]));
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) z IN ring_carrier fb` (LABEL_TAC "uc") THENL
   [USE_THEN "rc" MATCH_MP_TAC THEN USE_THEN "zw" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `(r:B->C) z`; `g0:C`; `n:num`;
    `\i:num. (r:B->C) (xff i)`] CURVE_ORD_UNIFORMIZER_POWERS_DISTINCT)) THEN
  ANTS_TAC THENL
   [USE_THEN "pl" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "uc" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "zo" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "g0y" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "g0n" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "x0e" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [USE_THEN "rx0" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ii") THEN
    USE_THEN "ii" (fun ii -> USE_THEN "xi" (fun xi ->
      REWRITE_TAC[MATCH_MP xi (CONJUNCT1 ii)])) THEN
    USE_THEN "zw" (fun zw -> USE_THEN "pow" (fun pw ->
      REWRITE_TAC[MATCH_MP pw zw]));
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rxn") (LABEL_TAC "inj")) THEN
  SUBGOAL_THEN
   `!i. i IN 0..n ==> (alf:num->A) i IN ring_carrier k /\ (xff:num->B) i IN w`
   (LABEL_TAC "axw") THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    DISCH_THEN(LABEL_TAC "il") THEN
    DISJ_CASES_THEN2 SUBST_ALL_TAC (LABEL_TAC "i1")
     (ARITH_RULE `i = 0 \/ 1 <= i`) THENL
     [USE_THEN "a0" SUBST1_TAC THEN USE_THEN "x0e" SUBST1_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "i1" (fun i1 -> USE_THEN "ai" (fun ai ->
        SUBST1_TAC(MATCH_MP ai i1))) THEN
      USE_THEN "i1" (fun i1 -> USE_THEN "xi" (fun xi ->
        SUBST1_TAC(MATCH_MP xi i1))) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN CONJ_TAC THENL
         [USE_THEN "gk" MATCH_MP_TAC THEN CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "ck" ACCEPT_TAC];
        USE_THEN "zw" (fun zw -> USE_THEN "pow" (fun pw ->
          REWRITE_TAC[MATCH_MP pw zw]))]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `y:C->bool`; `0..n`;
    `alf:num->A`; `xff:num->B`]
   REGULAR_PROLONGATION_NO_CANCELLATION_SUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN
    USE_THEN "q" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "iu") THEN
      USE_THEN "iu" (fun iu -> USE_THEN "axw" (fun aw ->
        REWRITE_TAC[MATCH_MP aw iu])) THEN
      USE_THEN "rxn" MATCH_MP_TAC THEN USE_THEN "iu" ACCEPT_TAC;
      USE_THEN "mul" (fun th -> MP_TAC(SPECL [`df:B`; `eps:B`] th)) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
    ALL_TAC] THEN
  USE_THEN "q" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "alv") (LABEL_TAC "rsum")) THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= n ==> ring_div k ((gam:num->A) i) c IN v`
   (LABEL_TAC "p1") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ii") THEN
    USE_THEN "ii" (fun ii -> USE_THEN "ai" (fun ai ->
      SUBST1_TAC(SYM(MATCH_MP ai (CONJUNCT1 ii))))) THEN
    USE_THEN "alv" MATCH_MP_TAC THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    USE_THEN "ii" (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(al0:A) IN v` (LABEL_TAC "a0v") THENL
   [USE_THEN "a0" (SUBST1_TAC o SYM) THEN USE_THEN "alv" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  USE_THEN "pl" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "ysr" (el 2 ths) THEN
    LABEL_TAC "ysub" (REWRITE_RULE[SUBSET] (el 3 ths)) THEN
    LABEL_TAC "ycon" (REWRITE_RULE[I_THM] (el 6 ths))) THEN
  SUBGOAL_THEN `(s:A->C) al0 IN y /\ s al0 IN ring_carrier fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "sy") (LABEL_TAC "sc")) THENL
   [CONJ_TAC THENL
     [USE_THEN "ycon" MATCH_MP_TAC THEN USE_THEN "carb" SUBST1_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "a0v" ACCEPT_TAC;
      USE_THEN "a0v" (fun av -> USE_THEN "vk" (fun vk ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP vk av))))];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C) IN ring_carrier fb` (LABEL_TAC "g0c") THENL
   [USE_THEN "ysub" MATCH_MP_TAC THEN USE_THEN "g0y" ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `ring_mul fb ((s:A->C) al0) g0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`fb:C ring`; `(r:B->C) z`; `n:num`;
    `\i:num. (s:A->C) (ring_div k (gam i) c)`; `(r:B->C) eps`;
    `ring_mul fb ((s:A->C) al0) g0`] FIELD_POLAR_PART_INV)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "ffb" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "uc" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "zn" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [USE_THEN "rc" MATCH_MP_TAC THEN USE_THEN "ew" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ii") THEN
    USE_THEN "ii" (fun ii -> USE_THEN "p1" (fun p1 -> USE_THEN "vk"
     (fun vk -> ACCEPT_TAC(CONJUNCT2(MATCH_MP vk (MATCH_MP p1 ii))))));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fb (ring_pow fb ((r:B->C) z) n) (r eps) =
    ring_sum fb (0..n)
      (\i. ring_mul fb ((s:A->C) (alf i)) (r ((xff:num->B) i)))`
  SUBST1_TAC THENL
   [USE_THEN "rsum" (SUBST1_TAC o SYM) THEN
    USE_THEN "mul" (fun th -> MP_TAC(SPECL [`df:B`; `eps:B`] th)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "rd" SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`fb:C ring`;
    `\i:num. ring_mul fb ((s:A->C) (alf i)) ((r:B->C) (xff i))`; `n:num`]
   RING_SUM_NUMSEG_0_SPLIT)) THEN
  USE_THEN "a0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "x0e" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rx0" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `ring_pow fb ((r:B->C) z) n IN ring_carrier fb`
   (LABEL_TAC "unc") THENL
   [MATCH_MP_TAC RING_POW THEN USE_THEN "uc" ACCEPT_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [USE_THEN "sc" ACCEPT_TAC;
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC RING_MUL_ASSOC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_THEN(LABEL_TAC "ii") THEN
    USE_THEN "ii" (fun ii -> USE_THEN "ai" (fun ai ->
      REWRITE_TAC[MATCH_MP ai (CONJUNCT1 ii)])) THEN
    USE_THEN "ii" (fun ii -> USE_THEN "xi" (fun xi ->
      REWRITE_TAC[MATCH_MP xi (CONJUNCT1 ii)])) THEN
    USE_THEN "zw" (fun zw -> USE_THEN "pow" (fun pw ->
      REWRITE_TAC[MATCH_MP pw zw]))]);;

(* ========================================================================= *)
(* THE TWO CASES: a coordinate of the fibre.                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A sum over 1..n whose terms strictly between 1 and n are 0.               *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_NUMSEG_ENDS = prove
 (`!(r:B ring) (f:num->B) n.
        2 <= n /\ f 1 IN ring_carrier r /\ f n IN ring_carrier r /\
        (!i. 1 < i /\ i < n ==> f i = ring_0 r)
        ==> ring_sum r (1..n) f = ring_add r (f 1) (f n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `f:num->B`; `1`; `n:num`]
    RING_SUM_CLAUSES_LEFT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `f:num->B`; `2`; `n:num`]
    RING_SUM_CLAUSES_RIGHT) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_sum r (2..n-1) (f:num->B) = ring_0 r` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum r (2..n-1) (\i:num. ring_0 r:B)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[RING_SUM_0]];
    MATCH_MP_TAC RING_ADD_LZERO THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A coordinate of the fibre of y: z integral with a residue of order 1 at   *)
(* y, regular on the fibre with values in the maximal ideal of v. For a      *)
(* place Q of the fibre, z - z(Q) is integral with the residue of z, has a   *)
(* simple zero at Q and no other zero or pole on the fibre (COMPONENT_CHART_ *)
(* FIBRE_COORDINATE of FLT/mg_cover_sp.ml, with the orders in one            *)
(* formula).                                                                 *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_COORDINATE_ORD = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm y z Q.
        field_extension (k,l) h /\ valuation_subring k v /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN dom /\ pm P = y
             ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                 (curve_eval (k,l) h P z = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
        Q IN dom /\ pm Q = y
        ==> ring_sub l z (h (curve_eval (k,l) h Q z)) IN w /\
            r (ring_sub l z (h (curve_eval (k,l) h Q z))) = r z /\
            (!P. P IN dom /\ pm P = y
                 ==> curve_ord l P
                       (ring_sub l z (h (curve_eval (k,l) h Q z))) =
                     if P = Q then &1 else &0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe vs ch hpd deg zw zo reg qd qy" THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb)` (LABEL_TAC "zn") THENL
   [DISCH_THEN(fun th -> USE_THEN "zo" MP_TAC THEN
      REWRITE_TAC[th; CURVE_ORD_0]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "reg" (fun rg -> USE_THEN "qd" (fun qd -> USE_THEN "qy" (fun qy ->
    let th = MATCH_MP rg (CONJ qd qy) in
    LABEL_TAC "qv" (CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "qm" (CONJUNCT2(CONJUNCT2 th))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `z:B`; `Q:B->bool`]
   COMPONENT_CHART_FIBRE_COORDINATE) THEN
  USE_THEN "qy" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    GEN_TAC THEN DISCH_THEN(fun th -> USE_THEN "reg" (fun rg ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP rg th))));
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2
   (LABEL_TAC "c2") (CONJUNCTS_THEN2 (LABEL_TAC "c3") (CONJUNCTS_THEN2
     (LABEL_TAC "c4") (LABEL_TAC "c5"))))) THEN
  USE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pf") THEN
  ASM_CASES_TAC `P:B->bool = Q` THENL
   [POP_ASSUM SUBST1_TAC THEN REWRITE_TAC[] THEN USE_THEN "c4" ACCEPT_TAC;
    POP_ASSUM(fun ne ->
      REWRITE_TAC[ne] THEN USE_THEN "c5" MATCH_MP_TAC THEN
      REWRITE_TAC[ne] THEN USE_THEN "pf" ACCEPT_TAC)]);;

(* ------------------------------------------------------------------------- *)
(* THE CASE n = 2. Let f = 1 + c eps have the divisor [a] + [a'] - [a''] -   *)
(* [0] on the fibre of y (pa, pa', pa'', p0 the places of the fibre where    *)
(* the coordinate z takes the values a, a', a'', 0). Then a'' - (a + a')     *)
(* and a a' are divisible by c in v, and                                     *)
(*   r eps = rg + s ((a'' - (a + a')) / c) / u + s (a a' / c) / u^2          *)
(* with rg regular at y. (nf = (z - a)(z - a'), df = (z - a'') z.)           *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_POLAR_PART_ADD = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r dom nodes pm y z
    pa pa' pa'' p0 a a' a'' c eps f.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN dom /\ pm P = y
             ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                 (curve_eval (k,l) h P z = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
        pa IN dom /\ pm pa = y /\ curve_eval (k,l) h pa z = a /\
        pa' IN dom /\ pm pa' = y /\ curve_eval (k,l) h pa' z = a' /\
        pa'' IN dom /\ pm pa'' = y /\ curve_eval (k,l) h pa'' z = a'' /\
        p0 IN dom /\ pm p0 = y /\ curve_eval (k,l) h p0 z = ring_0 k /\
        c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
        eps IN w /\
        f = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
        (!P. P IN dom /\ pm P = y
             ==> curve_ord l P f =
                 ((if P = pa then &1 else &0) +
                  (if P = pa' then &1 else &0)) -
                 ((if P = pa'' then &1 else &0) +
                  (if P = p0 then &1 else &0)))
        ==> ring_div k (ring_sub k a'' (ring_add k a a')) c IN v /\
            ring_div k (ring_mul k a a') c IN v /\
            ?rg. rg IN y /\
                 r eps =
                 ring_add fb rg
                  (ring_add fb
                    (ring_mul fb
                      (s (ring_div k (ring_sub k a'' (ring_add k a a')) c))
                      (ring_inv fb (r z)))
                    (ring_mul fb (s (ring_div k (ring_mul k a a') c))
                      (ring_pow fb (ring_inv fb (r z)) 2)))`,
  let lemma_id = prove
   (`!(r:B ring) zz xa xb xc.
        zz IN ring_carrier r /\ xa IN ring_carrier r /\
        xb IN ring_carrier r /\ xc IN ring_carrier r
        ==> ring_sub r (ring_mul r (ring_sub r zz xa) (ring_sub r zz xb))
                       (ring_mul r (ring_sub r zz xc) zz) =
            ring_add r (ring_mul r (ring_sub r xc (ring_add r xa xb)) zz)
                       (ring_mul r xa xb)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fe vs av ub ch hpd deg ffb feb carb pl ny zw zo reg \
    p1d p1y p1e p2d p2y p2e p3d p3y p3e p0d p0y p0e cv cn ci ew fdef ord" THEN
  USE_THEN "ch" (fun th ->
    LABEL_TAC "rp" (el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th))) THEN
    LABEL_TAC "dpl" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th)))) THEN
  USE_THEN "fe" (fun th ->
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    LABEL_TAC "wc" (el 0 ths) THEN LABEL_TAC "rc" (el 3 ths) THEN
    LABEL_TAC "r0" (el 4 ths) THEN LABEL_TAC "mul" (el 8 ths)) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    LABEL_TAC "vk" (el 0 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_RESIDUE_FACTS (CONJ fe (CONJ vs rp)))))))) THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb)` (LABEL_TAC "zn") THENL
   [DISCH_THEN(fun th -> USE_THEN "zo" MP_TAC THEN
      REWRITE_TAC[th; CURVE_ORD_0]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. ~((r:B->C) x = ring_0 fb) ==> ~(x = ring_0 l)`
   (LABEL_TAC "nz") THENL
   [GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "r0" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (a':A) IN ring_carrier k /\
    (a'':A) IN ring_carrier k /\ (c:A) IN ring_carrier k /\
    (z:B) IN ring_carrier l`
   (CONJUNCTS_THEN2 (LABEL_TAC "ak") (CONJUNCTS_THEN2 (LABEL_TAC "bk")
     (CONJUNCTS_THEN2 (LABEL_TAC "ck3") (CONJUNCTS_THEN2 (LABEL_TAC "ck")
       (LABEL_TAC "zc"))))) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "p1e" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      USE_THEN "p2e" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      USE_THEN "p3e" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP vk cv))));
      USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "zw" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:B->bool. Q IN dom /\ (pm:(B->bool)->(C->bool)) Q = y
       ==> ring_sub l z ((h:A->B) (curve_eval (k,l) h Q z)) IN w /\
           (r:B->C) (ring_sub l z (h (curve_eval (k,l) h Q z))) = r z /\
           (!P. P IN dom /\ pm P = y
                ==> curve_ord l P
                      (ring_sub l z (h (curve_eval (k,l) h Q z))) =
                    if P = Q then &1 else &0)`
   (LABEL_TAC "pt") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
      `z:B`; `Q:B->bool`] COMPONENT_CHART_FIBRE_COORDINATE_ORD) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pt" (fun pt -> USE_THEN "p1d" (fun d -> USE_THEN "p1y" (fun e ->
    USE_THEN "p1e" (fun ev ->
      let th = REWRITE_RULE[ev] (MATCH_MP pt (CONJ d e)) in
      LABEL_TAC "z1w" (CONJUNCT1 th) THEN
      LABEL_TAC "z1r" (CONJUNCT1(CONJUNCT2 th)) THEN
      LABEL_TAC "z1o" (CONJUNCT2(CONJUNCT2 th)))))) THEN
  USE_THEN "pt" (fun pt -> USE_THEN "p2d" (fun d -> USE_THEN "p2y" (fun e ->
    USE_THEN "p2e" (fun ev ->
      let th = REWRITE_RULE[ev] (MATCH_MP pt (CONJ d e)) in
      LABEL_TAC "z2w" (CONJUNCT1 th) THEN
      LABEL_TAC "z2r" (CONJUNCT1(CONJUNCT2 th)) THEN
      LABEL_TAC "z2o" (CONJUNCT2(CONJUNCT2 th)))))) THEN
  USE_THEN "pt" (fun pt -> USE_THEN "p3d" (fun d -> USE_THEN "p3y" (fun e ->
    USE_THEN "p3e" (fun ev ->
      let th = REWRITE_RULE[ev] (MATCH_MP pt (CONJ d e)) in
      LABEL_TAC "z3w" (CONJUNCT1 th) THEN
      LABEL_TAC "z3r" (CONJUNCT1(CONJUNCT2 th)) THEN
      LABEL_TAC "z3o" (CONJUNCT2(CONJUNCT2 th)))))) THEN
  USE_THEN "pt" (fun pt -> USE_THEN "p0d" (fun d -> USE_THEN "p0y" (fun e ->
    USE_THEN "p0e" (fun ev -> USE_THEN "hom" (fun hm -> USE_THEN "zc"
     (fun zc -> LABEL_TAC "z0o"
       (REWRITE_RULE[ev; MATCH_MP RING_HOMOMORPHISM_0 hm;
                     MATCH_MP RING_SUB_RZERO zc]
          (CONJUNCT2(CONJUNCT2(MATCH_MP pt (CONJ d e))))))))))) THEN
  REMOVE_THEN "pt" (K ALL_TAC) THEN
  ABBREV_TAC `z1 = ring_sub l z ((h:A->B) a)` THEN
  POP_ASSUM(LABEL_TAC "z1def") THEN
  ABBREV_TAC `z2 = ring_sub l z ((h:A->B) a')` THEN
  POP_ASSUM(LABEL_TAC "z2def") THEN
  ABBREV_TAC `z3 = ring_sub l z ((h:A->B) a'')` THEN
  POP_ASSUM(LABEL_TAC "z3def") THEN
  ABBREV_TAC `ga = ring_sub k (a'':A) (ring_add k a a')` THEN
  POP_ASSUM(LABEL_TAC "gadef") THEN
  ABBREV_TAC `gb = ring_mul k (a:A) a'` THEN
  POP_ASSUM(LABEL_TAC "gbdef") THEN
  SUBGOAL_THEN `(ga:A) IN ring_carrier k /\ (gb:A) IN ring_carrier k`
   (CONJUNCTS_THEN2 (LABEL_TAC "gak") (LABEL_TAC "gbk")) THENL
   [USE_THEN "gadef" (SUBST1_TAC o SYM) THEN
    USE_THEN "gbdef" (SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
       [USE_THEN "ck3" ACCEPT_TAC;
        MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z1:B) IN ring_carrier l /\ (z2:B) IN ring_carrier l /\
    (z3:B) IN ring_carrier l /\
    ~(z1 = ring_0 l) /\ ~(z2 = ring_0 l) /\ ~(z3 = ring_0 l) /\
    ~(z:B = ring_0 l)`
   (CONJUNCTS_THEN2 (LABEL_TAC "z1c") (CONJUNCTS_THEN2 (LABEL_TAC "z2c")
     (CONJUNCTS_THEN2 (LABEL_TAC "z3c") (CONJUNCTS_THEN2 (LABEL_TAC "z1n")
       (CONJUNCTS_THEN2 (LABEL_TAC "z2n") (CONJUNCTS_THEN2 (LABEL_TAC "z3n")
         (LABEL_TAC "z0n"))))))) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "z1w" ACCEPT_TAC;
      USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "z2w" ACCEPT_TAC;
      USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "z3w" ACCEPT_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "z1r" SUBST1_TAC THEN
      USE_THEN "zn" ACCEPT_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "z2r" SUBST1_TAC THEN
      USE_THEN "zn" ACCEPT_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "z3r" SUBST1_TAC THEN
      USE_THEN "zn" ACCEPT_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "zn" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "mul" (fun th -> MP_TAC(SPECL [`z1:B`; `z2:B`] th)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nw") (LABEL_TAC "rn0")) THEN
  USE_THEN "mul" (fun th -> MP_TAC(SPECL [`z3:B`; `z:B`] th)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dw") (LABEL_TAC "rd0")) THEN
  SUBGOAL_THEN `(r:B->C) z IN ring_carrier fb` (LABEL_TAC "uc") THENL
   [USE_THEN "rc" MATCH_MP_TAC THEN USE_THEN "zw" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:B->C) (ring_mul l z1 z2) = ring_pow fb (r z) 2 /\
    r (ring_mul l z3 z) = ring_pow fb (r z) 2`
   (CONJUNCTS_THEN2 (LABEL_TAC "rn") (LABEL_TAC "rd")) THENL
   [USE_THEN "rn0" SUBST1_TAC THEN USE_THEN "rd0" SUBST1_TAC THEN
    USE_THEN "z1r" SUBST1_TAC THEN USE_THEN "z2r" SUBST1_TAC THEN
    USE_THEN "z3r" SUBST1_TAC THEN
    USE_THEN "uc" (fun th -> REWRITE_TAC[MATCH_MP RING_POW_2 th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) ga IN ring_carrier l /\ h gb IN ring_carrier l /\
    h a IN ring_carrier l /\ h a' IN ring_carrier l /\
    h a'' IN ring_carrier l`
   (CONJUNCTS_THEN2 (LABEL_TAC "hgac") (CONJUNCTS_THEN2 (LABEL_TAC "hgbc")
     (CONJUNCTS_THEN2 (LABEL_TAC "hac") (CONJUNCTS_THEN2 (LABEL_TAC "hbc")
       (LABEL_TAC "hcc3"))))) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l (z1:B) z2) (ring_mul l z3 z) =
    ring_sum l (1..2)
      (\i. ring_mul l ((h:A->B) (if i = 1 then ga else gb))
                      (ring_pow l z (2 - i)))`
   (LABEL_TAC "sd") THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`;
      `\i:num. ring_mul l ((h:A->B) (if i = 1 then ga else gb))
                          (ring_pow l z (2 - i))`; `2`]
     RING_SUM_NUMSEG_ENDS)) THEN
    REWRITE_TAC[ARITH_EQ; LE_REFL; ARITH_RULE `2 - 1 = 1 /\ 2 - 2 = 0`] THEN
    USE_THEN "zc" (fun th -> REWRITE_TAC[MATCH_MP RING_POW_1 th]) THEN
    REWRITE_TAC[CONJUNCT1 ring_pow] THEN
    USE_THEN "hgbc" (fun th -> REWRITE_TAC[MATCH_MP RING_MUL_RID th; th]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        GEN_TAC THEN
        DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE `1 < i /\ i < 2 ==> F`)) THEN
        REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "z1def" (SUBST1_TAC o SYM) THEN
    USE_THEN "z2def" (SUBST1_TAC o SYM) THEN
    USE_THEN "z3def" (SUBST1_TAC o SYM) THEN
    USE_THEN "gadef" (SUBST1_TAC o SYM) THEN
    USE_THEN "gbdef" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_add k (a:A) a' IN ring_carrier k` (LABEL_TAC "abk")
    THENL
     [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "hom" (fun hm -> USE_THEN "ck3" (fun c3 -> USE_THEN "abk"
     (fun ab -> REWRITE_TAC
       [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUB hm) (CONJ c3 ab)]))) THEN
    USE_THEN "hom" (fun hm -> USE_THEN "ak" (fun xa -> USE_THEN "bk"
     (fun xb -> REWRITE_TAC
       [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_ADD hm) (CONJ xa xb);
        MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hm) (CONJ xa xb)]))) THEN
    MATCH_MP_TAC lemma_id THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`; `z:B`;
    `2`; `ring_mul l (z1:B) z2`; `ring_mul l (z3:B) z`;
    `\i:num. if i = 1 then (ga:A) else gb`; `c:A`; `eps:B`; `f:B`]
   COMPONENT_CHART_FIBRE_POLAR_PART)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pf") THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` (LABEL_TAC "plp") THENL
       [USE_THEN "dpl" MATCH_MP_TAC THEN
        USE_THEN "pf" (ACCEPT_TAC o CONJUNCT1);
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                     `z1:B`; `z2:B`] CURVE_ORD_MUL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                     `z3:B`; `z:B`] CURVE_ORD_MUL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "pf" (fun pf ->
        USE_THEN "ord" (fun th -> SUBST1_TAC(MATCH_MP th pf)) THEN
        USE_THEN "z1o" (fun th -> SUBST1_TAC(MATCH_MP th pf)) THEN
        USE_THEN "z2o" (fun th -> SUBST1_TAC(MATCH_MP th pf)) THEN
        USE_THEN "z3o" (fun th -> SUBST1_TAC(MATCH_MP th pf)) THEN
        USE_THEN "z0o" (fun th -> SUBST1_TAC(MATCH_MP th pf))) THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gv")
   (X_CHOOSE_THEN `rg:C` (CONJUNCTS_THEN2 (LABEL_TAC "rgy")
     (LABEL_TAC "req")))) THEN
  USE_THEN "gv" (fun th ->
    LABEL_TAC "gav" (REWRITE_RULE[]
      (CONV_RULE NUM_REDUCE_CONV (SPEC `1` th))) THEN
    LABEL_TAC "gbv" (REWRITE_RULE[]
      (CONV_RULE NUM_REDUCE_CONV (SPEC `2` th)))) THEN
  USE_THEN "gav" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "gbv" (fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `rg:C` THEN
  USE_THEN "rgy" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "req" SUBST1_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_inv fb ((r:B->C) z) IN ring_carrier fb /\
    (s:A->C) (ring_div k ga c) IN ring_carrier fb /\
    s (ring_div k gb c) IN ring_carrier fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "uic") (CONJUNCTS_THEN2 (LABEL_TAC "sac")
     (LABEL_TAC "sbc"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN USE_THEN "uc" ACCEPT_TAC;
      USE_THEN "gav" (fun gv -> USE_THEN "vk" (fun vk ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP vk gv))));
      USE_THEN "gbv" (fun gv -> USE_THEN "vk" (fun vk ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP vk gv))))];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`fb:C ring`;
    `\i:num. ring_mul fb ((s:A->C) (ring_div k (if i = 1 then ga else gb) c))
                         (ring_pow fb (ring_inv fb ((r:B->C) z)) i)`; `2`]
   RING_SUM_NUMSEG_ENDS)) THEN
  REWRITE_TAC[ARITH_EQ; LE_REFL] THEN
  USE_THEN "uic" (fun th -> REWRITE_TAC[MATCH_MP RING_POW_1 th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [USE_THEN "sbc" ACCEPT_TAC;
      MATCH_MP_TAC RING_POW THEN USE_THEN "uic" ACCEPT_TAC];
    GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE `1 < i /\ i < 2 ==> F`)) THEN
    REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The expansion of (z - a)^p - (z - b) z^(p - 1) in powers of z.            *)
(* ========================================================================= *)

let RING_SUM_NUMSEG_FIRST = prove
 (`!(r:B ring) (f:num->B) n.
        1 <= n /\ f 1 IN ring_carrier r /\
        (!i. 1 < i /\ i <= n ==> f i = ring_0 r)
        ==> ring_sum r (1..n) f = f 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `f:num->B`; `1`; `n:num`]
    RING_SUM_CLAUSES_LEFT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_sum r (2..n) (f:num->B) = ring_0 r` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum r (2..n) (\i:num. ring_0 r:B)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[RING_SUM_0]];
    MATCH_MP_TAC RING_ADD_RZERO THEN ASM_REWRITE_TAC[]]);;

let RING_POW_SUB_BINOMIAL_SUM = prove
 (`!(r:B ring) zz xa xb p.
        zz IN ring_carrier r /\ xa IN ring_carrier r /\
        xb IN ring_carrier r /\ 1 <= p
        ==> ring_sub r (ring_pow r (ring_sub r zz xa) p)
              (ring_mul r (ring_sub r zz xb) (ring_pow r zz (p - 1))) =
            ring_sum r (1..p)
              (\i. ring_mul r
                    (ring_add r (if i = 1 then xb else ring_0 r)
                      (ring_mul r (ring_of_num r (binom(p,i)))
                                  (ring_pow r (ring_neg r xa) i)))
                    (ring_pow r zz (p - i)))`,
  let lemma_f = prove
   (`!(r:B ring) zp sb zz xb zq.
        zp IN ring_carrier r /\ sb IN ring_carrier r /\
        zz IN ring_carrier r /\ xb IN ring_carrier r /\
        zq IN ring_carrier r /\ ring_mul r zz zq = zp
        ==> ring_sub r (ring_add r zp sb) (ring_mul r (ring_sub r zz xb) zq) =
            ring_add r (ring_mul r xb zq) sb`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and lemma_p = prove
   (`!(r:B ring) ci nn yi zq.
        ci IN ring_carrier r /\ nn IN ring_carrier r /\
        yi IN ring_carrier r /\ zq IN ring_carrier r
        ==> ring_mul r (ring_add r ci (ring_mul r nn yi)) zq =
            ring_add r (ring_mul r ci zq)
                       (ring_mul r nn (ring_mul r yi zq))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "zc ac bc p1" THEN
  ABBREV_TAC `ya = ring_neg r (xa:B)` THEN POP_ASSUM(LABEL_TAC "yadef") THEN
  SUBGOAL_THEN `(ya:B) IN ring_carrier r` (LABEL_TAC "yc") THENL
   [USE_THEN "yadef" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_NEG THEN
    USE_THEN "ac" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub r (zz:B) xa = ring_add r ya zz` SUBST1_TAC THENL
   [REWRITE_TAC[ring_sub] THEN USE_THEN "yadef" SUBST1_TAC THEN
    MATCH_MP_TAC RING_ADD_SYM THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `p:num`; `ya:B`; `zz:B`]
    RING_BINOMIAL_THEOREM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_pow r (zz:B) p IN ring_carrier r /\
    ring_pow r zz (p - 1) IN ring_carrier r /\
    ring_mul r zz (ring_pow r zz (p - 1)) = ring_pow r zz p`
   (CONJUNCTS_THEN2 (LABEL_TAC "zpc") (CONJUNCTS_THEN2 (LABEL_TAC "zqc")
     (LABEL_TAC "zzq"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN USE_THEN "zc" ACCEPT_TAC;
      MATCH_MP_TAC RING_POW THEN USE_THEN "zc" ACCEPT_TAC;
      REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
      USE_THEN "p1" MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:B ring`;
    `\i:num. ring_mul r (ring_of_num r (binom(p,i)))
               (ring_mul r (ring_pow r (ya:B) i) (ring_pow r zz (p - i)))`;
    `p:num`] RING_SUM_NUMSEG_0_SPLIT)) THEN
  REWRITE_TAC[CONJUNCT1 binom; RING_OF_NUM_1; CONJUNCT1 ring_pow; SUB_0] THEN
  USE_THEN "zpc" (fun th -> REWRITE_TAC[MATCH_MP RING_MUL_LID th; th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `sb = ring_sum r (1..p)
          (\i. ring_mul r (ring_of_num r (binom(p,i)))
                 (ring_mul r (ring_pow r (ya:B) i)
                             (ring_pow r zz (p - i))))` THEN
  POP_ASSUM(LABEL_TAC "sbdef") THEN
  SUBGOAL_THEN `(sb:B) IN ring_carrier r` (LABEL_TAC "sbc") THENL
   [USE_THEN "sbdef" (SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r (1..p)
      (\i. ring_mul r
            (ring_add r (if i = 1 then xb else ring_0 r)
              (ring_mul r (ring_of_num r (binom(p,i))) (ring_pow r ya i)))
            (ring_pow r (zz:B) (p - i))) =
    ring_add r (ring_mul r xb (ring_pow r zz (p - 1))) sb`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC lemma_f THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `!i. (if i = 1 then (xb:B) else ring_0 r) IN ring_carrier r`
   (LABEL_TAC "cic") THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
    USE_THEN "bc" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum r (1..p)
     (\i. ring_add r
           (ring_mul r (if i = 1 then xb else ring_0 r)
                       (ring_pow r (zz:B) (p - i)))
           (ring_mul r (ring_of_num r (binom(p,i)))
              (ring_mul r (ring_pow r (ya:B) i)
                          (ring_pow r zz (p - i)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC lemma_p THEN
    USE_THEN "cic" (fun th -> REWRITE_TAC[th; RING_OF_NUM]) THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:B ring`;
    `\i:num. ring_mul r (if i = 1 then xb else ring_0 r)
                        (ring_pow r (zz:B) (p - i))`;
    `\i:num. ring_mul r (ring_of_num r (binom(p,i)))
               (ring_mul r (ring_pow r (ya:B) i) (ring_pow r zz (p - i)))`;
    `1..p`] RING_SUM_ADD)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    USE_THEN "cic" (fun th -> REWRITE_TAC[th; RING_OF_NUM]) THENL
     [MATCH_MP_TAC RING_POW THEN USE_THEN "zc" ACCEPT_TAC;
      MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN MATCH_MP_TAC RING_POW THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sbdef" SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`r:B ring`;
    `\i:num. ring_mul r (if i = 1 then xb else ring_0 r)
                        (ring_pow r (zz:B) (p - i))`;
    `p:num`] RING_SUM_NUMSEG_FIRST)) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i = 1)` (fun th -> REWRITE_TAC[th]) THENL
     [POP_ASSUM MP_TAC THEN ARITH_TAC;
      MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC RING_POW THEN
      USE_THEN "zc" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* THE CASE n = p. Let f = 1 + c eps have the divisor p [a] - [b] - (p - 1)  *)
(* [0] on the fibre of y (pa, pb, p0 the places of the fibre where the       *)
(* coordinate z takes the values a, b, 0). With gam 1 = b - p a and gam i =  *)
(* binom (p,i) (- a)^i (written as one formula below), every gam i is        *)
(* divisible by c in v, and r eps is a function regular at y plus the sum of *)
(* the s (gam i / c) / u^i. (nf = (z - a)^p, df = (z - b) z^(p - 1).)        *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_POLAR_PART_POW = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r dom nodes pm y z
    pa pb p0 a b p c eps f.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN dom /\ pm P = y
             ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                 (curve_eval (k,l) h P z = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
        pa IN dom /\ pm pa = y /\ curve_eval (k,l) h pa z = a /\
        pb IN dom /\ pm pb = y /\ curve_eval (k,l) h pb z = b /\
        p0 IN dom /\ pm p0 = y /\ curve_eval (k,l) h p0 z = ring_0 k /\
        1 <= p /\
        c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
        eps IN w /\
        f = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
        (!P. P IN dom /\ pm P = y
             ==> curve_ord l P f =
                 &p * (if P = pa then &1 else &0) -
                 ((if P = pb then &1 else &0) +
                  &(p - 1) * (if P = p0 then &1 else &0)))
        ==> (!i. 1 <= i /\ i <= p
                 ==> ring_div k
                      (ring_add k (if i = 1 then b else ring_0 k)
                        (ring_mul k (ring_of_num k (binom(p,i)))
                                    (ring_pow k (ring_neg k a) i))) c IN v) /\
            ?rg. rg IN y /\
                 r eps =
                 ring_add fb rg
                  (ring_sum fb (1..p)
                    (\i. ring_mul fb
                          (s (ring_div k
                               (ring_add k (if i = 1 then b else ring_0 k)
                                 (ring_mul k (ring_of_num k (binom(p,i)))
                                             (ring_pow k (ring_neg k a) i)))
                               c))
                          (ring_pow fb (ring_inv fb (r z)) i)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fe vs av ub ch hpd deg ffb feb carb pl ny zw zo reg \
    p1d p1y p1e p2d p2y p2e p0d p0y p0e pp cv cn ci ew fdef ord" THEN
  USE_THEN "ch" (fun th ->
    LABEL_TAC "rp" (el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th))) THEN
    LABEL_TAC "dpl" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th)))) THEN
  USE_THEN "fe" (fun th ->
    LABEL_TAC "fl" (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th)))
    THEN LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    LABEL_TAC "wc" (el 0 ths) THEN LABEL_TAC "rc" (el 3 ths) THEN
    LABEL_TAC "r0" (el 4 ths) THEN LABEL_TAC "mul" (el 8 ths) THEN
    LABEL_TAC "pow" (el 9 ths)) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    LABEL_TAC "vk" (el 0 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_RESIDUE_FACTS (CONJ fe (CONJ vs rp)))))))) THEN
  SUBGOAL_THEN `~((r:B->C) z = ring_0 fb)` (LABEL_TAC "zn") THENL
   [DISCH_THEN(fun th -> USE_THEN "zo" MP_TAC THEN
      REWRITE_TAC[th; CURVE_ORD_0]) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. ~((r:B->C) x = ring_0 fb) ==> ~(x = ring_0 l)`
   (LABEL_TAC "nz") THENL
   [GEN_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "r0" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k /\ (z:B) IN ring_carrier l`
   (CONJUNCTS_THEN2 (LABEL_TAC "ak") (CONJUNCTS_THEN2 (LABEL_TAC "bk")
     (CONJUNCTS_THEN2 (LABEL_TAC "ck") (LABEL_TAC "zc")))) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "p1e" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      USE_THEN "p2e" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP vk cv))));
      USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "zw" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q:B->bool. Q IN dom /\ (pm:(B->bool)->(C->bool)) Q = y
       ==> ring_sub l z ((h:A->B) (curve_eval (k,l) h Q z)) IN w /\
           (r:B->C) (ring_sub l z (h (curve_eval (k,l) h Q z))) = r z /\
           (!P. P IN dom /\ pm P = y
                ==> curve_ord l P
                      (ring_sub l z (h (curve_eval (k,l) h Q z))) =
                    if P = Q then &1 else &0)`
   (LABEL_TAC "pt") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
      `z:B`; `Q:B->bool`] COMPONENT_CHART_FIBRE_COORDINATE_ORD) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pt" (fun pt -> USE_THEN "p1d" (fun d -> USE_THEN "p1y" (fun e ->
    USE_THEN "p1e" (fun ev ->
      let th = REWRITE_RULE[ev] (MATCH_MP pt (CONJ d e)) in
      LABEL_TAC "z1w" (CONJUNCT1 th) THEN
      LABEL_TAC "z1r" (CONJUNCT1(CONJUNCT2 th)) THEN
      LABEL_TAC "z1o" (CONJUNCT2(CONJUNCT2 th)))))) THEN
  USE_THEN "pt" (fun pt -> USE_THEN "p2d" (fun d -> USE_THEN "p2y" (fun e ->
    USE_THEN "p2e" (fun ev ->
      let th = REWRITE_RULE[ev] (MATCH_MP pt (CONJ d e)) in
      LABEL_TAC "z2w" (CONJUNCT1 th) THEN
      LABEL_TAC "z2r" (CONJUNCT1(CONJUNCT2 th)) THEN
      LABEL_TAC "z2o" (CONJUNCT2(CONJUNCT2 th)))))) THEN
  USE_THEN "pt" (fun pt -> USE_THEN "p0d" (fun d -> USE_THEN "p0y" (fun e ->
    USE_THEN "p0e" (fun ev -> USE_THEN "hom" (fun hm -> USE_THEN "zc"
     (fun zc -> LABEL_TAC "z0o"
       (REWRITE_RULE[ev; MATCH_MP RING_HOMOMORPHISM_0 hm;
                     MATCH_MP RING_SUB_RZERO zc]
          (CONJUNCT2(CONJUNCT2(MATCH_MP pt (CONJ d e))))))))))) THEN
  REMOVE_THEN "pt" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l`
   (CONJUNCTS_THEN2 (LABEL_TAC "hac") (LABEL_TAC "hbc")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `z1 = ring_sub l z ((h:A->B) a)` THEN
  POP_ASSUM(LABEL_TAC "z1def") THEN
  ABBREV_TAC `z2 = ring_sub l z ((h:A->B) b)` THEN
  POP_ASSUM(LABEL_TAC "z2def") THEN
  SUBGOAL_THEN
   `(z1:B) IN ring_carrier l /\ (z2:B) IN ring_carrier l /\
    ~(z2 = ring_0 l) /\ ~(z:B = ring_0 l) /\
    (r:B->C) z IN ring_carrier fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "z1c") (CONJUNCTS_THEN2 (LABEL_TAC "z2c")
     (CONJUNCTS_THEN2 (LABEL_TAC "z2n") (CONJUNCTS_THEN2 (LABEL_TAC "z0n")
       (LABEL_TAC "uc"))))) THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "z1w" ACCEPT_TAC;
      USE_THEN "wc" MATCH_MP_TAC THEN USE_THEN "z2w" ACCEPT_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "z2r" SUBST1_TAC THEN
      USE_THEN "zn" ACCEPT_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN USE_THEN "zn" ACCEPT_TAC;
      USE_THEN "rc" MATCH_MP_TAC THEN USE_THEN "zw" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (z:B) (p - 1) IN w /\
    ring_pow l z (p - 1) IN ring_carrier l /\
    ~(ring_pow l z (p - 1) = ring_0 l) /\
    (r:B->C) (ring_pow l z (p - 1)) = ring_pow fb (r z) (p - 1) /\
    ring_pow l (z1:B) p IN w /\
    r (ring_pow l z1 p) = ring_pow fb (r z) p`
   (CONJUNCTS_THEN2 (LABEL_TAC "zqw") (CONJUNCTS_THEN2 (LABEL_TAC "zqc")
     (CONJUNCTS_THEN2 (LABEL_TAC "zqn") (CONJUNCTS_THEN2 (LABEL_TAC "zqr")
       (CONJUNCTS_THEN2 (LABEL_TAC "nw") (LABEL_TAC "rn")))))) THENL
   [USE_THEN "zw" (fun zw -> USE_THEN "pow" (fun pw ->
      REWRITE_TAC[MATCH_MP pw zw])) THEN
    USE_THEN "z1w" (fun zw -> USE_THEN "pow" (fun pw ->
      REWRITE_TAC[MATCH_MP pw zw])) THEN
    USE_THEN "z1r" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN USE_THEN "zc" ACCEPT_TAC;
      MP_TAC(ISPECL [`l:B ring`; `z:B`; `p - 1`] FIELD_POW_EQ_0) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "z0n" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  USE_THEN "mul" (fun th -> MP_TAC(SPECL
   [`z2:B`; `ring_pow l (z:B) (p - 1)`] th)) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dw") (LABEL_TAC "rd0")) THEN
  SUBGOAL_THEN
   `(r:B->C) (ring_mul l z2 (ring_pow l z (p - 1))) = ring_pow fb (r z) p`
   (LABEL_TAC "rd") THENL
   [USE_THEN "rd0" SUBST1_TAC THEN USE_THEN "z2r" SUBST1_TAC THEN
    USE_THEN "zqr" SUBST1_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN AP_TERM_TAC THEN
    USE_THEN "pp" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_add k (if i = 1 then (b:A) else ring_0 k)
          (ring_mul k (ring_of_num k (binom(p,i)))
                      (ring_pow k (ring_neg k a) i)) IN ring_carrier k /\
        (h:A->B)
          (ring_add k (if i = 1 then b else ring_0 k)
            (ring_mul k (ring_of_num k (binom(p,i)))
                        (ring_pow k (ring_neg k a) i))) =
        ring_add l (if i = 1 then h b else ring_0 l)
          (ring_mul l (ring_of_num l (binom(p,i)))
                      (ring_pow l (ring_neg l (h a)) i))`
   (LABEL_TAC "hg") THENL
   [X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN
     `(if i = 1 then (b:A) else ring_0 k) IN ring_carrier k /\
      ring_neg k (a:A) IN ring_carrier k`
     (CONJUNCTS_THEN2 (LABEL_TAC "xk") (LABEL_TAC "nak")) THENL
     [CONJ_TAC THENL
       [COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
        USE_THEN "bk" ACCEPT_TAC;
        MATCH_MP_TAC RING_NEG THEN USE_THEN "ak" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow k (ring_neg k (a:A)) i IN ring_carrier k /\
      ring_mul k (ring_of_num k (binom(p,i)))
                 (ring_pow k (ring_neg k (a:A)) i) IN ring_carrier k`
     (CONJUNCTS_THEN2 (LABEL_TAC "qk") (LABEL_TAC "yk")) THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW THEN USE_THEN "nak" ACCEPT_TAC;
        DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
        REWRITE_TAC[RING_OF_NUM] THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "hom" (fun hm ->
      USE_THEN "xk" (fun xk -> USE_THEN "yk" (fun yk -> REWRITE_TAC
       [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_ADD hm) (CONJ xk yk)])) THEN
      USE_THEN "qk" (fun qk -> REWRITE_TAC
       [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hm)
          (CONJ (ISPECL [`k:A ring`; `binom(p,i)`] RING_OF_NUM) qk)]) THEN
      USE_THEN "nak" (fun nak -> REWRITE_TAC
       [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW hm) nak]) THEN
      USE_THEN "ak" (fun ak -> REWRITE_TAC
       [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG hm) ak]) THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hm]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "hom" (fun hm ->
      ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_0 hm));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_pow l (z1:B) p) (ring_mul l z2 (ring_pow l z (p - 1))) =
    ring_sum l (1..p)
      (\i. ring_mul l
            ((h:A->B)
              (ring_add k (if i = 1 then b else ring_0 k)
                (ring_mul k (ring_of_num k (binom(p,i)))
                            (ring_pow k (ring_neg k a) i))))
            (ring_pow l z (p - i)))`
   (LABEL_TAC "sd") THENL
   [USE_THEN "z1def" (SUBST1_TAC o SYM) THEN
    USE_THEN "z2def" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:B ring`; `z:B`; `(h:A->B) a`; `(h:A->B) b`; `p:num`]
      RING_POW_SUB_BINOMIAL_SUM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "hg" (fun hg -> REWRITE_TAC[CONJUNCT2(SPEC `i:num` hg)]);
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`; `z:B`;
    `p:num`; `ring_pow l (z1:B) p`;
    `ring_mul l (z2:B) (ring_pow l z (p - 1))`;
    `\i:num. ring_add k (if i = 1 then (b:A) else ring_0 k)
               (ring_mul k (ring_of_num k (binom(p,i)))
                           (ring_pow k (ring_neg k a) i))`;
    `c:A`; `eps:B`; `f:B`]
   COMPONENT_CHART_FIBRE_POLAR_PART)) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "hg" (fun hg -> ACCEPT_TAC(CONJUNCT1(SPEC `i:num` hg)));
    X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pf") THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` (LABEL_TAC "plp") THENL
     [USE_THEN "dpl" MATCH_MP_TAC THEN
      USE_THEN "pf" (ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `z1:B`; `p:num`] CURVE_ORD_POW) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `z2:B`; `ring_pow l (z:B) (p - 1)`] CURVE_ORD_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `z:B`; `p - 1`] CURVE_ORD_POW) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pf" (fun pf ->
      USE_THEN "ord" (fun th -> SUBST1_TAC(MATCH_MP th pf)) THEN
      USE_THEN "z1o" (fun th -> SUBST1_TAC(MATCH_MP th pf)) THEN
      USE_THEN "z2o" (fun th -> SUBST1_TAC(MATCH_MP th pf)) THEN
      USE_THEN "z0o" (fun th -> SUBST1_TAC(MATCH_MP th pf))) THEN
    INT_ARITH_TAC]);;

(* ========================================================================= *)
(* Small elements have the residue 0; binomial coefficients of a prime.      *)
(* ========================================================================= *)

let REGULAR_PROLONGATION_RESIDUE_SMALL = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r x.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        x IN ring_carrier k /\ abv x < &1
        ==> x IN v /\ s x = ring_0 fb`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe vs av ub rp xk xs" THEN
  SUBGOAL_THEN `(x:A) IN v` (LABEL_TAC "xv") THENL
   [USE_THEN "xk" (fun xk -> USE_THEN "ub" (fun ub ->
      REWRITE_TAC[MATCH_MP ub xk])) THEN
    USE_THEN "xs" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "xv" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    USE_THEN "xv" (fun xv -> REWRITE_TAC[MATCH_MP
      (el 3 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_RESIDUE_FACTS
        (CONJ fe (CONJ vs rp))))) xv])))) THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `x:A`]
    ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
  ANTS_TAC THENL
   [USE_THEN "fe" (fun th -> REWRITE_TAC
     [CONJUNCT1(GEN_REWRITE_RULE I [field_extension] th)]) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  USE_THEN "xs" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

let ABSOLUTE_VALUE_BINOM_PRIME_LE = prove
 (`!(k:A ring) v (abv:A->real) p i.
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        prime p /\ 0 < i /\ i < p
        ==> abv (ring_of_num k (binom(p,i))) <= abv (ring_of_num k p)`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs av ub pp i0 ip" THEN
  MP_TAC(SPECL [`i:num`; `p:num`] DIVIDES_PRIME_BINOM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [DIVIDES_DIV_MULT]) THEN
  ABBREV_TAC `q = binom(p,i) DIV p` THEN POP_ASSUM(K ALL_TAC) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [MULT_SYM] THEN
  REWRITE_TAC[RING_OF_NUM_MUL] THEN
  USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_MUL
   (CONJ av (CONJ (ISPECL [`k:A ring`; `p:num`] RING_OF_NUM)
                  (ISPECL [`k:A ring`; `q:num`] RING_OF_NUM)))]) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
    REWRITE_TAC[RING_OF_NUM] THEN USE_THEN "av" ACCEPT_TAC;
    USE_THEN "ub" (fun ub -> REWRITE_TAC[GSYM(MATCH_MP ub
     (ISPECL [`k:A ring`; `q:num`] RING_OF_NUM))]) THEN
    MATCH_MP_TAC IN_SUBRING_NUM THEN
    USE_THEN "vs" (fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2
     (GEN_REWRITE_RULE I [valuation_subring] th))))]);;

(* ------------------------------------------------------------------------- *)
(* THE CASE OF A PRIME p. For the divisor p [a] - [b] - (p - 1) [0] of f =   *)
(* 1 + c eps on the fibre: b - p a and (- a)^p are divisible by c in v; and  *)
(* if |p| |a|^2 < |c| (then the terms 1 < i < p have coefficients of         *)
(* residue 0, since p divides binom (p,i)):                                  *)
(*    r eps = rg + s ((b - p a) / c) / u + s ((- a)^p / c) / u^p             *)
(* with rg regular at y.                                                     *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_POLAR_PART_PRIME = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r dom nodes pm y z
    pa pb p0 a b p c eps f.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        ~(y IN nodes) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN dom /\ pm P = y
             ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                 (curve_eval (k,l) h P z = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
        pa IN dom /\ pm pa = y /\ curve_eval (k,l) h pa z = a /\
        pb IN dom /\ pm pb = y /\ curve_eval (k,l) h pb z = b /\
        p0 IN dom /\ pm p0 = y /\ curve_eval (k,l) h p0 z = ring_0 k /\
        prime p /\
        c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
        eps IN w /\
        f = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
        (!P. P IN dom /\ pm P = y
             ==> curve_ord l P f =
                 &p * (if P = pa then &1 else &0) -
                 ((if P = pb then &1 else &0) +
                  &(p - 1) * (if P = p0 then &1 else &0)))
        ==> ring_div k (ring_sub k b (ring_mul k (ring_of_num k p) a)) c
            IN v /\
            ring_div k (ring_pow k (ring_neg k a) p) c IN v /\
            (abv (ring_of_num k p) * abv a pow 2 < abv c
             ==> ?rg. rg IN y /\
                      r eps =
                      ring_add fb rg
                       (ring_add fb
                         (ring_mul fb
                           (s (ring_div k
                                (ring_sub k b
                                  (ring_mul k (ring_of_num k p) a)) c))
                           (ring_inv fb (r z)))
                         (ring_mul fb
                           (s (ring_div k (ring_pow k (ring_neg k a) p) c))
                           (ring_pow fb (ring_inv fb (r z)) p))))`,
  let lemma_g1 = prove
   (`!(r:A ring) xb pn xa.
        xb IN ring_carrier r /\ pn IN ring_carrier r /\ xa IN ring_carrier r
        ==> ring_add r xb (ring_mul r pn (ring_neg r xa)) =
            ring_sub r xb (ring_mul r pn xa)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "fe vs av ub ch hpd deg ffb feb carb pl ny zw zo reg \
    p1d p1y p1e p2d p2y p2e p0d p0y p0e pp cv cn ci ew fdef ord" THEN
  USE_THEN "pp" (fun th -> LABEL_TAC "p2" (MATCH_MP PRIME_GE_2 th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`; `z:B`;
    `pa:B->bool`; `pb:B->bool`; `p0:B->bool`; `a:A`; `b:A`; `p:num`; `c:A`;
    `eps:B`; `f:B`] COMPONENT_CHART_FIBRE_POLAR_PART_POW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "p2" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gv")
   (X_CHOOSE_THEN `rg:C` (CONJUNCTS_THEN2 (LABEL_TAC "rgy")
     (LABEL_TAC "req")))) THEN
  USE_THEN "ch" (fun th ->
    LABEL_TAC "rp" (el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th)))) THEN
  USE_THEN "fe" (fun th ->
    LABEL_TAC "fk" (el 0 (CONJUNCTS
      (GEN_REWRITE_RULE I [field_extension] th)))) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    LABEL_TAC "vk" (el 0 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_RESIDUE_FACTS (CONJ fe (CONJ vs rp)))))))) THEN
  SUBGOAL_THEN
   `(a:A) IN v /\ a IN ring_carrier k /\ (b:A) IN ring_carrier k /\
    (c:A) IN ring_carrier k /\ ring_neg k a IN ring_carrier k`
   (CONJUNCTS_THEN2 (LABEL_TAC "av1") (CONJUNCTS_THEN2 (LABEL_TAC "ak")
     (CONJUNCTS_THEN2 (LABEL_TAC "bk") (CONJUNCTS_THEN2 (LABEL_TAC "ck")
       (LABEL_TAC "nak"))))) THENL
   [MATCH_MP_TAC(TAUT
     `(p /\ q) /\ r /\ s /\ (q ==> t) ==> p /\ q /\ r /\ s /\ t`) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "p1e" (SUBST1_TAC o SYM) THEN
      USE_THEN "p1d" (fun d -> USE_THEN "p1y" (fun e -> USE_THEN "reg"
       (fun rg -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP rg (CONJ d e)))))));
      USE_THEN "p1e" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      USE_THEN "p2e" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      USE_THEN "cv" (fun cv -> USE_THEN "vk" (fun vk ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP vk cv))));
      DISCH_TAC THEN MATCH_MP_TAC RING_NEG THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_neg k (a:A)) p IN ring_carrier k /\
    ring_of_num k p IN ring_carrier (k:A ring) /\ ~(p = 1) /\ 1 <= p`
   (CONJUNCTS_THEN2 (LABEL_TAC "qpk") (CONJUNCTS_THEN2 (LABEL_TAC "pk")
     (CONJUNCTS_THEN2 (LABEL_TAC "pn1") (LABEL_TAC "p1")))) THENL
   [REWRITE_TAC[RING_OF_NUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN USE_THEN "nak" ACCEPT_TAC;
      USE_THEN "p2" MP_TAC THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (b:A)
      (ring_mul k (ring_of_num k (binom(p,1))) (ring_pow k (ring_neg k a) 1)) =
    ring_sub k b (ring_mul k (ring_of_num k p) a)`
   (LABEL_TAC "g1") THENL
   [REWRITE_TAC[BINOM_1] THEN
    USE_THEN "nak" (fun th -> REWRITE_TAC[MATCH_MP RING_POW_1 th]) THEN
    MATCH_MP_TAC lemma_g1 THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k (if p = 1 then (b:A) else ring_0 k)
      (ring_mul k (ring_of_num k (binom(p,p))) (ring_pow k (ring_neg k a) p)) =
    ring_pow k (ring_neg k a) p`
   (LABEL_TAC "gp") THENL
   [USE_THEN "pn1" (fun th ->
      REWRITE_TAC[th; BINOM_REFL; RING_OF_NUM_1]) THEN
    USE_THEN "qpk" (fun th ->
      REWRITE_TAC[MATCH_MP RING_MUL_LID th; MATCH_MP RING_ADD_LZERO th]);
    ALL_TAC] THEN
  USE_THEN "gv" (fun gv -> MP_TAC(SPEC `1` gv)) THEN
  REWRITE_TAC[LE_REFL] THEN
  USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "gav") THEN
  USE_THEN "gv" (fun gv -> MP_TAC(SPEC `p:num` gv)) THEN
  REWRITE_TAC[LE_REFL] THEN
  USE_THEN "gp" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "p1" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "gpv") THEN
  USE_THEN "gav" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "gpv" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "small") THEN
  SUBGOAL_THEN `&0 < (abv:A->real) c /\ &0 <= abv (a:A) /\ abv a <= &1`
   (CONJUNCTS_THEN2 (LABEL_TAC "cpos") (CONJUNCTS_THEN2 (LABEL_TAC "apos")
     (LABEL_TAC "ale"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ak" (fun ak -> USE_THEN "ub" (fun ub ->
        REWRITE_TAC[GSYM(MATCH_MP ub ak)])) THEN
      USE_THEN "av1" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 < i /\ i < p
        ==> (s:A->C)
             (ring_div k
               (ring_add k (if i = 1 then (b:A) else ring_0 k)
                 (ring_mul k (ring_of_num k (binom(p,i)))
                             (ring_pow k (ring_neg k a) i))) c) =
            ring_0 fb`
   (LABEL_TAC "mid") THENL
   [X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ii") THEN
    SUBGOAL_THEN `~(i = 1) /\ 0 < i /\ i < p /\ 2 <= i`
     (CONJUNCTS_THEN2 (LABEL_TAC "i1") (CONJUNCTS_THEN2 (LABEL_TAC "i0")
       (CONJUNCTS_THEN2 (LABEL_TAC "ip") (LABEL_TAC "i2")))) THENL
     [USE_THEN "ii" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "i1" (fun th -> REWRITE_TAC[th]) THEN
    ABBREV_TAC
     `gi = ring_mul k (ring_of_num k (binom(p,i)))
                      (ring_pow k (ring_neg k (a:A)) i)` THEN
    POP_ASSUM(LABEL_TAC "gidef") THEN
    SUBGOAL_THEN
     `(gi:A) IN ring_carrier k /\
      (abv:A->real) gi <= abv (ring_of_num k p) * abv a pow 2`
     (CONJUNCTS_THEN2 (LABEL_TAC "gik") (LABEL_TAC "gia")) THENL
     [USE_THEN "gidef" (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `ring_pow k (ring_neg k (a:A)) i IN ring_carrier k`
       (LABEL_TAC "qik") THENL
       [MATCH_MP_TAC RING_POW THEN USE_THEN "nak" ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_NUM] THEN
        USE_THEN "qik" ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "av" (fun av -> USE_THEN "qik" (fun qk -> REWRITE_TAC
       [MATCH_MP ABSOLUTE_VALUE_MUL (CONJ av
         (CONJ (ISPECL [`k:A ring`; `binom(p,i)`] RING_OF_NUM) qk))])) THEN
      USE_THEN "av" (fun av -> USE_THEN "fk" (fun fk -> USE_THEN "nak"
       (fun nak -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_POW
         (CONJ av (CONJ (MATCH_MP FIELD_NONTRIVIAL fk) nak))]))) THEN
      USE_THEN "av" (fun av -> USE_THEN "ak" (fun ak -> REWRITE_TAC
       [MATCH_MP ABSOLUTE_VALUE_NEG (CONJ av ak)])) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
        REWRITE_TAC[RING_OF_NUM] THEN USE_THEN "av" ACCEPT_TAC;
        MATCH_MP_TAC ABSOLUTE_VALUE_BINOM_PRIME_LE THEN
        EXISTS_TAC `v:A->bool` THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC REAL_POW_LE THEN USE_THEN "apos" ACCEPT_TAC;
        MATCH_MP_TAC REAL_POW_MONO_INV THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "gik" (fun th -> REWRITE_TAC[MATCH_MP RING_ADD_LZERO th]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `ring_div k (gi:A) c`]
     REGULAR_PROLONGATION_RESIDUE_SMALL) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC RING_DIV THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fk" (fun fk -> USE_THEN "av" (fun av -> USE_THEN "gik"
       (fun gk -> USE_THEN "ck" (fun ck -> REWRITE_TAC
         [MATCH_MP ABSOLUTE_VALUE_DIV
           (CONJ fk (CONJ av (CONJ gk ck)))])))) THEN
      MP_TAC(ISPECL [`(abv:A->real) gi`; `&1:real`; `(abv:A->real) c`]
        REAL_LT_LDIV_EQ) THEN
      ANTS_TAC THENL
       [USE_THEN "cpos" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `(abv:A->real) (ring_of_num k p) * abv (a:A) pow 2` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `rg:C` THEN USE_THEN "rgy" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "req" SUBST1_TAC THEN AP_TERM_TAC THEN
  USE_THEN "ch" (fun th ->
    LABEL_TAC "rc" (el 3 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS
      (el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th))))))) THEN
  SUBGOAL_THEN
   `ring_inv fb ((r:B->C) z) IN ring_carrier fb /\
    (s:A->C) (ring_div k (ring_sub k b (ring_mul k (ring_of_num k p) a)) c)
    IN ring_carrier fb /\
    s (ring_div k (ring_pow k (ring_neg k a) p) c) IN ring_carrier fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "uic") (CONJUNCTS_THEN2 (LABEL_TAC "sac")
     (LABEL_TAC "spc"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN USE_THEN "rc" MATCH_MP_TAC THEN
      USE_THEN "zw" ACCEPT_TAC;
      USE_THEN "gav" (fun gv -> USE_THEN "vk" (fun vk ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP vk gv))));
      USE_THEN "gpv" (fun gv -> USE_THEN "vk" (fun vk ->
        ACCEPT_TAC(CONJUNCT2(MATCH_MP vk gv))))];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`fb:C ring`;
    `\i:num. ring_mul fb
       ((s:A->C)
         (ring_div k
           (ring_add k (if i = 1 then b else ring_0 k)
             (ring_mul k (ring_of_num k (binom(p,i)))
                         (ring_pow k (ring_neg k a) i))) c))
       (ring_pow fb (ring_inv fb ((r:B->C) z)) i)`; `p:num`]
   RING_SUM_NUMSEG_ENDS)) THEN
  USE_THEN "gp" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "g1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "uic" (fun th -> REWRITE_TAC[MATCH_MP RING_POW_1 th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "p2" (fun th -> REWRITE_TAC[th]) THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [USE_THEN "spc" ACCEPT_TAC;
      MATCH_MP_TAC RING_POW THEN USE_THEN "uic" ACCEPT_TAC];
    X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ii") THEN
    USE_THEN "ii" (fun ii -> USE_THEN "mid" (fun md ->
      REWRITE_TAC[MATCH_MP md ii])) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC RING_POW THEN
    USE_THEN "uic" ACCEPT_TAC]);;

(* ========================================================================= *)
(* An absolute value whose unit ball is a ring.                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* It is nonarchimedean, so the ultrametric laws NONARCHIMEDEAN_ABSOLUTE_    *)
(* VALUE_ADD_LE, _SUB_LE, _ADD_STRICT_GEN, _SUB_STRICT apply.                *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_UNIT_BALL_NONARCHIMEDEAN = prove
 (`!(k:A ring) v (abv:A->real).
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1))
        ==> nonarchimedean_absolute_value k abv`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs av ub" THEN
  USE_THEN "av" (fun av -> REWRITE_TAC
   [CONJUNCT1(MATCH_MP NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED av)]) THEN
  X_GEN_TAC `n:int` THEN
  USE_THEN "ub" (fun ub -> REWRITE_TAC[GSYM(MATCH_MP ub
   (ISPECL [`k:A ring`; `n:int`] RING_OF_INT))]) THEN
  MATCH_MP_TAC IN_SUBRING_INT THEN
  USE_THEN "vs" (fun th -> ACCEPT_TAC(CONJUNCT1(CONJUNCT2
   (GEN_REWRITE_RULE I [valuation_subring] th)))));;

(* ------------------------------------------------------------------------- *)
(* The non-units of the unit ball are the elements of absolute value < 1.    *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_UNIT_BALL_NONUNIT = prove
 (`!(k:A ring) v (abv:A->real) x.
        field k /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        x IN ring_carrier k
        ==> (x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v)) <=>
             abv x < &1)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk av ub xk" THEN
  ASM_CASES_TAC `x:A = ring_0 k` THENL
   [POP_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "xk" (fun xk -> USE_THEN "ub" (fun ub ->
      REWRITE_TAC[MATCH_MP ub xk])) THEN
    USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av]) THEN
    REAL_ARITH_TAC;
    POP_ASSUM(LABEL_TAC "xn") THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `x:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    USE_THEN "xn" (fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* Moving the base point. If z is a coordinate of the fibre of y and Q a     *)
(* place of the fibre, then z - z(Q) is again integral with a residue of     *)
(* order 1 at y, regular on the fibre, and its value at a place P of the     *)
(* fibre is z(P) - z(Q), in the maximal ideal of v. So the two cases above   *)
(* apply to divisors on the fibre whose base point is any place Q.           *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_FIBRE_COORDINATE_SHIFT = prove
 (`!k l (h:A->B) v (abv:A->real) (fb:C ring) s w r dom nodes pm y z Q.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        z IN w /\ curve_ord fb y (r z) = &1 /\
        (!P. P IN dom /\ pm P = y
             ==> z IN P /\ curve_eval (k,l) h P z IN v /\
                 (curve_eval (k,l) h P z = ring_0 k \/
                  ~(ring_inv k (curve_eval (k,l) h P z) IN v))) /\
        Q IN dom /\ pm Q = y
        ==> ring_sub l z (h (curve_eval (k,l) h Q z)) IN w /\
            curve_ord fb y (r (ring_sub l z (h (curve_eval (k,l) h Q z)))) =
            &1 /\
            (!P. P IN dom /\ pm P = y
                 ==> ring_sub l z (h (curve_eval (k,l) h Q z)) IN P /\
                     curve_eval (k,l) h P
                       (ring_sub l z (h (curve_eval (k,l) h Q z))) =
                     ring_sub k (curve_eval (k,l) h P z)
                                (curve_eval (k,l) h Q z) /\
                     ring_sub k (curve_eval (k,l) h P z)
                                (curve_eval (k,l) h Q z) IN v /\
                     (ring_sub k (curve_eval (k,l) h P z)
                                 (curve_eval (k,l) h Q z) = ring_0 k \/
                      ~(ring_inv k
                         (ring_sub k (curve_eval (k,l) h P z)
                                     (curve_eval (k,l) h Q z)) IN v)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub ch hpd deg zw zo reg qd qy" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `y:C->bool`; `z:B`; `Q:B->bool`]
   COMPONENT_CHART_FIBRE_COORDINATE_ORD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `a0 = curve_eval (k,l) (h:A->B) Q z` THEN
  POP_ASSUM(LABEL_TAC "a0def") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
   (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) (K ALL_TAC))) THEN
  USE_THEN "zo" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "fe" (fun th ->
    LABEL_TAC "fk" (el 0 (CONJUNCTS
      (GEN_REWRITE_RULE I [field_extension] th))) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "ch" (fun th ->
    LABEL_TAC "dpl" (el 1 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th)))) THEN
  SUBGOAL_THEN `(a0:A) IN ring_carrier k /\ abv a0 < &1`
   (CONJUNCTS_THEN2 (LABEL_TAC "a0k") (LABEL_TAC "a0s")) THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "a0def" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `a0:A`]
      ABSOLUTE_VALUE_UNIT_BALL_NONUNIT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "a0def" (SUBST1_TAC o SYM) THEN
    USE_THEN "qd" (fun d -> USE_THEN "qy" (fun e -> USE_THEN "reg"
     (fun rg -> ACCEPT_TAC(CONJUNCT2(MATCH_MP rg (CONJ d e))))));
    ALL_TAC] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pf") THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` (LABEL_TAC "plp") THENL
   [USE_THEN "dpl" MATCH_MP_TAC THEN USE_THEN "pf" (ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  USE_THEN "plp" (fun th -> USE_THEN "deg" (fun dg ->
    LABEL_TAC "pdeg" (MATCH_MP dg th))) THEN
  USE_THEN "plp" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "psub" (el 2 ths) THEN LABEL_TAC "pcon" (el 6 ths)) THEN
  USE_THEN "pf" (fun pf -> USE_THEN "reg" (fun rg ->
    LABEL_TAC "zp" (CONJUNCT1(MATCH_MP rg pf)) THEN
    LABEL_TAC "xm" (CONJUNCT2(MATCH_MP rg pf)))) THEN
  ABBREV_TAC `x1 = curve_eval (k,l) (h:A->B) P z` THEN
  POP_ASSUM(LABEL_TAC "x1def") THEN
  SUBGOAL_THEN `(x1:A) IN ring_carrier k /\ abv x1 < &1`
   (CONJUNCTS_THEN2 (LABEL_TAC "x1k") (LABEL_TAC "x1s")) THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "x1def" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `x1:A`]
      ABSOLUTE_VALUE_UNIT_BALL_NONUNIT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "xm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg k (a0:A) IN ring_carrier k /\ (h:A->B) a0 IN P /\
    h (ring_neg k a0) IN P /\
    ring_sub l z (h a0) = ring_add l z (h (ring_neg k a0))`
   (CONJUNCTS_THEN2 (LABEL_TAC "nak") (CONJUNCTS_THEN2 (LABEL_TAC "hap")
     (CONJUNCTS_THEN2 (LABEL_TAC "hnp") (LABEL_TAC "seq")))) THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_NEG THEN USE_THEN "a0k" ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "nk")] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "pcon" MATCH_MP_TAC THEN USE_THEN "a0k" ACCEPT_TAC;
      USE_THEN "pcon" MATCH_MP_TAC THEN USE_THEN "nk" ACCEPT_TAC;
      REWRITE_TAC[ring_sub] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "hom" (fun hm -> USE_THEN "a0k" (fun ak ->
        ACCEPT_TAC(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG hm) ak)))];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "seq" SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `z:B`;
                   `(h:A->B) (ring_neg k a0)`] CURVE_EVAL_ADD) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "x1def" SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `ring_neg k (a0:A)`] CURVE_EVAL_CONST) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ring_sub];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`;
                 `ring_sub k (x1:A) a0`] ABSOLUTE_VALUE_UNIT_BALL_NONUNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `x1:A`; `a0:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_UNIT_BALL_NONARCHIMEDEAN THEN
      EXISTS_TAC `v:A->bool` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "x1s" MP_TAC THEN USE_THEN "a0s" MP_TAC THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* A FUNCTION WITH RESIDUE 1 FOR TWO REGULAR PROLONGATIONS.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function gf, not 1, that is integral with residue 1 for two regular     *)
(* prolongations: gf = 1 + c eps with c a nonzero non-unit of v and eps      *)
(* integral for both, not both residues of eps zero.                         *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATIONS_UNIT_RESIDUE_SCALING = prove
 (`!k l (h:A->B) v (fb:C ring) s w1 r1 w2 r2 gf.
        field_extension (k,l) h /\ valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        regular_prolongation (k,l) h v (fb,s) (w2,r2) /\
        gf IN w1 /\ gf IN w2 /\ r1 gf = ring_1 fb /\ r2 gf = ring_1 fb /\
        ~(gf = ring_1 l)
        ==> ?c ce eps.
              c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
              ce IN ring_carrier k /\
              eps = ring_mul l (h ce) (ring_sub l gf (ring_1 l)) /\
              eps IN w1 /\ eps IN w2 /\
              gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
              (~(r1 eps = ring_0 fb) \/ ~(r2 eps = ring_0 fb))`,
  let lemma = prove
   (`!(r:B ring) hc he g.
        hc IN ring_carrier r /\ he IN ring_carrier r /\ g IN ring_carrier r /\
        ring_mul r hc he = ring_1 r
        ==> g = ring_add r (ring_1 r)
                 (ring_mul r hc (ring_mul r he (ring_sub r g (ring_1 r))))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "fe vs rp1 rp2 g1 g2 rg1 rg2 gn" THEN
  USE_THEN "fe" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th) in
    LABEL_TAC "fk" (el 0 ths) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "rp1" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    LABEL_TAC "wc1" (el 0 ths) THEN LABEL_TAC "one1" (el 2 ths) THEN
    LABEL_TAC "r11" (el 5 ths) THEN LABEL_TAC "sub1" (el 7 ths) THEN
    LABEL_TAC "mul1" (el 8 ths)) THEN
  USE_THEN "rp2" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    LABEL_TAC "one2" (el 2 ths) THEN
    LABEL_TAC "r12" (el 5 ths) THEN LABEL_TAC "sub2" (el 7 ths) THEN
    LABEL_TAC "mul2" (el 8 ths)) THEN
  USE_THEN "vs" (fun vs -> USE_THEN "rp1" (fun rp ->
    LABEL_TAC "hv1" (CONJUNCT2(CONJUNCT2
     (MATCH_MP REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))))) THEN
  USE_THEN "vs" (fun vs -> USE_THEN "rp2" (fun rp ->
    LABEL_TAC "hv2" (CONJUNCT2(CONJUNCT2
     (MATCH_MP REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))))) THEN
  USE_THEN "fe" (fun fe -> USE_THEN "vs" (fun vs -> USE_THEN "rp1" (fun rp ->
    LABEL_TAC "sc" (el 0 (CONJUNCTS(MATCH_MP
      REGULAR_PROLONGATION_RESIDUE_FACTS (CONJ fe (CONJ vs rp)))))))) THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
   (LABEL_TAC "hc") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "g1" (fun th -> USE_THEN "wc1" (fun wc ->
    LABEL_TAC "gc" (MATCH_MP wc th))) THEN
  ABBREV_TAC `gm1 = ring_sub l (gf:B) (ring_1 l)` THEN
  POP_ASSUM(LABEL_TAC "gmdef") THEN
  SUBGOAL_THEN
   `(gm1:B) IN w1 /\ (r1:B->C) gm1 = ring_0 fb /\
    gm1 IN w2 /\ (r2:B->C) gm1 = ring_0 fb`
   (CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2 (LABEL_TAC "rm1")
     (CONJUNCTS_THEN2 (LABEL_TAC "m2") (LABEL_TAC "rm2")))) THENL
   [USE_THEN "gmdef" (SUBST1_TAC o SYM) THEN
    USE_THEN "g1" (fun g -> USE_THEN "one1" (fun u1 -> USE_THEN "sub1"
     (fun sb -> REWRITE_TAC[MATCH_MP sb (CONJ g u1)]))) THEN
    USE_THEN "g2" (fun g -> USE_THEN "one2" (fun u1 -> USE_THEN "sub2"
     (fun sb -> REWRITE_TAC[MATCH_MP sb (CONJ g u1)]))) THEN
    USE_THEN "rg1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "rg2" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "r11" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "r12" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MATCH_MP RING_SUB_REFL (ISPEC `fb:C ring` RING_1)];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gm1:B) IN ring_carrier l /\ ~(gm1 = ring_0 l)`
   (CONJUNCTS_THEN2 (LABEL_TAC "mc") (LABEL_TAC "mn")) THENL
   [CONJ_TAC THENL
     [USE_THEN "wc1" MATCH_MP_TAC THEN USE_THEN "m1" ACCEPT_TAC;
      USE_THEN "gmdef" (SUBST1_TAC o SYM) THEN
      USE_THEN "gc" (fun gc -> REWRITE_TAC[MATCH_MP RING_SUB_EQ_0
        (CONJ gc (ISPEC `l:B ring` RING_1))]) THEN
      USE_THEN "gn" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `w2:B->bool`;
    `r2:B->C`; `gm1:B`]
   REGULAR_PROLONGATIONS_EXISTS_SCALE_IN_RESIDUE_NONZERO) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ce:A` (CONJUNCTS_THEN2 (LABEL_TAC "cek")
   (CONJUNCTS_THEN2 (LABEL_TAC "ce0") (CONJUNCTS_THEN2 (LABEL_TAC "ew1")
     (CONJUNCTS_THEN2 (LABEL_TAC "ew2") (LABEL_TAC "nz")))))) THEN
  SUBGOAL_THEN `~((ce:A) IN v)` (LABEL_TAC "cnv") THENL
   [DISCH_THEN(LABEL_TAC "cv") THEN USE_THEN "nz" MP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> (~p \/ ~q) ==> F`) THEN CONJ_TAC THENL
     [USE_THEN "cv" (fun cv -> USE_THEN "hv1" (fun hv -> USE_THEN "m1"
       (fun m -> USE_THEN "mul1" (fun ml ->
        let hcv = MATCH_MP hv cv in
        REWRITE_TAC[CONJUNCT2(MATCH_MP ml (CONJ (CONJUNCT1 hcv) m));
                    CONJUNCT2 hcv])))) THEN
      USE_THEN "rm1" SUBST1_TAC;
      USE_THEN "cv" (fun cv -> USE_THEN "hv2" (fun hv -> USE_THEN "m2"
       (fun m -> USE_THEN "mul2" (fun ml ->
        let hcv = MATCH_MP hv cv in
        REWRITE_TAC[CONJUNCT2(MATCH_MP ml (CONJ (CONJUNCT1 hcv) m));
                    CONJUNCT2 hcv])))) THEN
      USE_THEN "rm2" SUBST1_TAC] THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN
    USE_THEN "cv" (fun cv -> USE_THEN "sc" (fun sc ->
      ACCEPT_TAC(CONJUNCT2(MATCH_MP sc cv))));
    ALL_TAC] THEN
  ABBREV_TAC `c = ring_inv k (ce:A)` THEN POP_ASSUM(LABEL_TAC "cdef") THEN
  SUBGOAL_THEN
   `(c:A) IN v /\ ~(c = ring_0 k) /\ ring_inv k c = ce /\
    c IN ring_carrier k /\ ring_mul k c ce = ring_1 k`
   (CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2 (LABEL_TAC "cn")
     (CONJUNCTS_THEN2 (LABEL_TAC "cinv") (CONJUNCTS_THEN2 (LABEL_TAC "ck")
       (LABEL_TAC "cce"))))) THENL
   [USE_THEN "cdef" (SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THENL
     [USE_THEN "vs" (fun vs -> MP_TAC(SPEC `ce:A` (CONJUNCT2(CONJUNCT2
        (GEN_REWRITE_RULE I [valuation_subring] vs))))) THEN
      USE_THEN "cek" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ce0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "cnv" (fun th -> REWRITE_TAC[th]);
      USE_THEN "fk" (fun fk -> USE_THEN "cek" (fun ck ->
        REWRITE_TAC[MATCH_MP FIELD_INV_EQ_0 (CONJ fk ck)])) THEN
      USE_THEN "ce0" ACCEPT_TAC;
      MATCH_MP_TAC RING_INV_INV THEN
      USE_THEN "fk" (fun fk -> REWRITE_TAC[MATCH_MP FIELD_UNIT fk]) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_INV THEN USE_THEN "cek" ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_LINV THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c:A`; `ce:A`; `ring_mul l ((h:A->B) ce) gm1`] THEN
  USE_THEN "cinv" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "gmdef" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC lemma THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "hc" MATCH_MP_TAC THEN USE_THEN "ck" ACCEPT_TAC;
    USE_THEN "hc" MATCH_MP_TAC THEN USE_THEN "cek" ACCEPT_TAC;
    USE_THEN "hom" (fun hom -> USE_THEN "ck" (fun ck -> USE_THEN "cek"
     (fun cek -> REWRITE_TAC[GSYM(MATCH_MP
        (MATCH_MP RING_HOMOMORPHISM_MUL hom) (CONJ ck cek))]))) THEN
    USE_THEN "cce" SUBST1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
    USE_THEN "hom" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* At a place P of degree 1 where gf is regular, so is c (gf - 1) for a      *)
(* constant c; and it vanishes at P when gf takes the value 1 there.         *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_SCALED_DIFFERENCE = prove
 (`!k l (h:A->B) P gf ce.
        field_extension (k,l) h /\ curve_place (k,l) h P /\
        curve_place_degree (k,l) h P = 1 /\
        gf IN P /\ ce IN ring_carrier k
        ==> ring_mul l (h ce) (ring_sub l gf (ring_1 l)) IN P /\
            (curve_eval (k,l) h P gf = ring_1 k
             ==> curve_eval (k,l) h P
                   (ring_mul l (h ce) (ring_sub l gf (ring_1 l))) =
                 ring_0 k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fe pl dg gp cek" THEN
  USE_THEN "pl" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "sub" (el 2 ths) THEN LABEL_TAC "pc" (el 3 ths) THEN
    LABEL_TAC "one" (el 5 ths) THEN LABEL_TAC "cst" (el 6 ths)) THEN
  SUBGOAL_THEN `ring_sub l (gf:B) (ring_1 l) IN P` (LABEL_TAC "gm") THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cek" (fun ck -> USE_THEN "cst" (fun cs ->
    LABEL_TAC "hce" (MATCH_MP cs ck))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ev") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `(h:A->B) ce`;
    `ring_sub l (gf:B) (ring_1 l)`] CURVE_EVAL_MUL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) P (ring_sub l gf (ring_1 l)) = ring_0 k`
   SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_MUL_RZERO THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
    `ring_sub l (gf:B) (ring_1 l)`; `ring_1 l:B`] CURVE_EVAL_ADD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "gp" (fun gp -> USE_THEN "pc" (fun pc ->
    REWRITE_TAC[MATCH_MP
     (RING_RULE `!r x y:B. ring_add r (ring_sub r x y) y = x`)
     (CONJ (MATCH_MP (GEN_REWRITE_RULE I [SUBSET] pc) gp)
           (ISPEC `l:B ring` RING_1))])) THEN
  USE_THEN "ev" SUBST1_TAC THEN
  USE_THEN "fe" (fun fe -> USE_THEN "pl" (fun pl ->
    REWRITE_TAC[MATCH_MP CURVE_EVAL_1 (CONJ fe pl)])) THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[MATCH_MP RING_ADD_EQ_RIGHT
   (CONJ (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                  `ring_sub l (gf:B) (ring_1 l)`] CURVE_EVAL_IN_CARRIER)
         (ISPEC `k:A ring` RING_1))]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_fibre_local_saved_interface;;
type_invention_error := mg_cover_fibre_local_saved_tie;;
