(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE COMPONENT MAP.          *)
(*                                                                           *)
(* For a two-component covering (curve_two_component_covering of FLT/        *)
(* mg_cover_defs.ml: a function field l over an algebraically closed valued  *)
(* field k, two charts with one residue curve fb, m annuli adom e with       *)
(* parameters t1 e, moduli q e and widths wd e in units of pv) write J for   *)
(* Pic0 of l, E for the set {e | e < m} of the crossings, X for the          *)
(* character lattice of E (the integer vectors on E of sum 0) and            *)
(* width_pairing E wd for the Gram form, the sum of wd e * x e * y e. The    *)
(* component group character_component_group E wd of FLT/ribbon.ml is        *)
(* the dual of X modulo the Gram functionals y |-> width_pairing E wd z y,   *)
(* z in X, and character_component_proj E wd is its quotient map. (The       *)
(* covering retracts to a graph with two vertices and m edges of lengths     *)
(* wd e; X is the lattice of its cycles.) The widths are arbitrary.          *)
(*                                                                           *)
(* 1. THE MAP TAU ON DIVISORS (curve_cover_tau). For a divisor d and an      *)
(*    integer vector c on E,                                                 *)
(*      tau d c = the sum over e of c e * (L_e(d) / log abv pv)              *)
(*                + deg (red_2 d) * wd 0 * c 0,                              *)
(*    where L_e(d) is the sum over the places P of d on the annulus e of     *)
(*    d(P) * log abv (t1 e at P), so that L_e(d) / log abv pv is the depth   *)
(*    mass of d on that annulus (CURVE_COVER_TAU_DEPTH), and red_2 d is the  *)
(*    reduction of d on the second chart. tau is additive in d               *)
(*    (CURVE_COVER_TAU_0, _ADD, _SUB, _NEG, _CMUL), it is 0 on admissible    *)
(*    divisors (CURVE_COVER_TAU_ADMISSIBLE), and its values at single        *)
(*    places are CURVE_COVER_TAU_OF_DOM1, _OF_DOM2, _OF_ANNULUS. THE SLOPE   *)
(*    LAW (CURVE_COVER_TAU_OF_SLOPES): if L_e(d) = lam + b e * log abv (q e) *)
(*    with integers b e of sum - deg (red_2 d), the two conditions of the    *)
(*    kernel theorem CURVE_COVER_KERNEL of FLT/mg_cover_ker.ml, then         *)
(*    on X tau d is the Gram functional of the vector b + deg (red_2 d)      *)
(*    [e = 0], which lies in X; for the divisor of a function the b e are    *)
(*    the orders at the nodes of its residue on the second chart             *)
(*    (CURVE_COVER_TAU_PRINCIPAL_SLOPES). Conversely a divisor whose tau is  *)
(*    a Gram functional on X has such slopes (CURVE_COVER_TAU_SLOPES). So    *)
(*    tau d and tau d' differ by a Gram functional when d and d' have one    *)
(*    class (CURVE_COVER_TAU_CLASS), and THE KERNEL ON CLASSES, at all       *)
(*    widths (CURVE_COVER_TAU_GOOD_CLASS): the class of a divisor d of       *)
(*    degree 0 is good (it has an admissible divisor) if and only if tau d   *)
(*    is a Gram functional on X.                                             *)
(* 2. STABLE DIVISORS. Let ig be a set of inertial maps of the covering      *)
(*    (curve_cover_automorphism with the identities, FLT/                    *)
(*    mg_cover_group_defs.ml). If every nonzero element of v fixed by ig is  *)
(*    a unit times a power of pv, and a function f fixed by ig has the       *)
(*    absolute value of t1 e at the places of the annulus e, then L_e(d) is  *)
(*    an integer multiple of log abv pv for every divisor d that ig maps to  *)
(*    itself (CURVE_COVER_ORBITS_OF_FUNCTION; the product of the values of   *)
(*    f at the places of d is fixed by ig: CURVE_COVER_ORBIT_SUM): this is   *)
(*    the clause CURVE_COVER_GROUP_ORBITS of curve_cover_group               *)
(*    (CURVE_COVER_ORBITS_OF_FUNCTIONS, CURVE_COVER_ORBITS_OF_PARAMETERS).   *)
(*    Under that clause tau of a stable divisor is an integral linear form   *)
(*    (CURVE_COVER_TAU_STABLE), and with the clause CURVE_COVER_GROUP_       *)
(*    DESCENT every class of J fixed by ig has a divisor whose tau is the    *)
(*    real form of a functional of the dual of X (CURVE_COVER_FIXED_CLASS_   *)
(*    TAU).                                                                  *)
(* 3. THE COMPONENT MAP (curve_cover_component), from classes into the       *)
(*    component group: the class x goes to the union of the classes          *)
(*    character_component_proj E wd ph over the divisors d of x and the      *)
(*    functionals ph of the dual of X with real_of_int (ph c) = tau d c on   *)
(*    X. No divisor is chosen; the value is the class of ph for every such   *)
(*    d and ph (CURVE_COVER_COMPONENT), it lies in the component group and   *)
(*    is multiplicative (CURVE_COVER_COMPONENT_IN_GROUP, _MUL), and it is    *)
(*    the identity exactly when the class is good (CURVE_COVER_COMPONENT_    *)
(*    EQ_ID). CURVE_COVER_COMPONENT_HOMOMORPHISM: under the clauses          *)
(*    _INERTIAL, _DESCENT and _ORBITS of curve_cover_group the component     *)
(*    map is a group homomorphism from the classes of J fixed by ig into     *)
(*    the component group, and its kernel is the good classes.               *)
(*    CURVE_COVER_COMPONENT_SURJECTIVE: it is onto if ig fixes a place of    *)
(*    each chart domain and, on every annulus of width at least 2, a place   *)
(*    of depth 1 (CURVE_COVER_COMPONENT_ANNULUS_PLACE, _CHART_PLACES give    *)
(*    the components of the differences of such places).                     *)
(*    CURVE_COVER_GROUP_COMPONENT: both for a curve_cover_group.             *)
(* 4. A POWER OF EVERY FIXED CLASS IS GOOD. For a common multiple n of the   *)
(*    widths, n not 0, and c = n * (the sum over e of n DIV wd e): c is not  *)
(*    0 and x^c is good for every class x of J fixed by ig, of any order     *)
(*    (CURVE_COVER_WIDTH_MULTIPLE_NONZERO, CURVE_COVER_FIXED_CLASS_POW_      *)
(*    GOOD; from the clauses _DESCENT and _ORBITS alone);                    *)
(*    CURVE_COVER_FIXED_TORSION_POW_GOOD is the same with one exponent for   *)
(*    all orders. A common multiple of the widths alone does not serve:      *)
(*    with the widths 2 and 3 the component group is cyclic of order 5.      *)
(* 5. TAU ON ALL CLASSES (curve_cover_class_tau), with values in             *)
(*    character_real_quotient E wd, the real functions on X modulo the real  *)
(*    forms of the Gram functionals: the class x goes to the class of tau d  *)
(*    for every divisor d of degree 0 of x (CURVE_COVER_CLASS_TAU).          *)
(*    CURVE_COVER_CLASS_TAU_HOMOMORPHISM: it is a group homomorphism on the  *)
(*    whole of J, and its kernel is the good classes. For a class with       *)
(*    integral tau the value is the image of the component of the class      *)
(*    under ph |-> real_of_int o ph (CURVE_COVER_CLASS_TAU_COMPONENT).       *)
(*                                                                           *)
(* GENERAL LEMMAS (no covering in them).                                     *)
(* RESTRICTION_IN_CHARACTER_LATTICE, WIDTH_PAIRING_RESTRICTION,              *)
(* CHARACTER_LATTICE_GRAM_OF_SLOPES, CHARACTER_LATTICE_SLOPES_OF_GRAM        *)
(* (slopes and the Gram form), CHARACTER_LATTICE_GRAM_MULTIPLE,              *)
(* _GRAM_MULTIPLE_NONZERO (a multiple of every integral form on the lattice  *)
(* is a Gram form). CHARACTER_COMPONENT_PROJ_EPIMORPHISM,                    *)
(* CHARACTER_LATTICE_DUAL_EQ_RESTRICTION, _DUAL_DIV, _DUAL_POW, _DUAL_COORD, *)
(* CHARACTER_COMPONENT_PROJ_EQ (two functionals have one class exactly when  *)
(* they differ by a Gram functional), CHARACTER_COMPONENT_PROJ_WIDTH_COORD,  *)
(* CHARACTER_COMPONENT_GROUP_POW_EQ_ID (the exponent n * sum of n DIV w e    *)
(* kills the component group). character_real_quotient with                  *)
(* CHARACTER_GRAM_SUBGROUP, CHARACTER_LATTICE_DUAL_REAL_HOMOMORPHISM,        *)
(* CHARACTER_GRAM_REAL_NORMAL_SUBGROUP, CHARACTER_REAL_QUOTIENT_COSET_EQ     *)
(* (the real functions on the lattice modulo the Gram functionals).          *)
(* VALUATION_STABLE_PRODUCT_LOG (a family of elements of a valued field that *)
(* a set of symmetries permutes). CURVE_PIC0_FIXED_SUBGROUP,                 *)
(* CURVE_PIC0_STABLE_DIVISOR_CLASS, CURVE_PLACE_DIFFERENCE_STABLE (classes   *)
(* and divisors fixed by semilinear automorphisms).                          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines (num on top,   *)
(* then real, then int) and restores the interface and type_invention_error  *)
(* at its end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 62 theorems of this file are kept.  *)

let mg_cover_comp_saved_tie = !type_invention_error;;
(* The needs lines. The first two are read as in a fresh load of             *)
(* FLT/mg_cover_keraut.ml, the third reads one file more, which pins         *)
(* its own priorities; the files that the fourth line reads beyond them      *)
(* (the component group of FLT/ribbon.ml and its lemmas) are read            *)
(* under the numeral priorities of their own fresh load: num on top, then    *)
(* real, then int.                                                           *)
type_invention_error := false;;
needs "FLT/mg_cover_group.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_ker.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_k0.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/crossingcoord.ml";;
type_invention_error := true;;

let mg_cover_comp_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The character lattice of a finite set s (the integer vectors of sum 0 on  *)
(* s) and the width pairing: the restriction of a function to s lies in the  *)
(* lattice exactly when its sum is 0, and the pairing does not see the       *)
(* values outside s.                                                         *)
(* ------------------------------------------------------------------------- *)

let RESTRICTION_IN_CHARACTER_LATTICE = prove
 (`!(s:K->bool) (f:K->int).
        FINITE s
        ==> (RESTRICTION s f IN character_lattice s <=> isum s f = &0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[IN_CHARACTER_LATTICE; IN_FREE_MODULE_INTEGER_RING;
               REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
               ISUM_RESTRICTION]);;

let WIDTH_PAIRING_RESTRICTION = prove
 (`!(s:K->bool) (w:K->num) (f:K->int) (c:K->int).
        width_pairing s w (RESTRICTION s f) c = width_pairing s w f c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[width_pairing] THEN
  MATCH_MP_TAC ISUM_EQ THEN SIMP_TAC[RESTRICTION_DEFINED]);;

(* ------------------------------------------------------------------------- *)
(* Slopes and the Gram form. Let r e be real numbers and d2 an integer. If   *)
(* r e = kap + w e * b e with integers b e of sum - d2, then the form        *)
(*   c |-> sum over s of c e * r e + d2 * w i * c i   (i a point of s)       *)
(* is, on the lattice, the width pairing with the vector b + d2 [e = i],     *)
(* which lies in the lattice.                                                *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_LATTICE_GRAM_OF_SLOPES = prove
 (`!(s:K->bool) i (w:K->num) (r:K->real) (b:K->int) kap d2.
        FINITE s /\ i IN s /\
        (!e. e IN s ==> r e = kap + &(w e) * real_of_int(b e)) /\
        isum s b = --d2
        ==> RESTRICTION s (\e. b e + (if e = i then d2 else &0)) IN
            character_lattice s /\
            !c. c IN character_lattice s
                ==> sum s (\e. real_of_int(c e) * r e) +
                    real_of_int(d2 * &(w i) * c i) =
                    real_of_int
                     (width_pairing s w
                       (RESTRICTION s
                         (\e. b e + (if e = i then d2 else &0))) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[WIDTH_PAIRING_RESTRICTION] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION_IN_CHARACTER_LATTICE; ISUM_ADD; ISUM_DELTA;
                 ETA_AX] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `c:K->int` THEN REWRITE_TAC[IN_CHARACTER_LATTICE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `width_pairing s w (\e. b e + (if e = i then d2 else &0)) (c:K->int) =
    isum s (\e:K. &(w e) * b e * c e) + &(w i) * d2 * c i`
  SUBST1_TAC THENL
   [REWRITE_TAC[width_pairing] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `isum s (\e:K. &(w e) * b e * c e +
                    (if e = i then &(w i) * d2 * c i else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[ISUM_ADD; ISUM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum s (\e:K. real_of_int(c e)) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_isum; ETA_AX] THEN
    ASM_REWRITE_TAC[int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum s (\e:K. real_of_int(c e) * r e) =
    kap * sum s (\e. real_of_int(c e)) +
    sum s (\e. &(w e) * real_of_int(b e) * real_of_int(c e))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_LMUL; GSYM SUM_ADD] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `e:K` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_isum] THEN
  REAL_ARITH_ALPHA_TAC);;

(* ------------------------------------------------------------------------- *)
(* Conversely: if the form is the width pairing with a vector z of the       *)
(* lattice, then r e = kap + w e * b e with b = z - d2 [e = i], of sum       *)
(* - d2 (the form is evaluated at the vectors [e] - [i]).                    *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_LATTICE_SLOPES_OF_GRAM = prove
 (`!(s:K->bool) i (w:K->num) (r:K->real) (z:K->int) d2.
        FINITE s /\ i IN s /\ z IN character_lattice s /\
        (!c. c IN character_lattice s
             ==> sum s (\e. real_of_int(c e) * r e) +
                 real_of_int(d2 * &(w i) * c i) =
                 real_of_int(width_pairing s w z c))
        ==> ?b kap. (!e. e IN s
                         ==> r e = kap + &(w e) * real_of_int(b e)) /\
                    isum s b = --d2`,
  REPEAT GEN_TAC THEN INTRO_TAC "fin ins zin hyp" THEN
  EXISTS_TAC `\e:K. (z:K->int) e - (if e = i then d2 else &0)` THEN
  EXISTS_TAC `(r:K->real) i - &(w i) * real_of_int((z:K->int) i - d2)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    USE_THEN "zin" (STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [IN_CHARACTER_LATTICE]) THEN
    ASM_SIMP_TAC[ISUM_SUB; ISUM_DELTA; ETA_AX] THEN INT_ARITH_TAC] THEN
  X_GEN_TAC `e:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `e:K = i` THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(i:K = e)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
  ABBREV_TAC
   `c:K->int =
    RESTRICTION s
     (\j. (if j = e then &1 else &0) - (if j = i then &1 else &0))` THEN
  SUBGOAL_THEN `(c:K->int) IN character_lattice s` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[RESTRICTION_IN_CHARACTER_LATTICE; ISUM_SUB; ISUM_DELTA] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:K. j IN s
          ==> (c:K->int) j =
              (if j = e then &1 else &0) - (if j = i then &1 else &0)`
  (LABEL_TAC "cv") THENL
   [EXPAND_TAC "c" THEN SIMP_TAC[RESTRICTION_DEFINED]; ALL_TAC] THEN
  USE_THEN "hyp" (MP_TAC o C MATCH_MP
    (ASSUME `(c:K->int) IN character_lattice s`)) THEN
  SUBGOAL_THEN `sum s (\j:K. real_of_int(c j) * r j) = r e - r i`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `sum s (\j:K. (if j = e then r e else &0) -
                   (if j = i then r i else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "cv" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(j:K) IN s`)]) THEN
      REWRITE_TAC[int_sub_th] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[int_of_num_th]) THEN
      REAL_ARITH_TAC;
      ASM_SIMP_TAC[SUM_SUB; SUM_DELTA]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:K->int) i = -- &1` SUBST1_TAC THENL
   [USE_THEN "cv" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(i:K) IN s`)]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `width_pairing s w z (c:K->int) = &(w e) * z e - &(w i) * z i`
  SUBST1_TAC THENL
   [REWRITE_TAC[width_pairing] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `isum s (\j:K. (if j = e then &(w e) * z e else &0) -
                    (if j = i then &(w i) * z i else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "cv" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(j:K) IN s`)]) THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      INT_ARITH_TAC;
      ASM_SIMP_TAC[ISUM_SUB; ISUM_DELTA]];
    ALL_TAC] THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_neg_th; int_of_num_th] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A multiple of every integral form on the lattice is a Gram form. For a    *)
(* common multiple n of the widths and sm = the sum over s of n DIV w e,     *)
(* the form (n * sm) * (sum of a e * c e) is the width pairing with the      *)
(* vector z e = (n DIV w e) * (sm * a e - kp), kp = the sum of               *)
(* (n DIV w e) * a e; that vector has sum 0. The number n * sm is not 0      *)
(* when s is not empty.                                                      *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_LATTICE_GRAM_MULTIPLE = prove
 (`!(s:K->bool) (w:K->num) n (a:K->int).
        FINITE s /\ ~(n = 0) /\ (!e. e IN s ==> w e divides n)
        ==> ?z. z IN character_lattice s /\
                !c. c IN character_lattice s
                    ==> &(n * nsum s (\e. n DIV w e)) *
                        isum s (\e. a e * c e) =
                        width_pairing s w z c`,
  REPEAT GEN_TAC THEN INTRO_TAC "fin n0 dv" THEN
  ABBREV_TAC `sm = nsum s (\e:K. n DIV w e)` THEN
  ABBREV_TAC `kp = isum s (\e:K. &(n DIV w e) * a e)` THEN
  EXISTS_TAC
   `RESTRICTION s (\e:K. &(n DIV w e) * (&sm * (a:K->int) e - kp))` THEN
  ASM_SIMP_TAC[RESTRICTION_IN_CHARACTER_LATTICE;
               WIDTH_PAIRING_RESTRICTION] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `isum s (\e:K. &sm * (&(n DIV w e) * a e) - kp * &(n DIV w e))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL] THEN
      ASM_SIMP_TAC[GSYM REAL_OF_NUM_ISUM] THEN CONV_TAC INT_RING];
    ALL_TAC] THEN
  X_GEN_TAC `c:K->int` THEN REWRITE_TAC[IN_CHARACTER_LATTICE] THEN
  STRIP_TAC THEN REWRITE_TAC[width_pairing] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `isum s (\e:K. (&n * &sm) * (a e * c e) - (&n * kp) * c e)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL; ETA_AX] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `&n:int = &(w(e:K)) * &(n DIV w e)` SUBST1_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_EQ] THEN
    USE_THEN "dv" (MP_TAC o C MATCH_MP (ASSUME `(e:K) IN s`)) THEN
    REWRITE_TAC[DIVIDES_DIV_MULT] THEN MESON_TAC[MULT_SYM];
    CONV_TAC INT_RING]);;

let CHARACTER_LATTICE_GRAM_MULTIPLE_NONZERO = prove
 (`!(s:K->bool) (w:K->num) n.
        FINITE s /\ ~(s = {}) /\ ~(n = 0) /\ (!e. e IN s ==> w e divides n)
        ==> ~(n * nsum s (\e. n DIV w e) = 0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fin ne n0 dv" THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_SIMP_TAC[NSUM_EQ_0_IFF] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  USE_THEN "ne" (X_CHOOSE_TAC `e:K` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC `e:K` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "dv" (MP_TAC o C MATCH_MP (ASSUME `(e:K) IN s`)) THEN
  REWRITE_TAC[DIVIDES_DIV_MULT] THEN
  ASM_CASES_TAC `n DIV w(e:K) = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The component group of FLT/ribbon.ml (the dual of the character           *)
(* lattice modulo the Gram functionals) and its quotient map: the quotient   *)
(* map is a group epimorphism, and two functionals have the same class       *)
(* exactly when they differ by a Gram functional.                            *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_COMPONENT_PROJ_EPIMORPHISM = prove
 (`!(s:K->bool) (w:K->num).
        FINITE s
        ==> group_epimorphism
             (FST(dual_module integer_ring
                   (submodule_generated integer_ring
                      (free_module integer_ring s) (character_lattice s))),
              FST(character_component_group s w))
             (character_component_proj s w)`,
  let me = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
          module_epimorphism r (M,N) f <=>
          module_homomorphism r (M,N) f /\ group_epimorphism (FST M,FST N) f`,
    REWRITE_TAC[FORALL_PAIR_THM; module_epimorphism]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:K->bool`; `w:K->num`]
    MODULE_EPIMORPHISM_CHARACTER_COMPONENT_PROJ) THEN
  ASM_REWRITE_TAC[me] THEN SIMP_TAC[]);;

let CHARACTER_LATTICE_DUAL_EQ_RESTRICTION = prove
 (`!(s:K->bool) q (f:(K->int)->int).
        FINITE s /\
        q IN group_carrier(FST(dual_module integer_ring
               (submodule_generated integer_ring
                  (free_module integer_ring s) (character_lattice s))))
        ==> (q = RESTRICTION (character_lattice s) f <=>
             !c. c IN character_lattice s ==> q c = f c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `module integer_ring
     (submodule_generated integer_ring (free_module integer_ring (s:K->bool))
        (character_lattice s))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_DUAL_MODULE; CHARACTER_LATTICE_SUBMODULE_GENERATED] THEN
  REWRITE_TAC[IN_EXTENSIONAL] THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN SIMP_TAC[RESTRICTION_DEFINED];
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `c:K->int` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let CHARACTER_LATTICE_DUAL_DIV = prove
 (`!(s:K->bool) ph ph' c.
        FINITE s /\
        ph IN group_carrier(FST(dual_module integer_ring
                (submodule_generated integer_ring
                   (free_module integer_ring s) (character_lattice s)))) /\
        ph' IN group_carrier(FST(dual_module integer_ring
                 (submodule_generated integer_ring
                    (free_module integer_ring s) (character_lattice s)))) /\
        c IN character_lattice s
        ==> group_div
             (FST(dual_module integer_ring
                   (submodule_generated integer_ring
                      (free_module integer_ring s) (character_lattice s))))
             ph ph' c =
            ph c - ph' c`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `sb = submodule_generated integer_ring
           (free_module integer_ring (s:K->bool)) (character_lattice s)` THEN
  SUBGOAL_THEN
   `module integer_ring (sb:(K->int)group#(int->(K->int)->K->int)) /\
    c IN group_carrier(FST sb)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sb" THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE;
                 CHARACTER_LATTICE_SUBMODULE_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(dual_module integer_ring
          (sb:(K->int)group#(int->(K->int)->K->int)))`;
    `ph':(K->int)->int`] GROUP_MUL_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o C AP_THM `c:K->int`) THEN
  REWRITE_TAC[group_div] THEN
  ASM_SIMP_TAC[DUAL_MODULE_APPLY; INTEGER_RING] THEN INT_ARITH_TAC);;

let CHARACTER_COMPONENT_PROJ_EQ = prove
 (`!(s:K->bool) (w:K->num) ph ph'.
        FINITE s /\
        ph IN group_carrier(FST(dual_module integer_ring
                (submodule_generated integer_ring
                   (free_module integer_ring s) (character_lattice s)))) /\
        ph' IN group_carrier(FST(dual_module integer_ring
                 (submodule_generated integer_ring
                    (free_module integer_ring s) (character_lattice s))))
        ==> (character_component_proj s w ph =
             character_component_proj s w ph' <=>
             ?z. z IN character_lattice s /\
                 !c. c IN character_lattice s
                     ==> ph c = ph' c + width_pairing s w z c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{RESTRICTION (character_lattice s) (\y. width_pairing (s:K->bool) w x y)
     |x| x IN character_lattice s}
    subgroup_of
    FST(dual_module integer_ring
         (submodule_generated integer_ring
            (free_module integer_ring s) (character_lattice s)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:K->bool`; `w:K->num`; `character_lattice(s:K->bool)`]
      SUBMODULE_WIDTH_PAIRING_DUAL_IMAGE) THEN
    ASM_SIMP_TAC[SUBMODULE_CHARACTER_LATTICE; GSYM SIMPLE_IMAGE] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
     [`integer_ring`;
      `FST(dual_module integer_ring
            (submodule_generated integer_ring
               (free_module integer_ring (s:K->bool))
               (character_lattice s)))`;
      `SND(dual_module integer_ring
            (submodule_generated integer_ring
               (free_module integer_ring (s:K->bool))
               (character_lattice s)))`]
      SUBMODULE_IMP_SUBGROUP)));
    ALL_TAC] THEN
  REWRITE_TAC[character_component_proj] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`s:K->bool`;
    `group_div
      (FST(dual_module integer_ring
            (submodule_generated integer_ring
               (free_module integer_ring (s:K->bool))
               (character_lattice s)))) ph ph'`;
    `\y:K->int. width_pairing s w x y`]
    CHARACTER_LATTICE_DUAL_EQ_RESTRICTION) THEN
  ASM_SIMP_TAC[GROUP_DIV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CHARACTER_LATTICE_DUAL_DIV] THEN
  REWRITE_TAC[INT_ARITH `a - b:int = c <=> a = b + c`]);;

(* ------------------------------------------------------------------------- *)
(* The exponent of the component group: for a common multiple n of the       *)
(* widths, n * (the sum over s of n DIV w e) kills the component group. (A   *)
(* common multiple of the widths alone does not: for the widths 2 and 3 the  *)
(* group is cyclic of order 5.)                                              *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_LATTICE_DUAL_POW = prove
 (`!(s:K->bool) ph n c.
        FINITE s /\
        ph IN group_carrier(FST(dual_module integer_ring
                (submodule_generated integer_ring
                   (free_module integer_ring s) (character_lattice s)))) /\
        c IN character_lattice s
        ==> group_pow
             (FST(dual_module integer_ring
                   (submodule_generated integer_ring
                      (free_module integer_ring s) (character_lattice s))))
             ph n c =
            &n * ph c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `sb = submodule_generated integer_ring
           (free_module integer_ring (s:K->bool)) (character_lattice s)` THEN
  SUBGOAL_THEN
   `module integer_ring (sb:(K->int)group#(int->(K->int)->K->int)) /\
    c IN group_carrier(FST sb)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sb" THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE;
                 CHARACTER_LATTICE_SUBMODULE_GENERATED];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[group_pow; DUAL_MODULE_APPLY; INTEGER_RING;
               GSYM INT_OF_NUM_SUC] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A family of elements of a valued field that a set of symmetries permutes. *)
(* Let k be a field with an absolute value abv and unit ball v, zs a set of  *)
(* symmetries, each acting on k by a ring homomorphism ta z and on the       *)
(* index set t by a one to one map u z, and let every nonzero element of v   *)
(* that all ta z fix be a unit times a power of pv. If a i (i in t) are      *)
(* nonzero elements of v with                                                *)
(* ta z (a i) = a (u z i), and the exponents ex i are constant along u z,    *)
(* then the sum over t of ex i * log abv (a i) is a multiple of log abv pv   *)
(* by a natural number: the product of the (a i)^(ex i) is fixed.            *)
(* ------------------------------------------------------------------------- *)

let VALUATION_STABLE_PRODUCT_LOG = prove
 (`!(k:A ring) v (abv:A->real) pv (zs:G->bool) (ta:G->A->A) (u:G->K->K)
    (t:K->bool) (a:K->A) (ex:K->num).
        field k /\ absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        (!x. x IN v ==> x IN ring_carrier k) /\
        pv IN ring_carrier k /\ &0 < abv pv /\
        (!z. z IN zs ==> ring_homomorphism (k,k) (ta z)) /\
        (!c. c IN v /\ ~(c = ring_0 k) /\ (!z. z IN zs ==> ta z c = c)
             ==> ?j w. w IN v /\ ~(w = ring_0 k) /\ ring_inv k w IN v /\
                       c = ring_mul k w (ring_pow k pv j)) /\
        FINITE t /\
        (!i. i IN t
             ==> a i IN ring_carrier k /\ &0 < abv(a i) /\ abv(a i) <= &1) /\
        (!z i. z IN zs /\ i IN t
               ==> u z i IN t /\ ta z (a i) = a(u z i) /\
                   ex(u z i) = ex i) /\
        (!z i i'. z IN zs /\ i IN t /\ i' IN t /\ u z i = u z i' ==> i = i')
        ==> ?j. sum t (\i. &(ex i) * log(abv(a i))) = &j * log(abv pv)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fk av ub vc pc pp hom base fin ai sym inj" THEN
  ABBREV_TAC
   `pr = ring_product k t (\i:K. ring_pow k ((a:K->A) i) (ex i))` THEN
  SUBGOAL_THEN `(pr:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "pr" THEN REWRITE_TAC[RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(abv:A->real) pr = product t (\i:K. abv((a:K->A) i) pow (ex i))`
  (LABEL_TAC "apr") THENL
   [EXPAND_TAC "pr" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `abv:A->real`;
      `\i:K. ring_pow k ((a:K->A) i) (ex i)`; `t:K->bool`]
      ABSOLUTE_VALUE_RING_PRODUCT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_NONTRIVIAL; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (abv:A->real) pr /\ abv pr <= &1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "apr" SUBST1_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_POS_LT THEN ASM_SIMP_TAC[REAL_POW_LT];
      MATCH_MP_TAC PRODUCT_LE_1 THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(pr:A = ring_0 k) /\ pr IN v` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `&0 < (abv:A->real) (ring_0 k)` THEN
      USE_THEN "av" (fun th ->
        REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 th; REAL_LT_REFL]);
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:G. z IN zs ==> (ta z:A->A) pr = pr` ASSUME_TAC THENL
   [X_GEN_TAC `z:G` THEN DISCH_TAC THEN EXPAND_TAC "pr" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `k:A ring`; `(ta:G->A->A) z`; `t:K->bool`; `a:K->A`;
      `ex:K->num`] RING_HOMOMORPHISM_PRODUCT_POW) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_product k (IMAGE ((u:G->K->K) z) t)
        (\i:K. ring_pow k ((a:K->A) i) (ex i))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `(u:G->K->K) z`;
        `\i:K. ring_pow k ((a:K->A) i) (ex i)`; `t:K->bool`]
        RING_PRODUCT_IMAGE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
        MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  USE_THEN "base" (MP_TAC o SPEC `pr:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `w:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pj")))))) THEN
  EXISTS_TAC `j:num` THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) w = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `w:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `log((abv:A->real) pr) = &j * log(abv pv)`
  (SUBST1_TAC o SYM) THENL
   [USE_THEN "pj" SUBST1_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW;
                 FIELD_NONTRIVIAL; REAL_MUL_LID; LOG_POW];
    REMOVE_THEN "pj" (K ALL_TAC)] THEN
  USE_THEN "apr" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\i:K. (abv:A->real)((a:K->A) i) pow (ex i)`; `t:K->bool`]
   LOG_PRODUCT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_POW THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classes of Pic0 fixed by a set of semilinear automorphisms form a     *)
(* subgroup.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_FIXED_SUBGROUP = prove
 (`!k l (h:A->B) (ig:(B->B)#(A->A)->bool).
        field_extension (k,l) h /\
        (!sg tg. (sg,tg) IN ig
                 ==> ring_automorphism l sg /\ ring_automorphism k tg /\
                     (!c. c IN ring_carrier k ==> sg(h c) = h(tg c)))
        ==> {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                 !sg tg. (sg,tg) IN ig
                         ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x}
            subgroup_of curve_pic0 (k,l) h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
            ==> group_homomorphism
                 (curve_pic0 (k,l) (h:A->B),curve_pic0 (k,l) h)
                 (IMAGE (frag_extend (frag_of o IMAGE sg)))`
  (LABEL_TAC "hom") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_PIC0_IMAGE_HOMOMORPHISM THEN
    EXISTS_TAC `tg:A->A` THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    REPEAT STRIP_TAC THEN
    USE_THEN "hom" (MP_TAC o C MATCH_MP
      (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
    REWRITE_TAC[group_homomorphism] THEN SIMP_TAC[];
    X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV] THEN REPEAT STRIP_TAC THEN
    USE_THEN "hom" (MP_TAC o C MATCH_MP
      (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
    MAP_EVERY X_GEN_TAC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT STRIP_TAC THEN
    USE_THEN "hom" (MP_TAC o C MATCH_MP
      (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
    REWRITE_TAC[group_homomorphism] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th])]);;

(* ========================================================================= *)
(* 1. THE MAP TAU ON DIVISORS.                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The unit of the widths: 0 < abv pv < 1, and the modulus of the annulus e  *)
(* has log abv (q e) = wd e * log abv pv with wd e > 0.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_WIDTH_LOG = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> &0 < abv pv /\ abv pv < &1 /\ log(abv pv) < &0 /\
         !e. e < m
             ==> 0 < wd e /\ log(abv(q e)) = &(wd e) * log(abv pv)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 5 c; el 6 c; el 7 c; el 8 c; el 9 c]) THEN
  FIRST_ASSUM(fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 0 c) THEN LABEL_TAC "vc" (el 13 c)) THEN
  SUBGOAL_THEN `pv IN ring_carrier (k:A ring)` ASSUME_TAC THENL
   [USE_THEN "vc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (abv:A->real) pv /\ abv pv < &1` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `pv:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `log((abv:A->real) pv) < &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(abv:A->real) pv`; `&1`] LOG_MONO_LT_IMP) THEN
    ASM_REWRITE_TAC[LOG_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(el 3 (CONJUNCTS(MP (SPEC `e:num`
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_MODULUS th))
    (ASSUME `(e:num) < m`))))) THEN
  FIRST_ASSUM(fun th -> MP_TAC(el 4 (CONJUNCTS(MP (SPEC `e:num`
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th))
    (ASSUME `(e:num) < m`))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "qe"))))) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "vc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) u = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `u:A`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real)(q(e:num)) = abv pv pow (wd e)`
  ASSUME_TAC THENL
   [USE_THEN "qe" SUBST1_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW;
                 FIELD_NONTRIVIAL; REAL_MUL_LID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`] THEN DISCH_TAC THEN
    UNDISCH_TAC `(abv:A->real)(q(e:num)) < &1` THEN
    ASM_REWRITE_TAC[real_pow; REAL_LT_REFL];
    ASM_SIMP_TAC[LOG_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The map tau: for a divisor d and an integer vector c on the crossings,    *)
(*   tau d c = the sum over e < m of c e * (L_e(d) / log abv pv)             *)
(*             + deg (red_2 d) * wd 0 * c 0,                                 *)
(* L_e(d) the logarithmic sum of d along the annulus e. L_e(d) / log abv pv  *)
(* is the depth mass of d on the annulus e, in units of the depth of pv      *)
(* (CURVE_COVER_TAU_DEPTH). The last term counts a place of the second       *)
(* chart as a place that has crossed the annulus 0 completely.               *)
(* ------------------------------------------------------------------------- *)

let curve_cover_tau = new_definition
 `curve_cover_tau (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real,pv:A) (fb:C ring,s:A->C)
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (m:num) (adom:num->(B->bool)->bool,t1:num->B,wd:num->num)
        (d:(B->bool)frag) (c:num->int) =
        sum {e | e < m}
            (\e. real_of_int(c e) *
                 (sum {P | P IN frag_support d /\ P IN adom e}
                      (\P. real_of_int(dest_frag d P) *
                           log(abv(curve_eval (k,l) h P (t1 e)))) /
                  log(abv pv))) +
        real_of_int
         (curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
            (curve_chart_reduction (dom2,pm2) d) * &(wd 0) * c 0)`;;

(* ------------------------------------------------------------------------- *)
(* tau is additive in the divisor (no hypothesis).                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TAU_ADD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s dom2 pm2 m adom t1 wd d d' c.
        curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
          (adom,t1,wd) (frag_add d d') c =
        curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
          (adom,t1,wd) d c +
        curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
          (adom,t1,wd) d' c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_tau; FRAG_WEIGHT_ADD; CURVE_CHART_REDUCTION_ADD;
              CURVE_DIVISOR_DEGREE_ADD] THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; REAL_ADD_LDISTRIB] THEN
  SIMP_TAC[SUM_ADD; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th] THEN
  REAL_ARITH_ALPHA_TAC);;

let CURVE_COVER_TAU_SUB = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s dom2 pm2 m adom t1 wd d d' c.
        curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
          (adom,t1,wd) (frag_sub d d') c =
        curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
          (adom,t1,wd) d c -
        curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
          (adom,t1,wd) d' c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_tau; FRAG_WEIGHT_SUB; CURVE_CHART_REDUCTION_SUB;
              CURVE_DIVISOR_DEGREE_SUB] THEN
  REWRITE_TAC[real_div; REAL_SUB_RDISTRIB; REAL_SUB_LDISTRIB] THEN
  SIMP_TAC[SUM_SUB; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th] THEN
  REAL_ARITH_ALPHA_TAC);;

let CURVE_COVER_TAU_CMUL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s dom2 pm2 m adom t1 wd n d c.
        curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
          (adom,t1,wd) (frag_cmul n d) c =
        real_of_int n *
        curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
          (adom,t1,wd) d c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_tau; FRAG_WEIGHT_CMUL; CURVE_CHART_REDUCTION_CMUL;
              CURVE_DIVISOR_DEGREE_CMUL] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; int_mul_th; int_of_num_th] THEN
  BINOP_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[real_div] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_ALPHA_TAC;
    REAL_ARITH_ALPHA_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE SLOPE LAW. If the logarithmic sums of d are lam + b e * log abv (q e) *)
(* with integers b e of sum - deg (red_2 d) (the two conditions of the       *)
(* kernel theorem CURVE_COVER_KERNEL), then tau d is, on the character       *)
(* lattice, the width pairing with the vector b + deg (red_2 d) [e = 0],     *)
(* and that vector lies in the lattice. The widths enter through             *)
(* log abv (q e) = wd e * log abv pv, and nowhere else.                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TAU_OF_SLOPES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d b lam.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!e. e < m
          ==> sum {P | P IN frag_support d /\ P IN adom e}
                  (\P. real_of_int(dest_frag d P) *
                       log(abv(curve_eval (k,l) h P (t1 e)))) =
              lam + real_of_int(b e) * log(abv(q e))) /\
     isum {e | e < m} b =
     --(curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
          (curve_chart_reduction (dom2,pm2) d))
     ==> RESTRICTION {e | e < m}
          (\e. b e +
               (if e = 0
                then curve_divisor_degree
                       (subfield_generated fb (IMAGE s v),fb) I
                       (curve_chart_reduction (dom2,pm2) d)
                else &0)) IN
         character_lattice {e | e < m} /\
         !c. c IN character_lattice {e | e < m}
             ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                   (adom,t1,wd) d c =
                 real_of_int
                  (width_pairing {e | e < m} wd
                    (RESTRICTION {e | e < m}
                      (\e. b e +
                           (if e = 0
                            then curve_divisor_degree
                                   (subfield_generated fb (IMAGE s v),fb) I
                                   (curve_chart_reduction (dom2,pm2) d)
                            else &0))) c)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov sl sm" THEN
  USE_THEN "cov" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_WIDTH_LOG th) in
    LABEL_TAC "lp" (el 2 c) THEN LABEL_TAC "wl" (el 3 c)) THEN
  USE_THEN "cov" (ASSUME_TAC o el 0 o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  MP_TAC(ISPECL
   [`{e:num | e < m}`; `0`; `wd:num->num`;
    `\e:num. sum {P | P IN frag_support d /\ P IN adom e}
                 (\P:B->bool. real_of_int(dest_frag d P) *
                      log((abv:A->real)(curve_eval (k,l) (h:A->B) P
                                          (t1 e)))) /
             log(abv pv)`;
    `b:num->int`; `lam / log((abv:A->real) pv)`;
    `curve_divisor_degree
      (subfield_generated (fb:C ring) (IMAGE (s:A->C) v),fb) I
      (curve_chart_reduction (dom2,pm2) (d:(B->bool)frag))`]
    CHARACTER_LATTICE_GRAM_OF_SLOPES) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "sl" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(e:num) < m`)]) THEN
    USE_THEN "wl" (fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
      (ASSUME `(e:num) < m`))]) THEN
    SUBGOAL_THEN `~(log((abv:A->real) pv) = &0)` MP_TAC THENL
     [USE_THEN "lp" MP_TAC THEN REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    REWRITE_TAC[curve_cover_tau] THEN DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Slopes exist exactly when tau is a Gram functional: d satisfies the two   *)
(* conditions of the kernel theorem for some b and lam if and only if tau d  *)
(* is the width pairing with a vector of the character lattice.              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TAU_SLOPES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> ((?b lam.
             (!e. e < m
                  ==> sum {P | P IN frag_support d /\ P IN adom e}
                          (\P. real_of_int(dest_frag d P) *
                               log(abv(curve_eval (k,l) h P (t1 e)))) =
                      lam + real_of_int(b e) * log(abv(q e))) /\
             isum {e | e < m} b =
             --(curve_divisor_degree (subfield_generated fb (IMAGE s v),fb) I
                  (curve_chart_reduction (dom2,pm2) d))) <=>
          (?z. z IN character_lattice {e | e < m} /\
               !c. c IN character_lattice {e | e < m}
                   ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                         (adom,t1,wd) d c =
                       real_of_int(width_pairing {e | e < m} wd z c)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov" THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:num->int` (X_CHOOSE_THEN `lam:real`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL CURVE_COVER_TAU_OF_SLOPES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      EXISTS_TAC (rand(rator(concl(CONJUNCT1 th)))) THEN ACCEPT_TAC th);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->int` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "tz" o REWRITE_RULE[curve_cover_tau]))) THEN
  USE_THEN "cov" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_COVER_WIDTH_LOG th) in
    LABEL_TAC "lp" (el 2 c) THEN LABEL_TAC "wl" (el 3 c)) THEN
  USE_THEN "cov" (ASSUME_TAC o el 0 o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  MP_TAC(ISPECL
   [`{e:num | e < m}`; `0`; `wd:num->num`;
    `\e:num. sum {P | P IN frag_support d /\ P IN adom e}
                 (\P:B->bool. real_of_int(dest_frag d P) *
                      log((abv:A->real)(curve_eval (k,l) (h:A->B) P
                                          (t1 e)))) /
             log(abv pv)`;
    `z:num->int`;
    `curve_divisor_degree
      (subfield_generated (fb:C ring) (IMAGE (s:A->C) v),fb) I
      (curve_chart_reduction (dom2,pm2) (d:(B->bool)frag))`]
    CHARACTER_LATTICE_SLOPES_OF_GRAM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->int` (X_CHOOSE_THEN `kap:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "rk") ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`b:num->int`; `kap * log((abv:A->real) pv)`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "wl" (fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
    (ASSUME `(e:num) < m`))]) THEN
  USE_THEN "rk" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  SUBGOAL_THEN `~(log((abv:A->real) pv) = &0)` MP_TAC THENL
   [USE_THEN "lp" MP_TAC THEN REAL_ARITH_TAC;
    CONV_TAC(ALPHA_CANON_CONV 0) THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The slope law for the divisor of a function f with constant multiples     *)
(* c1 f, c2 f that are regular with nonzero residue on the two charts: the   *)
(* slopes are the orders at the nodes xt e of the residue on the second      *)
(* chart (CURVE_COVER_PRINCIPAL_SLOPES of FLT/mg_cover_ker.ml). So tau       *)
(* of a principal divisor is a Gram functional.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TAU_PRINCIPAL_SLOPES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt f c1 c2 df.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     f IN ring_carrier l /\
     c1 IN ring_carrier k /\ c2 IN ring_carrier k /\
     ring_mul l (h c1) f IN w1 /\
     ~(r1(ring_mul l (h c1) f) = ring_0 fb) /\
     ring_mul l (h c2) f IN w2 /\
     ~(r2(ring_mul l (h c2) f) = ring_0 fb) /\
     df IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     (!P. curve_place (k,l) h P ==> dest_frag df P = curve_ord l P f)
     ==> RESTRICTION {e | e < m}
          (\e. curve_ord fb (xt e) (r2(ring_mul l (h c2) f)) +
               (if e = 0
                then curve_divisor_degree
                       (subfield_generated fb (IMAGE s v),fb) I
                       (curve_chart_reduction (dom2,pm2) df)
                else &0)) IN
         character_lattice {e | e < m} /\
         !c. c IN character_lattice {e | e < m}
             ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                   (adom,t1,wd) df c =
                 real_of_int
                  (width_pairing {e | e < m} wd
                    (RESTRICTION {e | e < m}
                      (\e. curve_ord fb (xt e) (r2(ring_mul l (h c2) f)) +
                           (if e = 0
                            then curve_divisor_degree
                                   (subfield_generated fb (IMAGE s v),fb) I
                                   (curve_chart_reduction (dom2,pm2) df)
                            else &0))) c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_COVER_PRINCIPAL_SLOPES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ps")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "pd"))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `df:(B->bool)frag`;
    `\e:num. curve_ord (fb:C ring) (xt e)
               ((r2:B->C)(ring_mul l ((h:A->B) c2) f))`;
    `log((abv:A->real) c1) - log(abv c2)`]
    CURVE_COVER_TAU_OF_SLOPES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "ps" (fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
        (ASSUME `(e:num) < m`))]);
      USE_THEN "pd" SUBST1_TAC THEN REWRITE_TAC[INT_NEG_NEG]];
    REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

let CURVE_COVER_TAU_PRINCIPAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt df.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     df IN curve_principal_divisors (k,l) h
     ==> ?z. z IN character_lattice {e | e < m} /\
             !c. c IN character_lattice {e | e < m}
                 ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                       (adom,t1,wd) df c =
                     real_of_int(width_pairing {e | e < m} wd z c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cov")
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `f:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dfp")))))) THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "cov" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    MAP_EVERY ASSUME_TAC [el 5 ths; el 6 ths]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w1:B->bool`; `r1:B->C`; `f:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                 `s:A->C`; `w2:B->bool`; `r2:B->C`; `f:B`]
    REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `f:B`; `c1:A`; `c2:A`;
    `df:(B->bool)frag`] CURVE_COVER_TAU_PRINCIPAL_SLOPES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC (rand(rator(concl(CONJUNCT1 th)))) THEN ACCEPT_TAC th));;

(* ------------------------------------------------------------------------- *)
(* tau on classes: two divisors of degree 0 with one class have the same     *)
(* tau up to a Gram functional.                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TAU_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d d'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     d' IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     curve_divisor_degree (k,l) h d' = &0 /\
     right_coset
      (free_abelian_group {w | curve_place (k,l) h w})
      (curve_principal_divisors (k,l) h INTER
       {c | curve_divisor_degree (k,l) h c = &0}) d =
     right_coset
      (free_abelian_group {w | curve_place (k,l) h w})
      (curve_principal_divisors (k,l) h INTER
       {c | curve_divisor_degree (k,l) h c = &0}) d'
     ==> ?z. z IN character_lattice {e | e < m} /\
             !c. c IN character_lattice {e | e < m}
                 ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                       (adom,t1,wd) d c =
                     curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                       (adom,t1,wd) d' c +
                     real_of_int(width_pairing {e | e < m} wd z c)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dd de dz dy ce" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `d':(B->bool)frag`] CURVE_PIC0_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`;
    `frag_sub d d':(B->bool)frag`] CURVE_COVER_TAU_PRINCIPAL) THEN
  ASM_REWRITE_TAC[CURVE_COVER_TAU_SUB] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:num->int` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP
    (ASSUME `(c:num->int) IN character_lattice {e | e < m}`)) THEN
  REAL_ARITH_ALPHA_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE KERNEL ON CLASSES, at all widths: the class of a divisor d of degree  *)
(* 0 is good (it has an admissible divisor) if and only if tau d is a Gram   *)
(* functional. This is the kernel theorem CURVE_COVER_GOOD_CLASS_SLOPES,     *)
(* read through the Gram form of the widths.                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TAU_GOOD_CLASS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0
     ==> (curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d) <=>
          ?z. z IN character_lattice {e | e < m} /\
              !c. c IN character_lattice {e | e < m}
                  ==> curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                        (adom,t1,wd) d c =
                      real_of_int(width_pairing {e | e < m} wd z c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP CURVE_COVER_TAU_SLOPES th)]) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_GOOD_CLASS_SLOPES) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 2. STABLE DIVISORS: INTEGRAL DEPTH MASS.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Let ig be a set of inertial maps of the covering such that every nonzero  *)
(* element of v fixed by ig is a unit times a power of pv, and let f be a    *)
(* function fixed by ig that has, at every place of the annulus e, the       *)
(* absolute value of the parameter t1 e. For a divisor d that ig maps to     *)
(* itself and any exponents gx (d(P)), a function of the coefficient, the    *)
(* sum over the places P of d on the annulus of gx (d(P)) * log abv (t1 e    *)
(* at P) is a multiple of log abv pv by a natural number: the values of f    *)
(* at these places are permuted by ig, with the coefficients.                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ORBIT_SUM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool) e f.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (!c. c IN v /\ ~(c = ring_0 k) /\
          (!sg tg. (sg,tg) IN ig ==> tg c = c)
          ==> ?j u. u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v /\
                    c = ring_mul k u (ring_pow k pv j)) /\
     e < m /\ f IN ring_carrier l /\
     (!sg tg. (sg,tg) IN ig ==> sg f = f) /\
     (!P. P IN adom e
          ==> abv(curve_eval (k,l) h P f) =
              abv(curve_eval (k,l) h P (t1 e)))
     ==> !d (gx:int->num).
             d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             (!sg tg. (sg,tg) IN ig
                      ==> frag_extend (frag_of o IMAGE sg) d = d)
             ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                         (\P. &(gx(dest_frag d P)) *
                              log(abv(curve_eval (k,l) h P (t1 e)))) =
                     &j * log(abv pv)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov inert base em fc ff fa" THEN
  MAP_EVERY X_GEN_TAC [`d:(B->bool)frag`; `gx:int->num`] THEN
  INTRO_TAC "dd st" THEN
  USE_THEN "cov" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) in
    MAP_EVERY ASSUME_TAC [el 0 c; el 5 c; el 6 c; el 7 c]) THEN
  USE_THEN "cov" (fun th ->
    let c = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 0 c) THEN LABEL_TAC "deg1" (el 4 c) THEN
    LABEL_TAC "vc" (el 13 c)) THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 0 (CONJUNCTS
    (MATCH_MP CURVE_COVER_WIDTH_LOG th)))) THEN
  USE_THEN "cov" (LABEL_TAC "vb" o
    MATCH_MP CURVE_COVER_ANNULUS_VALUE_BOUNDS) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  ABBREV_TAC
   `ts = {P:B->bool | P IN frag_support d /\ P IN adom (e:num)}` THEN
  SUBGOAL_THEN `FINITE (ts:(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ts" THEN MATCH_MP_TAC FINITE_RESTRICT THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P:B->bool. P IN ts
                ==> P IN adom (e:num) /\ ~(dest_frag d P = &0) /\
                    curve_place (k,l) (h:A->B) P`
  (LABEL_TAC "tp") THENL
   [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "anp" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
            ==> ring_automorphism l sg /\ ring_automorphism k tg /\
                (!c. c IN ring_carrier k ==> sg((h:A->B) c) = h(tg c)) /\
                (!P. P IN adom (e:num) ==> IMAGE sg P IN adom e)`
  (LABEL_TAC "au") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "inert" (MP_TAC o C MATCH_MP
      (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
    REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_INERTIAL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg tg P Q. (sg,tg) IN (ig:(B->B)#(A->A)->bool) /\
                curve_place (k,l) (h:A->B) P /\ curve_place (k,l) h Q /\
                IMAGE sg P = IMAGE sg Q
                ==> P = Q`
  (LABEL_TAC "ij") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "au" (MP_TAC o CONJUNCT1 o C MATCH_MP
      (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
    DISCH_THEN(X_CHOOSE_TAC `sg':B->B`) THEN
    MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; `sg':B->B`; `P:B->bool`;
                   `Q:B->bool`] RING_ISOMORPHISMS_IMAGE_INJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg tg P. (sg,tg) IN (ig:(B->B)#(A->A)->bool) /\
              curve_place (k,l) (h:A->B) P
              ==> dest_frag (d:(B->bool)frag) (IMAGE sg P) = dest_frag d P`
  (LABEL_TAC "dv") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `d:(B->bool)frag`; `P:B->bool`]
      CURVE_DIVISOR_IMAGE_APPLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "st" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(sg:B->B,tg:A->A) IN ig`)]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `ig:(B->B)#(A->A)->bool`; `SND:(B->B)#(A->A)->(A->A)`;
    `\z:(B->B)#(A->A). IMAGE (FST z)`; `ts:(B->bool)->bool`;
    `\P:B->bool. curve_eval (k,l) (h:A->B) P f`;
    `\P:B->bool. (gx:int->num)(dest_frag d P)`]
    VALUATION_STABLE_PRODUCT_LOG) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "vc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`sg:B->B`; `tg:A->A`] THEN DISCH_TAC THEN
      USE_THEN "au" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MATCH_MP
        (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
      MESON_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM; ring_endomorphism];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
      USE_THEN "tp" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(P:B->bool) IN ts`)) THEN
      USE_THEN "fa" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(P:B->bool) IN adom (e:num)`)]) THEN
      USE_THEN "vb" (MP_TAC o C MATCH_MP (CONJ
        (ASSUME `(e:num) < m`) (ASSUME `(P:B->bool) IN adom (e:num)`))) THEN
      MP_TAC(ISPECL [`(abv:A->real) pv`; `(wd:num->num) e`] REAL_POW_LT) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`sg:B->B`; `tg:A->A`; `P:B->bool`] THEN
      STRIP_TAC THEN
      USE_THEN "tp" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(P:B->bool) IN ts`)) THEN
      USE_THEN "au" (STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
      USE_THEN "dv" (ASSUME_TAC o C MATCH_MP (CONJ
        (ASSUME `(sg:B->B,tg:A->A) IN ig`)
        (ASSUME `curve_place (k,l) (h:A->B) P`))) THEN
      REPEAT CONJ_TAC THENL
       [EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM; frag_support] THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                       `tg:A->A`; `P:B->bool`; `f:B`] CURVE_EVAL_IMAGE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "deg1" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        USE_THEN "ff" (fun th -> REWRITE_TAC[MATCH_MP th
          (ASSUME `(sg:B->B,tg:A->A) IN ig`)]) THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC
       [`sg:B->B`; `tg:A->A`; `P:B->bool`; `Q:B->bool`] THEN
      STRIP_TAC THEN USE_THEN "ij" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`sg:B->B`; `tg:A->A`] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "tp" (STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(P:B->bool) IN ts`)) THEN
  USE_THEN "fa" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(P:B->bool) IN adom (e:num)`)]));;

(* ------------------------------------------------------------------------- *)
(* (ORB) FROM AN INVARIANT FUNCTION: under the same hypotheses the           *)
(* logarithmic sum of a divisor that ig maps to itself, along the annulus    *)
(* e, is an integer multiple of log abv pv. This is the clause on stable     *)
(* divisors of curve_cover_group (CURVE_COVER_GROUP_ORBITS of FLT/           *)
(* mg_cover_group_defs.ml) at the annulus e; the positive and the negative   *)
(* coefficients of the divisor are taken separately.                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ORBITS_OF_FUNCTION = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool) e f.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (!c. c IN v /\ ~(c = ring_0 k) /\
          (!sg tg. (sg,tg) IN ig ==> tg c = c)
          ==> ?j u. u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v /\
                    c = ring_mul k u (ring_pow k pv j)) /\
     e < m /\ f IN ring_carrier l /\
     (!sg tg. (sg,tg) IN ig ==> sg f = f) /\
     (!P. P IN adom e
          ==> abv(curve_eval (k,l) h P f) =
              abv(curve_eval (k,l) h P (t1 e)))
     ==> !d. d IN group_carrier
                   (free_abelian_group {P | curve_place (k,l) h P}) /\
             (!sg tg. (sg,tg) IN ig
                      ==> frag_extend (frag_of o IMAGE sg) d = d)
             ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                         (\P. real_of_int(dest_frag d P) *
                              log(abv(curve_eval (k,l) h P (t1 e)))) =
                     real_of_int j * log(abv pv)`,
  let lemma = prove
   (`!n:int. real_of_int n =
             &(if &0 <= n then num_of_int n else 0) -
             &(if &0 <= n then 0 else num_of_int(--n))`,
    GEN_TAC THEN COND_CASES_TAC THENL
     [MP_TAC(SPEC `n:int` INT_OF_NUM_OF_INT);
      MP_TAC(SPEC `--n:int` INT_OF_NUM_OF_INT) THEN
      ANTS_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC]] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `real_of_int`) THEN
    REWRITE_TAC[int_of_num_th; int_neg_th] THEN REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `d:(B->bool)frag` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPECL
   [`d:(B->bool)frag`; `\n:int. if &0 <= n then num_of_int n else 0`]
   (MATCH_MP CURVE_COVER_ORBIT_SUM th))) THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPECL
   [`d:(B->bool)frag`; `\n:int. if &0 <= n then 0 else num_of_int(--n)`]
   (MATCH_MP CURVE_COVER_ORBIT_SUM th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j2:num` (LABEL_TAC "s2")) THEN
  DISCH_THEN(X_CHOOSE_THEN `j1:num` (LABEL_TAC "s1")) THEN
  EXISTS_TAC `&j1 - &j2:int` THEN
  REWRITE_TAC[int_sub_th; int_of_num_th; REAL_SUB_RDISTRIB] THEN
  USE_THEN "s1" (SUBST1_TAC o SYM) THEN
  USE_THEN "s2" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `FINITE {P:B->bool | P IN frag_support d /\ P IN adom (e:num)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN REWRITE_TAC[FINITE_FRAG_SUPPORT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_SUB] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [lemma] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The clause on stable divisors in full: if every annulus has such a        *)
(* function, the logarithmic sums of the divisors that ig maps to            *)
(* themselves are integer multiples of log abv pv on every annulus. In       *)
(* particular when ig fixes the parameters t1 e themselves. (The statement   *)
(* holds for every covering and uniformizer: applied to the covering over a  *)
(* root pw of pv, CURVE_TWO_COMPONENT_COVERING_CHANGE_PV, it gives the       *)
(* clause in units of pw.)                                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ORBITS_OF_FUNCTIONS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (!c. c IN v /\ ~(c = ring_0 k) /\
          (!sg tg. (sg,tg) IN ig ==> tg c = c)
          ==> ?j u. u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v /\
                    c = ring_mul k u (ring_pow k pv j)) /\
     (!e. e < m
          ==> ?f. f IN ring_carrier l /\
                  (!sg tg. (sg,tg) IN ig ==> sg f = f) /\
                  (!P. P IN adom e
                       ==> abv(curve_eval (k,l) h P f) =
                           abv(curve_eval (k,l) h P (t1 e))))
     ==> (!e d. e < m /\
                d IN group_carrier
                      (free_abelian_group {P | curve_place (k,l) h P}) /\
                (!sg tg. (sg,tg) IN ig
                         ==> frag_extend (frag_of o IMAGE sg) d = d)
                ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                            (\P. real_of_int(dest_frag d P) *
                                 log(abv(curve_eval (k,l) h P (t1 e)))) =
                        real_of_int j * log(abv pv))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov inert base fn" THEN
  MAP_EVERY X_GEN_TAC [`e:num`; `d:(B->bool)frag`] THEN STRIP_TAC THEN
  USE_THEN "fn" (MP_TAC o C MATCH_MP (ASSUME `(e:num) < m`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_ORBITS_OF_FUNCTION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CURVE_COVER_ORBITS_OF_PARAMETERS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (!c. c IN v /\ ~(c = ring_0 k) /\
          (!sg tg. (sg,tg) IN ig ==> tg c = c)
          ==> ?j u. u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v /\
                    c = ring_mul k u (ring_pow k pv j)) /\
     (!e sg tg. e < m /\ (sg,tg) IN ig ==> sg(t1 e) = t1 e)
     ==> (!e d. e < m /\
                d IN group_carrier
                      (free_abelian_group {P | curve_place (k,l) h P}) /\
                (!sg tg. (sg,tg) IN ig
                         ==> frag_extend (frag_of o IMAGE sg) d = d)
                ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                            (\P. real_of_int(dest_frag d P) *
                                 log(abv(curve_eval (k,l) h P (t1 e)))) =
                        real_of_int j * log(abv pv))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov inert base tf" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_ORBITS_OF_FUNCTIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  EXISTS_TAC `(t1:num->B) e` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "cov" (fun th -> MP_TAC(CONJUNCT1(MP (SPEC `e:num`
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI th))
      (ASSUME `(e:num) < m`)))) THEN
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_ANNULUS_IMP) THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN USE_THEN "tf" MATCH_MP_TAC THEN
    EXISTS_TAC `tg:A->A` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* (INT) on divisors. If the logarithmic sums of the divisors that ig maps   *)
(* to themselves are integer multiples of log abv pv (the clause             *)
(* CURVE_COVER_GROUP_ORBITS), then tau of such a divisor is an integral      *)
(* linear form: tau d c = the sum of a e * c e with integers a e.            *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_TAU_STABLE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool) d.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv)) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     (!sg tg. (sg,tg) IN ig
              ==> frag_extend (frag_of o IMAGE sg) d = d)
     ==> ?a. !c. curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                   (adom,t1,wd) d c =
                 real_of_int(isum {e | e < m} (\e. a e * c e))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov orb dd st" THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "lp" (el 2 (CONJUNCTS
    (MATCH_MP CURVE_COVER_WIDTH_LOG th)))) THEN
  USE_THEN "cov" (ASSUME_TAC o el 0 o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES) THEN
  SUBGOAL_THEN
   `?jf:num->int.
        !e. e < m
            ==> sum {P | P IN frag_support (d:(B->bool)frag) /\ P IN adom e}
                    (\P. real_of_int(dest_frag d P) *
                         log((abv:A->real)
                              (curve_eval (k,l) (h:A->B) P (t1 e)))) =
                real_of_int(jf e) * log(abv pv)`
  (X_CHOOSE_THEN `jf:num->int` (LABEL_TAC "jf")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "orb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d2 = curve_divisor_degree
          (subfield_generated (fb:C ring) (IMAGE (s:A->C) v),fb) I
          (curve_chart_reduction (dom2,pm2) (d:(B->bool)frag))` THEN
  EXISTS_TAC
   `\e:num. (jf:num->int) e + (if e = 0 then d2 * &(wd 0) else &0)` THEN
  X_GEN_TAC `c:num->int` THEN ASM_REWRITE_TAC[curve_cover_tau] THEN
  SUBGOAL_THEN
   `isum {e | e < m}
         (\e. (jf e + (if e = 0 then d2 * &(wd 0) else &0)) *
              (c:num->int) e) =
    isum {e | e < m} (\e. jf e * c e) + d2 * &(wd 0) * c 0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `isum {e:num | e < m}
           (\e. jf e * c e +
                (if e = 0 then d2 * &(wd 0) * c 0 else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_RING;
      ASM_SIMP_TAC[ISUM_ADD; FINITE_NUMSEG_LT; ISUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  REWRITE_TAC[int_add_th; int_isum; int_mul_th; int_of_num_th] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `e:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  USE_THEN "jf" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(e:num) < m`)]) THEN
  SUBGOAL_THEN `~(log((abv:A->real) pv) = &0)` MP_TAC THENL
   [USE_THEN "lp" MP_TAC THEN REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* (INT) on classes. If the classes of Pic0 fixed by ig contain divisors     *)
(* that ig maps to themselves (the clause CURVE_COVER_GROUP_DESCENT), every  *)
(* fixed class has such a divisor d of degree 0 whose tau is the real form   *)
(* of a functional ph of the dual of the character lattice.                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIXED_CLASS_TAU = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool) x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> ?d. d IN group_carrier
                        (free_abelian_group {P | curve_place (k,l) h P}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  (!sg tg. (sg,tg) IN ig
                           ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                  x = right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv)) /\
     x IN group_carrier(curve_pic0 (k,l) h) /\
     (!sg tg. (sg,tg) IN ig
              ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
     ==> ?d ph.
           d IN group_carrier
                 (free_abelian_group {P | curve_place (k,l) h P}) /\
           curve_divisor_degree (k,l) h d = &0 /\
           (!sg tg. (sg,tg) IN ig
                    ==> frag_extend (frag_of o IMAGE sg) d = d) /\
           x = right_coset
                (free_abelian_group {w | curve_place (k,l) h w})
                (curve_principal_divisors (k,l) h INTER
                 {c | curve_divisor_degree (k,l) h c = &0}) d /\
           ph IN group_carrier(FST(dual_module integer_ring
                   (submodule_generated integer_ring
                      (free_module integer_ring {e | e < m})
                      (character_lattice {e | e < m})))) /\
           !c. c IN character_lattice {e | e < m}
               ==> real_of_int(ph c) =
                   curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                     (adom,t1,wd) d c`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov desc orb xc xf" THEN
  USE_THEN "desc" (MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dd") (CONJUNCTS_THEN2 (LABEL_TAC "dz")
     (CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "xe"))))) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_TAU_STABLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->int` (LABEL_TAC "ta")) THEN
  MAP_EVERY EXISTS_TAC
   [`d:(B->bool)frag`;
    `RESTRICTION (character_lattice {e:num | e < m})
       (\c. isum {e | e < m} (\e. (a:num->int) e * c e))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CHARACTER_LATTICE_DUAL_DOT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT];
    SIMP_TAC[RESTRICTION_DEFINED]]);;

(* ========================================================================= *)
(* 3. THE COMPONENT MAP.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The component map on classes, into the component group                    *)
(* character_component_group {e | e < m} wd of FLT/ribbon.ml: the            *)
(* class x goes to the union of the classes of the functionals ph of the     *)
(* dual of the character lattice whose real form is tau d on the lattice,    *)
(* for the divisors d of x. No divisor is chosen: by CURVE_COVER_TAU_CLASS   *)
(* all these functionals have ONE class (CURVE_COVER_COMPONENT), and the     *)
(* value is empty when no divisor of x has an integral tau.                  *)
(* ------------------------------------------------------------------------- *)

let curve_cover_component = new_definition
 `curve_cover_component (k:A ring,l:B ring) (h:A->B)
        (v:A->bool,abv:A->real,pv:A) (fb:C ring,s:A->C)
        (dom2:(B->bool)->bool,pm2:(B->bool)->(C->bool))
        (m:num) (adom:num->(B->bool)->bool,t1:num->B,wd:num->num)
        (x:(B->bool)frag->bool) =
        {ph' | ?d ph.
                 d IN x /\
                 ph IN group_carrier(FST(dual_module integer_ring
                         (submodule_generated integer_ring
                            (free_module integer_ring {e | e < m})
                            (character_lattice {e | e < m})))) /\
                 (!c. c IN character_lattice {e | e < m}
                      ==> real_of_int(ph c) =
                          curve_cover_tau (k,l) h (v,abv,pv) (fb,s)
                            (dom2,pm2) m (adom,t1,wd) d c) /\
                 ph' IN character_component_proj {e | e < m} wd ph}`;;

let CURVE_COVER_COMPONENT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d ph.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     ph IN group_carrier(FST(dual_module integer_ring
             (submodule_generated integer_ring
                (free_module integer_ring {e | e < m})
                (character_lattice {e | e < m})))) /\
     (!c. c IN character_lattice {e | e < m}
          ==> real_of_int(ph c) =
              curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                (adom,t1,wd) d c)
     ==> curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
           (adom,t1,wd)
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d) =
         character_component_proj {e | e < m} wd ph`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dd dz phd pht" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  REWRITE_TAC[curve_cover_component; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `ph':(num->int)->int` THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`d:(B->bool)frag`; `ph:(num->int)->int`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_SIMP_TAC[CURVE_PIC0_SUBGROUP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:(B->bool)frag`
   (X_CHOOSE_THEN `ph2:(num->int)->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "d2x") (CONJUNCTS_THEN2 (LABEL_TAC "p2d")
       (CONJUNCTS_THEN2 (LABEL_TAC "p2t") MP_TAC))))) THEN
  SUBGOAL_THEN
   `character_component_proj {e:num | e < m} wd ph2 =
    character_component_proj {e | e < m} wd ph`
  (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`{e:num | e < m}`; `wd:num->num`; `ph2:(num->int)->int`;
    `ph:(num->int)->int`] CHARACTER_COMPONENT_PROJ_EQ) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `d2:(B->bool)frag`] CURVE_PIC0_COSET_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(INST
   [`d2:(B->bool)frag`,`d:(B->bool)frag`;
    `d:(B->bool)frag`,`d':(B->bool)frag`]
   (SPEC_ALL CURVE_COVER_TAU_CLASS)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `z:num->int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tc")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
  REWRITE_TAC[int_eq; int_add_th] THEN
  USE_THEN "p2t" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(c:num->int) IN character_lattice {e | e < m}`)]) THEN
  USE_THEN "pht" (fun th -> REWRITE_TAC[MATCH_MP th
    (ASSUME `(c:num->int) IN character_lattice {e | e < m}`)]) THEN
  USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel: the component of a class with integral tau is the identity    *)
(* of the component group exactly when the class is good.                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COMPONENT_EQ_ID = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d ph.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     ph IN group_carrier(FST(dual_module integer_ring
             (submodule_generated integer_ring
                (free_module integer_ring {e | e < m})
                (character_lattice {e | e < m})))) /\
     (!c. c IN character_lattice {e | e < m}
          ==> real_of_int(ph c) =
              curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                (adom,t1,wd) d c)
     ==> (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
            (adom,t1,wd)
            (right_coset
              (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d) =
          group_id(FST(character_component_group {e | e < m} wd)) <=>
          curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (right_coset
              (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov dd dz phd pht" THEN
  MP_TAC(SPEC_ALL CURVE_COVER_COMPONENT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`{e:num | e < m}`; `wd:num->num`; `ph:(num->int)->int`]
    CHARACTER_COMPONENT_PROJ_EQ_ID) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL CURVE_COVER_TAU_GOOD_CLASS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{e:num | e < m}`; `ph:(num->int)->int`;
    `\y:num->int. width_pairing {e | e < m} wd (x:num->int) y`]
    CHARACTER_LATTICE_DUAL_EQ_RESTRICTION) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> ((p ==> q) <=> (p ==> r))`) THEN
  DISCH_TAC THEN
  USE_THEN "pht" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
    (ASSUME `(c:num->int) IN character_lattice {e | e < m}`))]) THEN
  REWRITE_TAC[GSYM int_eq]);;

(* ------------------------------------------------------------------------- *)
(* On the classes with integral tau the component map has its values in the  *)
(* component group and is multiplicative.                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COMPONENT_IN_GROUP = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d ph.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     ph IN group_carrier(FST(dual_module integer_ring
             (submodule_generated integer_ring
                (free_module integer_ring {e | e < m})
                (character_lattice {e | e < m})))) /\
     (!c. c IN character_lattice {e | e < m}
          ==> real_of_int(ph c) =
              curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                (adom,t1,wd) d c)
     ==> curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
           (adom,t1,wd)
           (right_coset
             (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {c | curve_divisor_degree (k,l) h c = &0}) d) IN
         group_carrier(FST(character_component_group {e | e < m} wd))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP CURVE_COVER_COMPONENT) THEN
  MP_TAC(ISPECL [`{e:num | e < m}`; `wd:num->num`]
    CHARACTER_COMPONENT_PROJ_EPIMORPHISM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; group_epimorphism; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let CURVE_COVER_COMPONENT_MUL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt d d' ph ph'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d = &0 /\
     ph IN group_carrier(FST(dual_module integer_ring
             (submodule_generated integer_ring
                (free_module integer_ring {e | e < m})
                (character_lattice {e | e < m})))) /\
     (!c. c IN character_lattice {e | e < m}
          ==> real_of_int(ph c) =
              curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                (adom,t1,wd) d c) /\
     d' IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
     curve_divisor_degree (k,l) h d' = &0 /\
     ph' IN group_carrier(FST(dual_module integer_ring
              (submodule_generated integer_ring
                 (free_module integer_ring {e | e < m})
                 (character_lattice {e | e < m})))) /\
     (!c. c IN character_lattice {e | e < m}
          ==> real_of_int(ph' c) =
              curve_cover_tau (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                (adom,t1,wd) d' c)
     ==> curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
           (adom,t1,wd)
           (group_mul (curve_pic0 (k,l) h)
             (right_coset
               (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d)
             (right_coset
               (free_abelian_group {w | curve_place (k,l) h w})
               (curve_principal_divisors (k,l) h INTER
                {c | curve_divisor_degree (k,l) h c = &0}) d')) =
         group_mul (FST(character_component_group {e | e < m} wd))
          (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
             (adom,t1,wd)
            (right_coset
              (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d))
          (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
             (adom,t1,wd)
            (right_coset
              (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {c | curve_divisor_degree (k,l) h c = &0}) d'))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov a1 b1 c1 t1 a2 b2 c2 t2" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  ASM_SIMP_TAC[CURVE_PIC0_MUL] THEN
  MP_TAC(SPEC_ALL CURVE_COVER_COMPONENT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(INST
   [`d':(B->bool)frag`,`d:(B->bool)frag`;
    `ph':(num->int)->int`,`ph:(num->int)->int`]
   (SPEC_ALL CURVE_COVER_COMPONENT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `sb = submodule_generated integer_ring
           (free_module integer_ring {e:num | e < m})
           (character_lattice {e | e < m})` THEN
  SUBGOAL_THEN
   `module integer_ring (sb:(num->int)group#(int->(num->int)->num->int)) /\
    group_carrier(FST sb) = character_lattice {e:num | e < m}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sb" THEN
    SIMP_TAC[MODULE_SUBMODULE_GENERATED; MODULE_FREE_MODULE;
             CHARACTER_LATTICE_SUBMODULE_GENERATED; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(INST
   [`frag_add d d':(B->bool)frag`,`d:(B->bool)frag`;
    `group_mul
      (FST(dual_module integer_ring
            (sb:(num->int)group#(int->(num->int)->num->int)))) ph ph'`,
    `ph:(num->int)->int`]
   (SPEC_ALL CURVE_COVER_COMPONENT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; INT_ADD_LID] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`free_abelian_group {P | curve_place (k,l) (h:A->B) P}`;
        `d:(B->bool)frag`; `d':(B->bool)frag`] GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP))];
      ASM_SIMP_TAC[GROUP_MUL];
      X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[DUAL_MODULE_APPLY; INTEGER_RING; int_add_th;
                   CURVE_COVER_TAU_ADD]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`{e:num | e < m}`; `wd:num->num`]
    CHARACTER_COMPONENT_PROJ_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; group_epimorphism;
                  GROUP_HOMOMORPHISM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE COMPONENT MAP ON THE CLASSES FIXED BY INERTIA. Let ig be a set of     *)
(* inertial maps of the covering such that the classes fixed by ig contain   *)
(* divisors that ig maps to themselves, and such divisors have logarithmic   *)
(* sums that are integer multiples of log abv pv (the clauses _INERTIAL,     *)
(* _DESCENT and _ORBITS of curve_cover_group). Then the component map is a   *)
(* group homomorphism from the classes of Pic0 fixed by ig into the          *)
(* component group, and a fixed class has the identity as its component      *)
(* exactly when it is good.                                                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_COMPONENT_HOMOMORPHISM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!sg tg. (sg,tg) IN ig
              ==> curve_cover_automorphism (k,l) h (v,abv) (fb,s)
                    (w1,r1) (dom1,pm1) (w2,r2) (dom2,pm2) m adom (xs,xt)
                    F (I,I,I) (sg,tg)) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> ?d. d IN group_carrier
                        (free_abelian_group {P | curve_place (k,l) h P}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  (!sg tg. (sg,tg) IN ig
                           ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                  x = right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv))
     ==> group_homomorphism
          (subgroup_generated (curve_pic0 (k,l) h)
             {x | x IN group_carrier(curve_pic0 (k,l) h) /\
                  !sg tg. (sg,tg) IN ig
                          ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x},
           FST(character_component_group {e | e < m} wd))
          (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
             (adom,t1,wd)) /\
         (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
              (!sg tg. (sg,tg) IN ig
                       ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
              ==> (curve_cover_component (k,l) h (v,abv,pv) (fb,s) (dom2,pm2) m
                     (adom,t1,wd) x =
                   group_id(FST(character_component_group {e | e < m} wd)) <=>
                   curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                     (dom2,pm2) x))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov inert desc orb" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 0 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  ABBREV_TAC
   `fx = {x | x IN group_carrier(curve_pic0 (k,l) (h:A->B)) /\
              !sg tg. (sg,tg) IN (ig:(B->B)#(A->A)->bool)
                      ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x}` THEN
  SUBGOAL_THEN
   `(fx:((B->bool)frag->bool)->bool) subgroup_of curve_pic0 (k,l) (h:A->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fx" THEN MATCH_MP_TAC CURVE_PIC0_FIXED_SUBGROUP THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "inert" (MP_TAC o C MATCH_MP
      (ASSUME `(sg:B->B,tg:A->A) IN ig`)) THEN
    REWRITE_TAC[CURVE_COVER_AUTOMORPHISM_INERTIAL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL CURVE_COVER_FIXED_CLASS_TAU) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (X_CHOOSE_THEN `ph:(num->int)->int` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL CURVE_COVER_COMPONENT_EQ_ID) THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2(CONJUNCT2(CONJUNCT2 SUBGROUP_GENERATED))] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN EXPAND_TAC "fx" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL CURVE_COVER_FIXED_CLASS_TAU) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (X_CHOOSE_THEN `ph:(num->int)->int` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL CURVE_COVER_COMPONENT_IN_GROUP) THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL CURVE_COVER_FIXED_CLASS_TAU) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (X_CHOOSE_THEN `ph:(num->int)->int` STRIP_ASSUME_TAC)) THEN
    MP_TAC(INST [`y:(B->bool)frag->bool`,`x:(B->bool)frag->bool`]
     (SPEC_ALL CURVE_COVER_FIXED_CLASS_TAU)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d':(B->bool)frag`
     (X_CHOOSE_THEN `ph':(num->int)->int` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL CURVE_COVER_COMPONENT_MUL) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 4. A POWER OF EVERY FIXED CLASS IS GOOD.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For a common multiple n of the widths, n not 0, put                       *)
(*   c = n * (the sum over e < m of n DIV wd e).                             *)
(* Then c is not 0 and x^c is a good class for EVERY class x of Pic0 fixed   *)
(* by ig, of any order: c times an integral linear form on the character     *)
(* lattice is a Gram functional (CHARACTER_LATTICE_GRAM_MULTIPLE), and the   *)
(* kernel statement CURVE_COVER_TAU_GOOD_CLASS applies. Only the clauses     *)
(* _DESCENT and _ORBITS of curve_cover_group are used. (A common multiple    *)
(* of the widths alone is not enough: with the widths 2 and 3 the component  *)
(* group is cyclic of order 5.)                                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_WIDTH_MULTIPLE_NONZERO = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt n.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     ~(n = 0) /\ (!e. e < m ==> wd e divides n)
     ==> ~(n * nsum {e | e < m} (\e. n DIV wd e) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CHARACTER_LATTICE_GRAM_MULTIPLE_NONZERO THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `0` THEN
  FIRST_ASSUM(ACCEPT_TAC o el 0 o CONJUNCTS o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES));;

let CURVE_COVER_FIXED_CLASS_POW_GOOD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool) n x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> ?d. d IN group_carrier
                        (free_abelian_group {P | curve_place (k,l) h P}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  (!sg tg. (sg,tg) IN ig
                           ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                  x = right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv)) /\
     ~(n = 0) /\ (!e. e < m ==> wd e divides n) /\
     x IN group_carrier(curve_pic0 (k,l) h) /\
     (!sg tg. (sg,tg) IN ig
              ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
     ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (group_pow (curve_pic0 (k,l) h) x
              (n * nsum {e | e < m} (\e. n DIV wd e)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov desc orb n0 dv xc xf" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  USE_THEN "desc" (MP_TAC o SPEC `x:(B->bool)frag->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "dd") (CONJUNCTS_THEN2 (LABEL_TAC "dz")
     (CONJUNCTS_THEN2 (LABEL_TAC "st") SUBST1_TAC)))) THEN
  MP_TAC(SPEC_ALL CURVE_COVER_TAU_STABLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->int` (LABEL_TAC "ta")) THEN
  ABBREV_TAC `nn = n * nsum {e:num | e < m} (\e. n DIV wd e)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `&nn:int`] CURVE_PIC0_ZPOW) THEN
  ASM_REWRITE_TAC[GROUP_NPOW] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(INST [`frag_cmul (&nn) (d:(B->bool)frag)`,`d:(B->bool)frag`]
   (SPEC_ALL CURVE_COVER_TAU_GOOD_CLASS)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RZERO] THEN
    USE_THEN "dd" MP_TAC THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUBSET_TRANS) THEN
    REWRITE_TAC[FRAG_SUPPORT_CMUL];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CURVE_COVER_TAU_CMUL] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{e:num | e < m}`; `wd:num->num`; `n:num`; `a:num->int`]
    CHARACTER_LATTICE_GRAM_MULTIPLE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:num->int` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP
    (ASSUME `(c:num->int) IN character_lattice {e | e < m}`)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[int_mul_th; int_of_num_th]);;

(* ------------------------------------------------------------------------- *)
(* The same with one exponent for all orders: there is c, not 0, such that   *)
(* for every n and every class x fixed by ig with x^n = 1 the class x^c is   *)
(* good and killed by n. (The product of the widths serves as the common     *)
(* multiple.)                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_FIXED_TORSION_POW_GOOD = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt (ig:(B->B)#(A->A)->bool).
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     (!x. x IN group_carrier(curve_pic0 (k,l) h) /\
          (!sg tg. (sg,tg) IN ig
                   ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
          ==> ?d. d IN group_carrier
                        (free_abelian_group {P | curve_place (k,l) h P}) /\
                  curve_divisor_degree (k,l) h d = &0 /\
                  (!sg tg. (sg,tg) IN ig
                           ==> frag_extend (frag_of o IMAGE sg) d = d) /\
                  x = right_coset
                        (free_abelian_group {w | curve_place (k,l) h w})
                        (curve_principal_divisors (k,l) h INTER
                         {c | curve_divisor_degree (k,l) h c = &0}) d) /\
     (!e d. e < m /\
            d IN group_carrier
                  (free_abelian_group {P | curve_place (k,l) h P}) /\
            (!sg tg. (sg,tg) IN ig
                     ==> frag_extend (frag_of o IMAGE sg) d = d)
            ==> ?j. sum {P | P IN frag_support d /\ P IN adom e}
                        (\P. real_of_int(dest_frag d P) *
                             log(abv(curve_eval (k,l) h P (t1 e)))) =
                    real_of_int j * log(abv pv))
     ==> ?c. ~(c = 0) /\
             !n x. x IN group_carrier(curve_pic0 (k,l) h) /\
                   group_pow (curve_pic0 (k,l) h) x n =
                   group_id(curve_pic0 (k,l) h) /\
                   (!sg tg. (sg,tg) IN ig
                            ==> IMAGE (frag_extend (frag_of o IMAGE sg)) x = x)
                   ==> curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1)
                         (dom2,pm2) (group_pow (curve_pic0 (k,l) h) x c) /\
                       group_pow (curve_pic0 (k,l) h)
                         (group_pow (curve_pic0 (k,l) h) x c) n =
                       group_id(curve_pic0 (k,l) h)`,
  let dvp = prove
   (`!(f:num->num) s a.
        FINITE s /\ a IN s ==> f a divides nproduct s f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `nproduct s f = (f:num->num) a * nproduct (s DELETE a) f`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[nproduct; ITERATE_DELETE; MONOIDAL_MUL];
      REWRITE_TAC[divides] THEN MESON_TAC[]]) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov desc orb" THEN
  ABBREV_TAC `np = nproduct {e:num | e < m} (wd:num->num)` THEN
  SUBGOAL_THEN
   `~(np = 0) /\ !e. e < m ==> (wd:num->num) e divides np`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "np" THEN CONJ_TAC THENL
     [SIMP_TAC[NPRODUCT_EQ_0; FINITE_NUMSEG_LT; IN_ELIM_THM;
               NOT_EXISTS_THM] THEN
      X_GEN_TAC `e:num` THEN
      REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`] THEN DISCH_TAC THEN
      USE_THEN "cov" (MP_TAC o CONJUNCT1 o
        C MATCH_MP (ASSUME `(e:num) < m`) o el 3 o CONJUNCTS o
        MATCH_MP CURVE_COVER_WIDTH_LOG) THEN
      ARITH_TAC;
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN MATCH_MP_TAC dvp THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  EXISTS_TAC `np * nsum {e:num | e < m} (\e. np DIV wd e)` THEN
  CONJ_TAC THENL
   [MP_TAC(INST [`np:num`,`n:num`]
     (SPEC_ALL CURVE_COVER_WIDTH_MULTIPLE_NONZERO)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:(B->bool)frag->bool`] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(INST [`np:num`,`n:num`]
     (SPEC_ALL CURVE_COVER_FIXED_CLASS_POW_GOOD)) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_comp_saved_interface;;
type_invention_error := mg_cover_comp_saved_tie;;
