(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE CLASSES OF ORDER p IN   *)
(* THE KERNEL OF THE SPECIALIZATION, p THE RESIDUE CHARACTERISTIC.           *)
(*                                                                           *)
(* Setting: a covering curve_two_component_covering (k,l) h (v,abv,pv)       *)
(* (fb,s) (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m              *)
(* (adom,t1,t2,q,wd) (xs,xt) of FLT/mg_cover_defs.ml (a function field       *)
(* l over the valued field k, two charts with one residue curve fb, m        *)
(* nodes), p a prime that is not a unit of v, zeta a p-th root of unity      *)
(* other than 1 and lam = zeta - 1. Nothing is special to modular curves.    *)
(*                                                                           *)
(* THE MAIN THEOREM, CURVE_COVER_WILD_COUNT. Let xset be a set of classes of *)
(* Pic0 l that are killed by p, good (curve_cover_good_class) and of trivial *)
(* specialization (curve_cover_sp), such that every function gf with residue *)
(* 1 on both charts whose divisor is p times an admissible divisor of a      *)
(* class of xset has the property curve_cover_kummer_residues of FLT/        *)
(* mg_cover_parts.ml. Then xset is finite with at most p^(m - 1) elements,   *)
(* and there is psi, defined on classes with values in the functions on the  *)
(* nodes, such that (a) two classes x, x' of xset with psi x e + c = psi x'  *)
(* e modulo p for all nodes e and one c are equal, and (b) every x in xset   *)
(* has an ARTIN-SCHREIER DATUM (d,gf,h1,h2): d admissible in the class x, gf *)
(* with residue 1 on both charts and divisor p d, (gf - 1) / lam^p integral  *)
(* on both charts with the residues h1^p - h1 and h2^p - h2, and h1 (xs e) - *)
(* h2 (xt e) = psi x e in the residue field for every node e. (The theorem   *)
(* is stated with k of characteristic 0 and p odd; the proof uses neither.)  *)
(*                                                                           *)
(* THE PROOF. Fix places u1, u2 of the residue curve in general position     *)
(* with the divisor ez of their lifts (CURVE_COVER_GENERAL_POSITION_DIVISOR  *)
(* of FLT/mg_cover_sp.ml) and a place R of the annulus of the node 0.        *)
(* A class x of xset is the class of de - ez for a divisor de that has one   *)
(* place in each fibre over u1 and u2 (a SECTION, curve_chart_section;       *)
(* CURVE_COVER_SECTION), and p (de - ez) is the divisor of a function gf     *)
(* with residue 1 on both charts and gf (R) = 1 (a KUMMER FUNCTION of de,    *)
(* curve_cover_kummer_function; CURVE_COVER_KUMMER_FUNCTION_EXISTS). If      *)
(* gf <> 1 write gf = 1 + c eps with eps integral on both charts and not of  *)
(* residue 0 on both (REGULAR_PROLONGATIONS_UNIT_RESIDUE_SCALING of          *)
(* FLT/mg_cover_fibre_local.ml). On the fibre of a place y of u1 or          *)
(* u2, with a coordinate z that vanishes at the place of ez and has the      *)
(* value a at the place of de, the polar part of the residue of eps at y is  *)
(* s (- p a / c) / u + s ((- a)^p / c) / u^p, u the residue of z             *)
(* (COMPONENT_CHART_FIBRE_POLAR_PART_PRIME of that file; here                *)
(* COMPONENT_CHART_KUMMER_FIBRE, COMPONENT_CHART_KUMMER_POLES). Three        *)
(* cases, with |lam|^(p - 1) = |p| (ABSOLUTE_VALUE_ROOT_OF_UNITY_SUB_1):     *)
(*  |c| > |lam|^p  The residues of eps are p-th powers h_i^p by the          *)
(*     hypothesis; the h_i have at most simple poles on u_i and equal values *)
(*     at the nodes, so they are one constant (CURVE_COVER_CONSTANT), which  *)
(*     is 0 because eps (R) = 0: impossible (CURVE_COVER_KUMMER_LARGE).      *)
(*  |c| < |lam|^p  The coefficients of 1 / u^p vanish, the residues of eps   *)
(*     have at most simple poles and are 0 for the same reason: impossible   *)
(*     (CURVE_COVER_KUMMER_SMALL; no hypothesis is used).                    *)
(*  |c| = |lam|^p  So (gf - 1) / lam^p is integral (CURVE_COVER_KUMMER_      *)
(*     INTEGRAL), its residues are h_i^p - h_i by the hypothesis, the h_i    *)
(*     have at most simple poles on u_i and are regular elsewhere, and the   *)
(*     jumps h1 (xs e) - h2 (xt e) are fixed by the p-th power map: they are *)
(*     natural numbers below p (CURVE_COVER_KUMMER_ARTIN_SCHREIER,           *)
(*     CURVE_COVER_KUMMER_DATUM); and |a| <= |lam| for every coordinate      *)
(*     (curve_chart_section_close).                                          *)
(* INJECTIVITY (CURVE_COVER_KUMMER_INJECTIVE). If the jumps of x and x'      *)
(* differ by a constant c, then (h1' - h1 - c, h2' - h2) is one constant c0  *)
(* (CURVE_COVER_ARTIN_SCHREIER_CONSTANT), the residues of eps' - eps are     *)
(* c0^p - c0 on both charts, which is 0 because (eps' - eps) (R) = 0         *)
(* (CURVE_COVER_KUMMER_RESIDUES_EQ). The class x - x' is the class of        *)
(* de'' - ez for a section de'', and de' + de'' - de - ez is the divisor of  *)
(* a function fi with residues 1 and fi (R) = 1 (CURVE_COVER_SECTION_SUM).   *)
(* Its polar parts are s ((a - a' - a'') / c) / u + s (a' a'' / c) / u^2     *)
(* (COMPONENT_CHART_FIBRE_POLAR_PART_ADD; here COMPONENT_CHART_ADD_SIMPLE_   *)
(* POLES); as |a' a''| < |lam|, a scaling of fi - 1 by c with |c| >= |lam|   *)
(* would have residues with simple poles only, which are 0: so fi = 1 +      *)
(* t ph with |t| < |lam| (CURVE_COVER_SECTION_SUM_CLOSE), and fi^p = 1 +     *)
(* lam^p psi with psi of residue 0 (REGULAR_PROLONGATIONS_POW_PRIME_         *)
(* CONGRUENT on RING_POW_ONE_ADD_PRIME_SUBRING). Then gf fi^p / gf' has the  *)
(* divisor p (de'' - ez), the value 1 at R, and is 1 modulo lam^p times the  *)
(* maximal ideals: by the case |c| < |lam|^p it is 1 (CURVE_COVER_KUMMER_    *)
(* ONE), so de'' = ez and de' - de is principal: x = x' (CURVE_COVER_        *)
(* SECTION_CLASS_EQ). THE COUNT is that of the functions on the nodes with   *)
(* values below p modulo constants (CARD_INJECTIVE_MODULO_CONSTANTS).        *)
(*                                                                           *)
(* The residue of p / lam^(p - 1), the parity of p, the characteristic of k  *)
(* and the uniqueness of the section de of a class are not used.             *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS; 1 sections of a chart; 2 one chart: the fibres  *)
(* of a Kummer function and of a sum; 3 the covering: the normal form at a   *)
(* place, the three cases; 4 the Artin-Schreier datum; 5 injectivity; 6 the  *)
(* count.                                                                    *)
(*                                                                           *)
(* The needs lines read each file as in its own fresh load. The interface    *)
(* is pinned at the head (num on top, then real, then int); it and           *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_cover_wild_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cover_parts.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_k0.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_hom.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_fibre_local.ml";;

let mg_cover_wild_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveannulusabv.ml";;
type_invention_error := true;;

prioritize_int();;
prioritize_real();;
prioritize_num();;
(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* (1 + x)^p = 1 + p x + p x^2 w + x^p for a prime p, with w in any subring  *)
(* that holds x (the binomial theorem; p divides the middle coefficients).   *)
(* For the whole ring this is RING_POW_ONE_ADD_PRIME of                      *)
(* FLT/mg_loc_groups.ml, whose proof is repeated in the local lemma.         *)
(* ------------------------------------------------------------------------- *)

let RING_POW_ONE_ADD_PRIME_SUBRING = prove
 (`!(r:A ring) sub p x.
      sub subring_of r /\ prime p /\ x IN sub
      ==> ?w. w IN sub /\
              ring_pow r (ring_add r (ring_1 r) x) p =
              ring_add r
               (ring_add r (ring_add r (ring_1 r)
                                       (ring_mul r (ring_of_num r p) x))
                           (ring_mul r (ring_mul r (ring_of_num r p)
                                                   (ring_pow r x 2)) w))
               (ring_pow r x p)`,
  let lemma = prove
   (`!(r:A ring) p x.
      prime p /\ x IN ring_carrier r
      ==> ?w. w IN ring_carrier r /\
              ring_pow r (ring_add r (ring_1 r) x) p =
              ring_add r
               (ring_add r (ring_add r (ring_1 r)
                                       (ring_mul r (ring_of_num r p) x))
                           (ring_mul r (ring_mul r (ring_of_num r p)
                                                   (ring_pow r x 2)) w))
               (ring_pow r x p)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    ABBREV_TAC `d:A = ring_mul r (ring_of_num r p) (ring_pow r x 2)` THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier r` ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum r (2..p-1)
        (\i. ring_mul r (ring_of_num r (binom(p,i)))
              (ring_mul r (ring_pow r x i)
                          (ring_pow r (ring_1 r) (p - i)))):A
      IN ideal_generated r {d}`
    MP_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
      MP_TAC(SPECL [`i:num`; `p:num`] DIVIDES_PRIME_BINOM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST1_TAC) THEN
      SUBGOAL_THEN `i = 2 + (i - 2)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ADD; RING_OF_NUM_MUL; RING_POW_ONE; RING_MUL_RID;
                   RING_MUL; RING_POW] THEN
      REWRITE_TAC[ring_divides] THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW] THEN
      EXISTS_TAC
       `ring_mul r (ring_of_num r c) (ring_pow r x (i - 2)):A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW] THEN EXPAND_TAC "d" THEN
      MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ e IN ring_carrier r
        ==> ring_mul r (ring_mul r a c) (ring_mul r b e):A =
            ring_mul r (ring_mul r a b) (ring_mul r c e)`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_add r (ring_1 r) x:A = ring_add r x (ring_1 r)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_ADD_SYM; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_BINOMIAL_THEOREM; RING_1] THEN
    ABBREV_TAC
     `tk = \i. ring_mul r (ring_of_num r (binom(p,i)))
                (ring_mul r (ring_pow r x i)
                            (ring_pow r (ring_1 r) (p - i))):A` THEN
    SUBGOAL_THEN `!i. (tk:num->A) i IN ring_carrier r` ASSUME_TAC THENL
     [EXPAND_TAC "tk" THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW; RING_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT; LE_0] THEN
    REWRITE_TAC[ARITH_RULE `0 + 1 = 1`] THEN
    SUBGOAL_THEN `1 <= p /\ 0 < p` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_LEFT] THEN
    REWRITE_TAC[ARITH_RULE `1 + 1 = 2`] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES_RIGHT] THEN
    SUBGOAL_THEN
     `(tk:num->A) 0 = ring_1 r /\
      tk 1 = ring_mul r (ring_of_num r p) x /\
      tk p = ring_pow r x p`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "tk" THEN
      REWRITE_TAC[CONJUNCT1 binom; BINOM_1; BINOM_REFL; SUB_0; SUB_REFL;
                  CONJUNCT1 ring_pow; RING_OF_NUM_1] THEN
      ASM_SIMP_TAC[RING_POW_ONE; RING_POW_1; RING_MUL_LID; RING_MUL_RID;
                   RING_1; RING_MUL; RING_OF_NUM; RING_POW];
      MATCH_MP_TAC(RING_RULE
       `a IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier r
        ==> ring_add r (ring_1 r) (ring_add r a (ring_add r b c)):A =
            ring_add r (ring_add r (ring_add r (ring_1 r) a) b) c`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; RING_POW]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subring_generated r (sub:A->bool)`; `p:num`; `x:A`]
    lemma) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; RING_POW_SUBRING_GENERATED;
              RING_OF_NUM_SUBRING_GENERATED]);;

(* ------------------------------------------------------------------------- *)
(* A p-th root of unity zeta other than 1 in a field with a valuation ring   *)
(* v, the unit ball of an absolute value, in which the prime p is not a      *)
(* unit: lam = zeta - 1 is not 0, |lam| < 1 and |lam|^(p - 1) = |p|. (From   *)
(* (1 + lam)^p = 1: lam^(p - 1) = - p (1 + lam w) with w in v.)              *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_ROOT_OF_UNITY_SUB_1 = prove
 (`!(k:A ring) v abv p zeta.
        valuation_subring k v /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        prime p /\ abv(ring_of_num k p) < &1 /\
        zeta IN ring_carrier k /\ ring_pow k zeta p = ring_1 k /\
        ~(zeta = ring_1 k)
        ==> ring_sub k zeta (ring_1 k) IN ring_carrier k /\
            ~(ring_sub k zeta (ring_1 k) = ring_0 k) /\
            abv(ring_sub k zeta (ring_1 k)) < &1 /\
            abv(ring_sub k zeta (ring_1 k)) pow (p - 1) =
            abv(ring_of_num k p)`,
  let alg = prove
   (`!f np lam w q:A.
        field f /\ np IN ring_carrier f /\ lam IN ring_carrier f /\
        w IN ring_carrier f /\ q IN ring_carrier f /\ ~(lam = ring_0 f) /\
        ring_1 f =
        ring_add f
         (ring_add f (ring_add f (ring_1 f) (ring_mul f np lam))
                     (ring_mul f (ring_mul f np (ring_pow f lam 2)) w))
         (ring_mul f lam q)
        ==> q = ring_neg f
                 (ring_mul f np (ring_add f (ring_1 f) (ring_mul f lam w)))`,
    FIELD_TAC)
  and one = prove
   (`!f z:A. z IN ring_carrier f
             ==> ring_add f (ring_1 f) (ring_sub f z (ring_1 f)) = z /\
                 ring_add f (ring_add f (ring_1 f) z) (ring_neg f z) =
                 ring_1 f`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "vs av ub pp ap zk zp z1" THEN
  USE_THEN "vs" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th) in
    LABEL_TAC "fk" (el 0 ths) THEN LABEL_TAC "sub" (el 1 ths)) THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` (LABEL_TAC "nt") THENL
   [MATCH_MP_TAC FIELD_NONTRIVIAL THEN USE_THEN "fk" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "pp" (LABEL_TAC "p2" o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `(abv:A->real) zeta = &1` (LABEL_TAC "az") THENL
   [MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `p:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `zeta:A`; `p:num`]
      ABSOLUTE_VALUE_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_1) THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `zeta:A`]
      ABSOLUTE_VALUE_POS) THEN
    ASM_REWRITE_TAC[REAL_POW_ONE; REAL_POS] THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k zeta (ring_1 k):A IN v` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "ub" (fun ub -> USE_THEN "zk" (fun zk ->
        REWRITE_TAC[MATCH_MP ub zk])) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL];
      MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k zeta (ring_1 k):A IN ring_carrier k /\
    ~(ring_sub k zeta (ring_1 k):A = ring_0 k) /\
    ring_add k (ring_1 k) (ring_sub k zeta (ring_1 k)):A = zeta`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0; one]; ALL_TAC] THEN
  ABBREV_TAC `lam:A = ring_sub k zeta (ring_1 k)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `p:num`; `lam:A`]
    RING_POW_ONE_ADD_PRIME_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 (LABEL_TAC "wv")
   (LABEL_TAC "bin"))) THEN
  USE_THEN "wv" (fun th -> USE_THEN "ub" (fun ub ->
    USE_THEN "sub" (fun sb ->
      let wk = MATCH_MP (GEN_REWRITE_RULE I [SUBSET]
                 (CONJUNCT1(GEN_REWRITE_RULE I [subring_of] sb))) th in
      LABEL_TAC "wk" wk THEN
      LABEL_TAC "aw" (EQ_MP (MATCH_MP ub wk) th)))) THEN
  ABBREV_TAC `q:A = ring_pow k lam (p - 1)` THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier k /\ ring_pow k lam p = ring_mul k lam q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_POW] THEN
    SUBGOAL_THEN `p = SUC(p - 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_num k p:A`; `lam:A`; `w:A`; `q:A`] alg) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN ANTS_TAC THENL
   [REMOVE_THEN "bin" MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "qe") THEN
  SUBGOAL_THEN
   `ring_add k (ring_1 k) (ring_mul k lam w):A IN ring_carrier k /\
    ring_add k (ring_1 k) (ring_mul k lam w):A IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `uu:A = ring_add k (ring_1 k) (ring_mul k lam w)` THEN
  SUBGOAL_THEN
   `(abv:A->real) lam pow (p - 1) = abv(ring_of_num k p) * abv uu`
  (LABEL_TAC "main") THENL
   [MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `lam:A`; `p - 1`]
      ABSOLUTE_VALUE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "qe" SUBST1_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; ABSOLUTE_VALUE_MUL; RING_MUL;
                 RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abv:A->real) uu <= &1 /\ &0 <= abv(ring_of_num k p:A) /\
    &0 <= abv(lam:A) /\ &0 <= abv(w:A)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ub" (fun ub -> REWRITE_TAC[GSYM(MATCH_MP ub
        (ASSUME `(uu:A) IN ring_carrier k`))]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC; ALL_TAC; ALL_TAC] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) lam < &1` (LABEL_TAC "al") THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`p - 1`; `(abv:A->real) lam`] REAL_POW_LE_1) THEN
    ASM_REWRITE_TAC[REAL_NOT_LE] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `abv(ring_of_num k p:A) * &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) lam * abv(w:A) < &1` (LABEL_TAC "lw") THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(abv:A->real) lam * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) uu = &1` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ &1 <= x ==> x = &1`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `v:A->bool`; `abv:A->real`; `uu:A`;
      `ring_neg k (ring_mul k lam w):A`]
     ABSOLUTE_VALUE_ADD_LE_MAX_OF_VALUATION_SUBRING) THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; ABSOLUTE_VALUE_NEG;
                 ABSOLUTE_VALUE_MUL] THEN
    SUBGOAL_THEN
     `ring_add k uu (ring_neg k (ring_mul k lam w)):A = ring_1 k`
    SUBST1_TAC THENL
     [EXPAND_TAC "uu" THEN ASM_SIMP_TAC[one; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_1] THEN
    USE_THEN "lw" MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_RID]);;


(* ------------------------------------------------------------------------- *)
(* A positive power of a nonzero element of absolute value below 1 is a      *)
(* nonzero non-unit of the unit ball.                                        *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_POW_NONUNIT = prove
 (`!(k:A ring) v abv x n.
        field k /\ absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\ abv x < &1 /\ ~(n = 0)
        ==> ring_pow k x n IN ring_carrier k /\
            ring_pow k x n IN v /\ ~(ring_pow k x n = ring_0 k) /\
            ~(ring_inv k (ring_pow k x n) IN v) /\
            abv(ring_pow k x n) = abv x pow n`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk av ub xk x0 x1 n0" THEN
  USE_THEN "fk" (LABEL_TAC "nt" o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN
   `ring_pow k (x:A) n IN ring_carrier k /\
    ~(ring_pow k x n = ring_0 k) /\
    (abv:A->real) (ring_pow k x n) = abv x pow n`
  (CONJUNCTS_THEN2 (LABEL_TAC "pk") (CONJUNCTS_THEN2 (LABEL_TAC "p0")
    (LABEL_TAC "pa"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fk" (fun fk -> USE_THEN "xk" (fun xk ->
        REWRITE_TAC[MATCH_MP FIELD_POW_EQ_0 (CONJ fk xk)])) THEN
      USE_THEN "x0" (fun th -> REWRITE_TAC[th]);
      MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `abv:A->real`; `ring_pow k (x:A) n`]
   ABSOLUTE_VALUE_UNIT_BALL_NONUNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "pa" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "p0" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(abv:A->real) x pow n < &1` (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC REAL_POW_1_LT THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The p-th power map in characteristic p: it is subtractive and injective,  *)
(* and its fixed elements in a field are the natural numbers below p.        *)
(* ------------------------------------------------------------------------- *)

let RING_FROBENIUS_SUB = prove
 (`!(r:A ring) p x y.
        prime p /\ ring_of_num r p = ring_0 r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_pow r (ring_sub r x y) p =
            ring_sub r (ring_pow r x p) (ring_pow r y p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `ring_sub r x y:A`; `y:A`]
    RING_FRESHMAN_PRIME) THEN
  ASM_SIMP_TAC[RING_SUB;
    RING_RULE `!r x y:A. ring_add r (ring_sub r x y) y = x`] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW; RING_SUB;
    RING_RULE `!r a b:A. ring_sub r (ring_add r a b) b = a`]);;

let FIELD_FROBENIUS_INJECTIVE = prove
 (`!(r:A ring) p x y.
        field r /\ prime p /\ ring_of_num r p = ring_0 r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_pow r x p = ring_pow r y p
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num`; `x:A`; `y:A`] RING_FROBENIUS_SUB) THEN
  ASM_SIMP_TAC[RING_SUB_REFL; RING_POW] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[FIELD_POW_EQ_0; RING_SUB; RING_SUB_EQ_0]);;

let FIELD_FROBENIUS_FIXED_OF_NUM = prove
 (`!(r:A ring) p x.
        field r /\ prime p /\ ring_char r = p /\
        x IN ring_carrier r /\ ring_pow r x p = x
        ==> ?j. j < p /\ x = ring_of_num r j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` FROBENIUS_FIXED) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST_ALL_TAC) THEN
  MP_TAC(SPECL [`n:int`; `&p:int`] INT_REM_POS) THEN
  MP_TAC(SPECL [`n:int`; `&p:int`] INT_LT_REM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN EXISTS_TAC `j:num` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `n:int`] RING_OF_INT_REM) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A field identity for later use: division by a nonzero element undoes      *)
(* multiplication by it.                                                     *)
(* ------------------------------------------------------------------------- *)

let FIELD_ONE_ADD_MUL_DIV = prove
 (`!(f:A ring) c e u.
        field f /\ c IN ring_carrier f /\ e IN ring_carrier f /\
        ~(c = ring_0 f) /\ u = ring_add f (ring_1 f) (ring_mul f c e)
        ==> ring_div f (ring_sub f u (ring_1 f)) c = e /\
            e = ring_mul f (ring_inv f c) (ring_sub f u (ring_1 f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sub f (ring_add f (ring_1 f) (ring_mul f c e)) (ring_1 f):A =
    ring_mul f c e`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL;
     RING_RULE `!r x:A. ring_sub r (ring_add r (ring_1 r) x) (ring_1 r) = x`];
    ALL_TAC] THEN
  REWRITE_TAC[ring_div] THEN
  MP_TAC(ISPECL [`f:A ring`; `c:A`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_inv f (c:A) IN ring_carrier f` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  CONJ_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `c:A`; `ring_inv f c:A`; `e:A`] (RING_RULE
   `!r c i e:A. ring_mul r c i = ring_1 r
                ==> ring_mul r (ring_mul r c e) i = e /\
                    e = ring_mul r i (ring_mul r c e)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    FIRST [ACCEPT_TAC(CONJUNCT1 th); ACCEPT_TAC(CONJUNCT2 th)]));;

(* ------------------------------------------------------------------------- *)
(* The natural numbers of a ring of prime characteristic p are fixed by the  *)
(* p-th power map.                                                           *)
(* ------------------------------------------------------------------------- *)

let RING_OF_NUM_POW_PRIME = prove
 (`!(r:A ring) p n.
        prime p /\ ring_of_num r p = ring_0 r
        ==> ring_pow r (ring_of_num r n) p = ring_of_num r n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_of_num; RING_POW_ZERO] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PRIME_IMP_NZ th]);
    REWRITE_TAC[ring_of_num] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:num`; `ring_of_num r n:A`; `ring_1 r:A`]
      RING_FRESHMAN_PRIME) THEN
    ASM_REWRITE_TAC[RING_OF_NUM; RING_1; RING_POW_ONE]]);;

(* ------------------------------------------------------------------------- *)
(* Orders at a place: a lower bound n <= 0 for the orders of x and y is one  *)
(* for x - y; and if x^p - x is 0 or has order at least - p n at a place,    *)
(* n >= 0, then x has order at least - n there.                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_SUB_LE = prove
 (`!k l (h:A->B) w x y n.
        curve_place (k,l) h w /\
        x IN ring_carrier l /\ y IN ring_carrier l /\ n <= &0 /\
        n <= curve_ord l w x /\ n <= curve_ord l w y
        ==> n <= curve_ord l w (ring_sub l x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_ORD_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ring_sub l x y:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0]; ALL_TAC] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [UNDISCH_TAC `(y:B) IN ring_carrier l` THEN
    ASM_SIMP_TAC[RING_SUB_LZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `y:B = ring_0 l` THENL
   [UNDISCH_TAC `(x:B) IN ring_carrier l` THEN
    ASM_SIMP_TAC[RING_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
    `ring_neg l y:B`] CURVE_ORD_ADD) THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0; GSYM ring_sub] THEN
  MAP_EVERY UNDISCH_TAC
   [`n <= curve_ord l w (y:B)`; `n <= curve_ord l w (x:B)`] THEN
  INT_ARITH_TAC);;

let CURVE_ORD_ARTIN_SCHREIER = prove
 (`!k l (h:A->B) w x p n.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ prime p /\
        &0 <= n /\
        (~(ring_sub l (ring_pow l x p) x = ring_0 l)
         ==> --(&p * n) <= curve_ord l w (ring_sub l (ring_pow l x p) x))
        ==> --n <= curve_ord l w x`,
  REPEAT GEN_TAC THEN INTRO_TAC "pl xc pp n0 hyp" THEN
  REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_THEN(LABEL_TAC "neg") THEN
  USE_THEN "pp" (LABEL_TAC "p2" o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN `&0 < &p - &1:int /\ &0 < (&p:int)` STRIP_ASSUME_TAC THENL
   [USE_THEN "p2" MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:B = ring_0 l)` (LABEL_TAC "x0") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "neg" MP_TAC THEN
    REWRITE_TAC[CURVE_ORD_0] THEN USE_THEN "n0" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a = curve_ord l w (x:B)` THEN
  USE_THEN "pl" (fun th ->
    LABEL_TAC "fl" (el 0 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th)))) THEN
  SUBGOAL_THEN
   `ring_pow l (x:B) p IN ring_carrier l /\ ~(ring_pow l x p = ring_0 l) /\
    ring_neg l x IN ring_carrier l /\ ~(ring_neg l x = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; RING_NEG; RING_NEG_EQ_0; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
    CURVE_ORD_NEG) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                 `p:num`] CURVE_ORD_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&p * a < a:int` (LABEL_TAC "lt") THENL
   [MP_TAC(SPECL [`a:int`; `&0:int`; `&p - &1:int`] INT_LT_LMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "neg" MP_TAC THEN USE_THEN "n0" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `ring_pow l (x:B) p`;
    `ring_neg l x:B`] CURVE_ORD_ADD_STRICT) THEN
  ASM_REWRITE_TAC[GSYM ring_sub] THEN DISCH_THEN(LABEL_TAC "oe") THEN
  SUBGOAL_THEN `~(ring_sub l (ring_pow l x p) x:B = ring_0 l)`
  (LABEL_TAC "e0") THENL
   [DISCH_THEN(fun th -> USE_THEN "oe" (MP_TAC o REWRITE_RULE[th])) THEN
    REWRITE_TAC[CURVE_ORD_0] THEN
    USE_THEN "lt" MP_TAC THEN USE_THEN "neg" MP_TAC THEN
    USE_THEN "n0" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "hyp" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`--n:int`; `a:int`; `&p:int`] INT_LE_LMUL_EQ) THEN
  ASM_REWRITE_TAC[INT_MUL_RNEG] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "neg" MP_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same for a p-th root: if x^p is 0 or has order at least - p n at a    *)
(* place, n >= 0, then x has order at least - n there. And both together for *)
(* a function e = x^p or e = x^p - x whose poles off a set of nodes have     *)
(* order at most p on a set u and which is regular elsewhere: x has at most  *)
(* simple poles on u and is regular elsewhere.                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_POW_ROOT = prove
 (`!k l (h:A->B) w x p n.
        curve_place (k,l) h w /\ x IN ring_carrier l /\ prime p /\
        &0 <= n /\
        (~(ring_pow l x p = ring_0 l)
         ==> --(&p * n) <= curve_ord l w (ring_pow l x p))
        ==> --n <= curve_ord l w x`,
  REPEAT GEN_TAC THEN INTRO_TAC "pl xc pp n0 hyp" THEN
  USE_THEN "pl" (fun th ->
    LABEL_TAC "fl" (el 0 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th)))) THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_REWRITE_TAC[CURVE_ORD_0] THEN USE_THEN "n0" MP_TAC THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "hyp" MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                 `p:num`] CURVE_ORD_POW) THEN
  ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`--n:int`; `curve_ord l w (x:B)`; `&p:int`]
    INT_LE_LMUL_EQ) THEN
  ASM_REWRITE_TAC[INT_MUL_RNEG; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let CURVE_ORD_ROOT_POLES = prove
 (`!k l (h:A->B) x e p u nodes.
        prime p /\ x IN ring_carrier l /\
        (e = ring_pow l x p \/ e = ring_sub l (ring_pow l x p) x) /\
        (~(e = ring_0 l)
         ==> !y. curve_place (k,l) h y /\ ~(y IN nodes)
                 ==> &0 <= curve_ord l y e + (if y IN u then &p else &0)) /\
        (~(e = ring_0 l)
         ==> !y. curve_place (k,l) h y /\ y IN nodes
                 ==> &0 <= curve_ord l y e) /\
        (!y. y IN u ==> curve_place (k,l) h y /\ ~(y IN nodes))
        ==> (!y. curve_place (k,l) h y /\ ~(y IN u)
                 ==> &0 <= curve_ord l y x) /\
            (!y. y IN u ==> -- &1 <= curve_ord l y x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pp xc ee off nod up" THEN
  SUBGOAL_THEN
   `!y n. curve_place (k,l) (h:A->B) y /\ &0 <= n /\
          (~(e:B = ring_0 l) ==> --(&p * n) <= curve_ord l y e)
          ==> --n <= curve_ord l y (x:B)`
  (LABEL_TAC "core") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "ee" (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [MATCH_MP_TAC CURVE_ORD_POW_ROOT; MATCH_MP_TAC CURVE_ORD_ARTIN_SCHREIER]
    THEN MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `y:B->bool` THEN STRIP_TAC THENL
   [USE_THEN "core" (MP_TAC o SPECL [`y:B->bool`; `&0:int`]) THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_NEG_0; INT_LE_REFL] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_CASES_TAC `(y:B->bool) IN nodes` THENL
     [USE_THEN "nod" (fun th -> MATCH_MP_TAC(MP th
       (ASSUME `~(e:B = ring_0 l)`))) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "off" (fun th -> MP_TAC(SPEC `y:B->bool` (MP th
       (ASSUME `~(e:B = ring_0 l)`)))) THEN
      ASM_REWRITE_TAC[INT_ADD_RID]];
    USE_THEN "up" (fun up -> FIRST_ASSUM(fun th ->
      STRIP_ASSUME_TAC(MATCH_MP up th))) THEN
    USE_THEN "core" (MP_TAC o SPECL [`y:B->bool`; `&1:int`]) THEN
    REWRITE_TAC[INT_MUL_RID; INT_POS] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "off" (fun th -> MP_TAC(SPEC `y:B->bool` (MP th
     (ASSUME `~(e:B = ring_0 l)`)))) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The order of a function with a given polar part at a place w: if u has    *)
(* order 1 at w, rg is regular at w and e = rg + b / u + a / u^n with        *)
(* constants a, b, then e has order at least - n at w, and at least - 1 if   *)
(* a = 0.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_POLAR_TWO = prove
 (`!k l (h:A->B) w u rg a b e n.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        u IN ring_carrier l /\ curve_ord l w u = &1 /\ rg IN w /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ 1 <= n /\
        e = ring_add l rg
              (ring_add l (ring_mul l (h b) (ring_inv l u))
                          (ring_mul l (h a) (ring_pow l (ring_inv l u) n))) /\
        ~(e = ring_0 l)
        ==> -- &n <= curve_ord l w e /\
            (a = ring_0 k ==> -- &1 <= curve_ord l w e)`,
  let alg = prove
   (`!f rg hb ha u i un um ip:B.
        rg IN ring_carrier f /\ hb IN ring_carrier f /\
        ha IN ring_carrier f /\ u IN ring_carrier f /\
        i IN ring_carrier f /\ un IN ring_carrier f /\
        um IN ring_carrier f /\ ip IN ring_carrier f /\
        ring_mul f u i = ring_1 f /\ ring_mul f un ip = ring_1 f /\
        un = ring_mul f u um
        ==> ring_mul f un
              (ring_add f rg
                (ring_add f (ring_mul f hb i) (ring_mul f ha ip))) =
            ring_add f (ring_mul f rg un)
                       (ring_add f (ring_mul f hb um) ha)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let lemma = prove
   (`!k l (h:A->B) w u rg a b e n.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        u IN ring_carrier l /\ curve_ord l w u = &1 /\ rg IN w /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ 1 <= n /\
        e = ring_add l rg
              (ring_add l (ring_mul l (h b) (ring_inv l u))
                          (ring_mul l (h a) (ring_pow l (ring_inv l u) n))) /\
        ~(e = ring_0 l)
        ==> -- &n <= curve_ord l w e`,
    REPEAT GEN_TAC THEN INTRO_TAC "fe pl uc ou rgw ak bk n1 ee e0" THEN
    REMOVE_THEN "ee" SUBST_ALL_TAC THEN
    USE_THEN "pl" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
      LABEL_TAC "fl" (el 0 ths) THEN LABEL_TAC "sub" (el 2 ths) THEN
      LABEL_TAC "wc" (GEN_REWRITE_RULE I [SUBSET] (el 3 ths)) THEN
      LABEL_TAC "cst" (el 6 ths)) THEN
    SUBGOAL_THEN `~(u:B = ring_0 l)` (LABEL_TAC "u0") THENL
     [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "ou" MP_TAC THEN
      REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:B) IN w` (LABEL_TAC "uw") THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[INT_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B) a IN w /\ h b IN w /\ h a IN ring_carrier l /\
      h b IN ring_carrier l /\ (rg:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (u:B) IN ring_carrier l /\
      ring_mul l u (ring_inv l u) = ring_1 l /\
      ring_pow l u n IN ring_carrier l /\
      ~(ring_pow l u n = ring_0 l) /\
      ring_pow l u (n - 1) IN ring_carrier l /\
      ring_pow l (ring_inv l u) n IN ring_carrier l /\
      ring_mul l (ring_pow l u n) (ring_pow l (ring_inv l u) n) =
      ring_1 l /\
      ring_pow l u n IN w /\ ring_pow l u (n - 1) IN w /\
      ring_mul l u (ring_pow l u (n - 1)) = ring_pow l u n`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_POW; FIELD_MUL_RINV; FIELD_POW_EQ_0;
                   GSYM RING_MUL_POW; RING_POW_ONE] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `n = SUC(n - 1)`
         (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
         [UNDISCH_TAC `1 <= n` THEN ARITH_TAC; REWRITE_TAC[ring_pow]]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                   `n:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID] THEN DISCH_THEN(LABEL_TAC "oun") THEN
    ABBREV_TAC `i:B = ring_inv l u` THEN
    ABBREV_TAC `un:B = ring_pow l u n` THEN
    ABBREV_TAC `um:B = ring_pow l u (n - 1)` THEN
    ABBREV_TAC `ip:B = ring_pow l i n` THEN
    ABBREV_TAC
     `ee:B = ring_add l rg
              (ring_add l (ring_mul l (h(b:A)) i)
                          (ring_mul l (h(a:A)) ip))` THEN
    SUBGOAL_THEN `(ee:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "ee" THEN
      REPEAT(MATCH_MP_TAC RING_ADD THEN CONJ_TAC) THEN
      TRY(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `rg:B`; `(h:A->B) b`; `(h:A->B) a`; `u:B`; `i:B`;
      `un:B`; `um:B`; `ip:B`] alg) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "id") THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `un:B`;
                   `ee:B`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
      `ring_add l (ring_mul l rg un)
                  (ring_add l (ring_mul l ((h:A->B) b) um) (h a)):B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT(MATCH_MP_TAC IN_SUBRING_ADD THEN REPEAT CONJ_TAC) THEN
      TRY(MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC) THEN
      FIRST_ASSUM ACCEPT_TAC;
      INT_ARITH_TAC]) in
  REPEAT GEN_TAC THEN INTRO_TAC "fe pl uc ou rgw ak bk n1 ee e0" THEN
  REMOVE_THEN "ee" SUBST_ALL_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `u:B`; `rg:B`; `a:A`; `b:A`] THEN
    REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE REFL_TAC);
    ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  USE_THEN "fe" (fun th -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_0
    (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th))) THEN
  USE_THEN "pl" (fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th)))) THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `h:A->B`; `u:B`; `rg:B`; `ring_0 k:A`; `b:A`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW; RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* A function gf = 1 + c eps with a nonzero constant c: at a place P of      *)
(* degree 1 where gf is regular, eps is regular, and eps vanishes at P when  *)
(* gf takes the value 1 there (from CURVE_PLACE_SCALED_DIFFERENCE).          *)
(* ------------------------------------------------------------------------- *)

let CURVE_PLACE_ONE_ADD_SMUL = prove
 (`!k l (h:A->B) P gf c eps.
        field_extension (k,l) h /\ curve_place (k,l) h P /\
        curve_place_degree (k,l) h P = 1 /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\ eps IN ring_carrier l /\
        gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\ gf IN P
        ==> eps IN P /\ &0 <= curve_ord l P eps /\
            (curve_eval (k,l) h P gf = ring_1 k
             ==> curve_eval (k,l) h P eps = ring_0 k)`,
  let alg = prove
   (`!f hc hi e u:B.
        hc IN ring_carrier f /\ hi IN ring_carrier f /\
        e IN ring_carrier f /\ u IN ring_carrier f /\
        ring_mul f hi hc = ring_1 f /\
        u = ring_add f (ring_1 f) (ring_mul f hc e)
        ==> e = ring_mul f hi (ring_sub f u (ring_1 f))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "fe pl dg ck c0 ec ge gp" THEN
  USE_THEN "fe" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th) in
    LABEL_TAC "fk" (el 0 ths) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "pl" (fun th ->
    LABEL_TAC "pc" (GEN_REWRITE_RULE I [SUBSET]
      (el 3 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))))) THEN
  SUBGOAL_THEN
   `ring_inv k (c:A) IN ring_carrier k /\
    ring_mul k (ring_inv k c) c = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ h(ring_inv k c) IN ring_carrier l /\
    ring_mul l (h(ring_inv k c)) (h c) = ring_1 l /\
    (gf:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hom" (fun hom ->
      REWRITE_TAC[GSYM(MATCH_MP
       (MATCH_MP RING_HOMOMORPHISM_MUL hom)
       (CONJ (ASSUME `ring_inv k (c:A) IN ring_carrier k`)
             (ASSUME `(c:A) IN ring_carrier k`)))] THEN
      REWRITE_TAC[ASSUME `ring_mul k (ring_inv k c) c:A = ring_1 k`;
                  MATCH_MP RING_HOMOMORPHISM_1 hom] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP
         (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) hom) THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC(MATCH_MP
         (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) hom) THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "pc" MATCH_MP_TAC THEN USE_THEN "gp" ACCEPT_TAC]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(h:A->B) c`; `(h:A->B) (ring_inv k c)`; `eps:B`; `gf:B`]
   alg) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`;
    `ring_inv k (c:A)`] CURVE_PLACE_SCALED_DIFFERENCE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The value of a difference at a place of degree 1 (from CURVE_EVAL_RING_   *)
(* HOMOMORPHISM of FLT/curvetrace.ml; the same statement is                  *)
(* CURVE_EVAL_SUB of FLT/jzerochord.ml, which is not loaded here).           *)
(* ------------------------------------------------------------------------- *)

let CURVE_EVAL_RING_SUB = prove
 (`!k l (h:A->B) w x y.
        field_extension (k,l) h /\ curve_place (k,l) h w /\
        curve_place_degree (k,l) h w = 1 /\ x IN w /\ y IN w
        ==> curve_eval (k,l) h w (ring_sub l x y) =
            ring_sub k (curve_eval (k,l) h w x) (curve_eval (k,l) h w y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_EVAL_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`] o
    MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o el 2 o CONJUNCTS o MATCH_MP CURVE_PLACE_IMP) THEN
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A set whose elements are distinguished by functions on {e | e < m} with   *)
(* values modulo p, taken up to adding a constant, has at most p^(m - 1)     *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CARD_INJECTIVE_MODULO_CONSTANTS = prove
 (`!(xset:X->bool) (psi:X->num->num) p m.
        ~(p = 0) /\
        (!x x'. x IN xset /\ x' IN xset /\
                (?c. !e. e < m ==> (psi x e + c == psi x' e) (mod p))
                ==> x = x')
        ==> FINITE xset /\ CARD xset <= p EXP (m - 1)`,
  let nl = NUMBER_RULE
   `!a b a' b' q.
        (a + q * b == a' + q * b') (mod (q + 1))
        ==> (a + (q * b + b') == a') (mod (q + 1))`
  and nl0 = NUMBER_RULE
   `!b b' q. (b + (q * b + b') == b') (mod (q + 1))` in
  REPEAT GEN_TAC THEN INTRO_TAC "p0 inj" THEN
  SUBGOAL_THEN `?q. p = q + 1` MP_TAC THENL
   [EXISTS_TAC `p - 1` THEN USE_THEN "p0" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC) THEN
  ABBREV_TAC
   `nf = \(x:X) e. if e IN 1..m-1
                   then (psi x e + q * psi x 0) MOD (q + 1) else 0` THEN
  ABBREV_TAC
   `tt = {f:num->num | (!e. e IN 1..m-1 ==> f e IN {j | j < q + 1}) /\
                       (!e. ~(e IN 1..m-1) ==> f e = 0)}` THEN
  SUBGOAL_THEN
   `FINITE(tt:(num->num)->bool) /\ CARD tt = (q + 1) EXP (m - 1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN
    SIMP_TAC[FINITE_FUNSPACE; CARD_FUNSPACE; FINITE_NUMSEG; FINITE_NUMSEG_LT;
             CARD_NUMSEG; CARD_NUMSEG_LT] THEN
    AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:X. x IN xset ==> (nf x:num->num) IN tt`
  (LABEL_TAC "in") THENL
   [GEN_TAC THEN DISCH_TAC THEN MAP_EVERY EXPAND_TAC ["tt"; "nf"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN X_GEN_TAC `e:num` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ; ADD_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x':X. x IN xset /\ x' IN xset /\ (nf x:num->num) = nf x' ==> x = x'`
  (LABEL_TAC "nfi") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `q * (psi:X->num->num) x 0 + psi x' 0` THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `e:num`) THEN
    EXPAND_TAC "nf" THEN ASM_CASES_TAC `e = 0` THENL
     [ASM_REWRITE_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      MATCH_ACCEPT_TAC nl0;
      ALL_TAC] THEN
    SUBGOAL_THEN `e IN 1..m-1` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[IN_NUMSEG] THEN
      MAP_EVERY UNDISCH_TAC [`e < m`; `~(e = 0)`] THEN ARITH_TAC;
      REWRITE_TAC[GSYM CONG] THEN MATCH_ACCEPT_TAC nl];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(xset:X->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`nf:X->num->num`; `xset:X->bool`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL [USE_THEN "nfi" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `tt:(num->num)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD(IMAGE (nf:X->num->num) xset)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    CONJ_TAC THENL [USE_THEN "nfi" ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    UNDISCH_THEN `CARD(tt:(num->num)->bool) = (q + 1) EXP (m - 1)`
     (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* ========================================================================= *)
(* 1. SECTIONS OF A CHART.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A divisor d is a SECTION of the chart (dom,pm) over a finite set u of     *)
(* places of the residue curve if it is effective on dom and its reduction   *)
(* is the sum of the places of u: d has exactly one place, with coefficient  *)
(* 1, in the fibre of each place of u, and no place in the other fibres.     *)
(* The divisor of the lifts of places in general position and the effective  *)
(* divisor of CURVE_COVER_SECTION are sections on both charts.               *)
(* ------------------------------------------------------------------------- *)

let curve_chart_section = new_definition
 `curve_chart_section (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))
        (u:(C->bool)->bool) (d:(B->bool)frag) <=>
        (!P. P IN dom ==> &0 <= dest_frag d P) /\
        curve_chart_reduction (dom,pm) d = iterate frag_add u frag_of`;;

let CURVE_CHART_SECTION_FIBRE = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) u d y.
        FINITE u /\ curve_chart_section (dom,pm) u d
        ==> if y IN u
            then ?Q. Q IN dom /\ pm Q = y /\ dest_frag d Q = &1 /\
                     !P. P IN dom /\ pm P = y
                         ==> dest_frag d P = if P = Q then &1 else &0
            else !P. P IN dom /\ pm P = y ==> dest_frag d P = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_chart_section] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(C->bool)->bool`; `y:C->bool`]
    DEST_FRAG_ITERATE_FRAG_OF) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `d:(B->bool)frag`; `y:C->bool`] CURVE_CHART_REDUCTION_FIBRE_ONE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_CHART_REDUCTION_FIBRE_ZERO THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A divisor that is effective on dom and whose reduction has, off the       *)
(* nodes, the coefficient 1 on u and 0 elsewhere, is a section over u.       *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_SECTION_POINTWISE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm u d.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        d IN group_carrier (free_abelian_group {P | curve_place (k,l) h P}) /\
        FINITE u /\
        (!y. y IN u
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                 ~(y IN nodes)) /\
        (!P. P IN dom ==> &0 <= dest_frag d P) /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
             ~(y IN nodes)
             ==> dest_frag (curve_chart_reduction (dom,pm) d) y =
                 if y IN u then &1 else &0)
        ==> curve_chart_section (dom,pm) u d`,
  REPEAT GEN_TAC THEN INTRO_TAC "ch dc fu up eff pw" THEN
  REWRITE_TAC[curve_chart_section] THEN
  CONJ_TAC THENL [USE_THEN "eff" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `y:C->bool` THEN
  USE_THEN "fu" (fun th -> REWRITE_TAC
   [MATCH_MP DEST_FRAG_ITERATE_FRAG_OF th]) THEN
  ASM_CASES_TAC
   `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                (y:C->bool)` THENL
   [ASM_CASES_TAC `(y:C->bool) IN nodes` THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
        `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`;
        `d:(B->bool)frag`; `y:C->bool`]
       COMPONENT_CHART_REDUCTION_AT_NODE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      REMOVE_THEN "up" (MP_TAC o SPEC `y:C->bool`) THEN ASM_REWRITE_TAC[];
      USE_THEN "pw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((y:C->bool) IN u)` (fun th -> REWRITE_TAC[th]) THENL
   [DISCH_TAC THEN REMOVE_THEN "up" (MP_TAC o SPEC `y:C->bool`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `d:(B->bool)frag`]
   COMPONENT_CHART_REDUCTION_IN_DIVISORS) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C->bool`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A place of the fibre of y in u at which a section has the coefficient 1   *)
(* is the place of the section in that fibre.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CHART_SECTION_POINT = prove
 (`!(dom:(B->bool)->bool) (pm:(B->bool)->(C->bool)) u d y Q.
        FINITE u /\ curve_chart_section (dom,pm) u d /\ y IN u /\
        Q IN dom /\ pm Q = y /\ dest_frag d Q = &1
        ==> !P. P IN dom /\ pm P = y
                ==> dest_frag d P = if P = Q then &1 else &0`,
  REPEAT GEN_TAC THEN INTRO_TAC "fu sec yu qd qy dq" THEN
  MP_TAC(ISPECL
   [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`; `u:(C->bool)->bool`;
    `d:(B->bool)frag`; `y:C->bool`] CURVE_CHART_SECTION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q0:B->bool` (LABEL_TAC "fib" o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2)) THEN
  SUBGOAL_THEN `Q:B->bool = Q0` SUBST_ALL_TAC THENL
   [USE_THEN "fib" (MP_TAC o SPEC `Q:B->bool`) THEN
    USE_THEN "qd" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "qy" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dq" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ];
    USE_THEN "fib" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Real arithmetic of the three cases: if x^p <= c, np x <= c with           *)
(* np = y^(p - 1), and c < y^p, then x^p < c (x = |a|, y = |lam|, np = |p|). *)
(* ------------------------------------------------------------------------- *)

let REAL_POW_KUMMER_SMALL = prove
 (`!p x y c np.
        2 <= p /\ &0 <= x /\ &0 <= y /\ &0 < c /\
        x pow p <= c /\ np * x <= c /\ y pow (p - 1) = np /\ c < y pow p
        ==> x pow p < c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p - 1 = 0) /\ ~(p = 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `2 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x pow (p - 1) * x = x pow p` (LABEL_TAC "xp") THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_LE] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `c <= &0 pow p` THEN ASM_REWRITE_TAC[REAL_POW_ZERO] THEN
    UNDISCH_TAC `&0 < c` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `np <= x pow (p - 1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`np:real`; `x pow (p - 1)`; `x:real`] REAL_LE_RMUL_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:real) <= x` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `p - 1` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `y:real`; `x:real`] REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`x pow p <= c`; `c < y pow p`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two sections ez and de over u are CLOSE within |lam| if in every fibre    *)
(* over u and for every disc coordinate z of that fibre                      *)
(* (component_chart_coordinate, FLT/mg_cover_k0.ml) that vanishes at         *)
(* the place of ez, the value of z at the place of de has absolute value at  *)
(* most |lam|.                                                               *)
(* ------------------------------------------------------------------------- *)

let curve_chart_section_close = new_definition
 `curve_chart_section_close (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (abv:A->real) (fb:C ring) (w:B->bool,r:B->C)
        (dom:(B->bool)->bool,pm:(B->bool)->(C->bool))
        (u:(C->bool)->bool) (ez:(B->bool)frag,de:(B->bool)frag) (lam:A) <=>
        !y z Q Q'.
           y IN u /\
           component_chart_coordinate (k,l) h v fb (w,r) (dom,pm) y z /\
           Q IN dom /\ pm Q = y /\ dest_frag ez Q = &1 /\
           curve_eval (k,l) h Q z = ring_0 k /\
           Q' IN dom /\ pm Q' = y /\ dest_frag de Q' = &1
           ==> abv(curve_eval (k,l) h Q' z) <= abv lam`;;

(* ------------------------------------------------------------------------- *)
(* Every place Q of a fibre off the nodes is the zero of a disc coordinate   *)
(* of that fibre (a coordinate of the chart, shifted by its value at Q).     *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_COORDINATE_AT = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom nodes pm y Q.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
        curve_place_degree (subfield_generated fb (IMAGE s v),fb) I y = 1 /\
        ~(y IN nodes) /\ Q IN dom /\ pm Q = y
        ==> ?z. component_chart_coordinate (k,l) h v fb (w,r) (dom,pm) y z /\
                curve_eval (k,l) h Q z = ring_0 k`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub ch dsc pd deg feb yp yd yn qd qy" THEN
  USE_THEN "dsc" (MP_TAC o SPEC `y:C->bool` o
    GEN_REWRITE_RULE I [COMPONENT_CHART_DISCS_COORDINATE]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:B` (MP_TAC o
    GEN_REWRITE_RULE I [component_chart_coordinate])) THEN
  INTRO_TAC "z0w z0n z0o z0l z0b" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
    `z0:B`; `Q:B->bool`] COMPONENT_CHART_FIBRE_COORDINATE_SHIFT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `z:B = ring_sub l z0 (h(curve_eval (k,l) (h:A->B) Q z0))` THEN
  INTRO_TAC "zw zo zl" THEN EXISTS_TAC `z:B` THEN CONJ_TAC THENL
   [MATCH_MP_TAC COMPONENT_CHART_COORDINATE_REGULAR THEN
    MAP_EVERY EXISTS_TAC [`s:A->C`; `nodes:(C->bool)->bool`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "zl" (MP_TAC o SPEC `P:B->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REMOVE_THEN "zl" (MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]]);;

(* ========================================================================= *)
(* 2. ONE CHART: THE FIBRES OF A KUMMER FUNCTION AND OF A SUM.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One fibre of a function gf = 1 + c eps whose divisor on the fibre of y is *)
(* p (Q' - Q): with a coordinate z that vanishes at Q and has the value a at *)
(* Q', |a|^p <= |c| and |p| |a| <= |c|; the residue of eps has a pole of     *)
(* order at most p at y, and at most a simple pole if |a|^p < |c|. (The      *)
(* polar part is COMPONENT_CHART_FIBRE_POLAR_PART_PRIME of FLT/              *)
(* mg_cover_fibre_local.ml at b = 0.)                                        *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_KUMMER_FIBRE = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom nodes pm y z Q Q' a p c eps gf.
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
        Q IN dom /\ pm Q = y /\ curve_eval (k,l) h Q z = ring_0 k /\
        Q' IN dom /\ pm Q' = y /\ curve_eval (k,l) h Q' z = a /\
        prime p /\ c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
        eps IN w /\ gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
        (!P. P IN dom /\ pm P = y
             ==> curve_ord l P gf =
                 &p * ((if P = Q' then &1 else &0) -
                       (if P = Q then &1 else &0)))
        ==> abv a pow p <= abv c /\
            abv(ring_of_num k p) * abv a <= abv c /\
            (~(r eps = ring_0 fb) ==> -- &p <= curve_ord fb y (r eps)) /\
            (abv a pow p < abv c /\ ~(r eps = ring_0 fb)
             ==> -- &1 <= curve_ord fb y (r eps))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub ch pd deg ff feb kb yp yn zw zo zl qd qy qz
             q'd q'y q'z pp cv c0 ci ew ge og" THEN
  USE_THEN "fe" (fun th -> LABEL_TAC "fk"
    (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th)))) THEN
  USE_THEN "ch" (fun th -> LABEL_TAC "rp"
    (el 0 (CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th)))) THEN
  USE_THEN "vs" (fun th -> LABEL_TAC "vk" (GEN_REWRITE_RULE I [SUBSET]
    (MATCH_MP SUBRING_OF_IMP_SUBSET
      (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th)))))) THEN
  USE_THEN "pp" (LABEL_TAC "p2" o MATCH_MP PRIME_GE_2) THEN
  USE_THEN "fk" (LABEL_TAC "nt" o MATCH_MP FIELD_NONTRIVIAL) THEN
  USE_THEN "cv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk th))) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` (LABEL_TAC "ak") THENL
   [USE_THEN "q'z" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(abv:A->real) a < &1` (LABEL_TAC "a1") THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `a:A`]
      ABSOLUTE_VALUE_UNIT_BALL_NONUNIT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "zl" (MP_TAC o SPEC `Q':B->bool`) THEN
    USE_THEN "q'd" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "q'y" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "q'z" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (abv:A->real) a /\ &0 < abv(c:A) /\
    &0 <= abv(ring_of_num k p:A)`
  (CONJUNCTS_THEN2 (LABEL_TAC "a0") (CONJUNCTS_THEN2 (LABEL_TAC "cp")
    (LABEL_TAC "np"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS;
      MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT;
      MATCH_MP_TAC ABSOLUTE_VALUE_POS] THEN
    EXISTS_TAC `k:A ring` THEN REWRITE_TAC[RING_OF_NUM] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
    `z:B`; `Q':B->bool`; `Q:B->bool`; `Q:B->bool`; `a:A`; `ring_0 k:A`;
    `p:num`; `c:A`; `eps:B`; `gf:B`]
   COMPONENT_CHART_FIBRE_POLAR_PART_PRIME) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "og" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    MP_TAC(SPECL [`1`; `p:num`] INT_OF_NUM_SUB) THEN ANTS_TAC THENL
     [UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `x1:A = ring_div k (ring_sub k (ring_0 k)
                         (ring_mul k (ring_of_num k p) a)) c` THEN
  ABBREV_TAC `x2:A = ring_div k (ring_pow k (ring_neg k a) p) c` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x1v") (CONJUNCTS_THEN2
   (LABEL_TAC "x2v") (LABEL_TAC "pol"))) THEN
  SUBGOAL_THEN
   `(abv:A->real) a pow p <= abv(c:A) /\
    abv(ring_of_num k p:A) * abv a <= abv c`
  (CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THENL
   [SUBGOAL_THEN
     `(abv:A->real) (ring_pow k (ring_neg k a) p) = abv a pow p /\
      abv(ring_sub k (ring_0 k) (ring_mul k (ring_of_num k p) a):A) =
      abv(ring_of_num k p:A) * abv a`
    (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")) THENL
     [ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_NEG;
                   ABSOLUTE_VALUE_MUL; RING_NEG; RING_MUL; RING_OF_NUM;
                   RING_SUB_LZERO];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `abv:A->real`; `v:A->bool`;
        `ring_pow k (ring_neg k a) p:A`; `c:A`]
       ABSOLUTE_VALUE_LE_UNIT_BALL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_SIMP_TAC[RING_POW; RING_NEG];
        ALL_TAC] THEN
      USE_THEN "e1" (fun e1 -> USE_THEN "c0" (fun c0 ->
        USE_THEN "x2v" (fun xv -> REWRITE_TAC
         [e1; c0; xv;
          ASSUME `ring_div k (ring_pow k (ring_neg k a) p) c:A = x2`])));
      MP_TAC(ISPECL
       [`k:A ring`; `abv:A->real`; `v:A->bool`;
        `ring_sub k (ring_0 k) (ring_mul k (ring_of_num k p) a):A`; `c:A`]
       ABSOLUTE_VALUE_LE_UNIT_BALL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_SIMP_TAC[RING_SUB; RING_0; RING_MUL; RING_OF_NUM];
        ALL_TAC] THEN
      USE_THEN "e2" (fun e2 -> USE_THEN "c0" (fun c0 ->
        USE_THEN "x1v" (fun xv -> REWRITE_TAC
         [e2; c0; xv;
          ASSUME `ring_div k (ring_sub k (ring_0 k)
                     (ring_mul k (ring_of_num k p) a)) c:A = x1`])))];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(r:B->C) eps = ring_0 fb` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(abv:A->real) (ring_of_num k p) * abv(a:A) pow 2 < abv(c:A)`
  (fun th -> REMOVE_THEN "pol" (MP_TAC o C MP th)) THENL
   [REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(abv:A->real) c * abv(a:A)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rg:C` (CONJUNCTS_THEN2 (LABEL_TAC "rgy")
   (LABEL_TAC "re"))) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `(r:B->C) z`; `rg:C`; `(s:A->C) x2`; `(s:A->C) x1`;
    `(r:B->C) eps`; `p:num`] CURVE_ORD_POLAR_TWO) THEN
  REWRITE_TAC[I_THM; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "rp" (fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS(MATCH_MP
        REGULAR_PROLONGATION_HOM_FACTS th)))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kb" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kb" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `2 <= p` THEN ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sim")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN USE_THEN "sim" MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x2:A`]
   REGULAR_PROLONGATION_RESIDUE_SMALL) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "vk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_THEN `ring_div k (ring_pow k (ring_neg k a) p) c:A = x2`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_NEG;
                 RING_POW; RING_NEG; REAL_LT_LDIV_EQ; REAL_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer function on one chart, in divisor form: gf = 1 + c eps has the *)
(* divisor p (de - ez) on the chart, de and ez sections over u. Then the     *)
(* residue of eps, if it is not 0, has poles of order at most p at the       *)
(* places of u and no other pole off the nodes; the poles are simple if      *)
(* |c| < |lam|^p, where |lam|^(p - 1) = |p|; and if |c| <= |lam|^p the       *)
(* sections ez and de are close within |lam|.                                *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_KUMMER_POLES = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom nodes pm u ez de p c eps gf
    lam.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        FINITE u /\
        (!y. y IN u
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                 ~(y IN nodes)) /\
        curve_chart_section (dom,pm) u ez /\
        curve_chart_section (dom,pm) u de /\
        prime p /\ c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
        eps IN w /\ gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
        (!P. P IN dom
             ==> curve_ord l P gf =
                 &p * (dest_frag de P - dest_frag ez P)) /\
        lam IN ring_carrier k
        ==> (~(r eps = ring_0 fb)
             ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                     ~(y IN nodes)
                     ==> &0 <= curve_ord fb y (r eps) +
                               (if y IN u then &p else &0)) /\
            (~(r eps = ring_0 fb) /\ abv c < abv lam pow p /\
             abv lam pow (p - 1) = abv(ring_of_num k p)
             ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                     ~(y IN nodes)
                     ==> &0 <= curve_ord fb y (r eps) +
                               (if y IN u then &1 else &0)) /\
            (abv c <= abv lam pow p
             ==> curve_chart_section_close (k,l) h v abv fb (w,r) (dom,pm) u
                   (ez,de) lam)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub ch dsc pd deg ff feb kb degb fu up sez sde
             pp cv c0 ci ew ge og lk" THEN
  USE_THEN "fe" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th) in
    LABEL_TAC "fk" (el 0 ths) THEN LABEL_TAC "fl" (el 1 ths) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "ch" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "rp" (el 0 ths) THEN LABEL_TAC "dpl" (el 1 ths)) THEN
  USE_THEN "vs" (fun th -> LABEL_TAC "vk" (GEN_REWRITE_RULE I [SUBSET]
    (MATCH_MP SUBRING_OF_IMP_SUBSET
      (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th)))))) THEN
  USE_THEN "pp" (LABEL_TAC "p2" o MATCH_MP PRIME_GE_2) THEN
  USE_THEN "cv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk th))) THEN
  USE_THEN "ew" (fun th -> USE_THEN "rp" (fun rp -> LABEL_TAC "ec"
    (MATCH_MP (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))
              th))) THEN
  SUBGOAL_THEN `(gf:B) IN ring_carrier l` (LABEL_TAC "gc") THENL
   [USE_THEN "ge" SUBST1_TAC THEN MATCH_MP_TAC RING_ADD THEN
    REWRITE_TAC[RING_1] THEN MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (abv:A->real) lam /\ &0 < abv(c:A)`
  (CONJUNCTS_THEN2 (LABEL_TAC "l0") (LABEL_TAC "cp")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS; MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT] THEN
    EXISTS_TAC `k:A ring` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z Q Q'.
        y IN u /\
        component_chart_coordinate (k,l) (h:A->B) v (fb:C ring) (w,r)
          (dom,pm) y z /\
        Q IN dom /\ pm Q = y /\ dest_frag ez Q = &1 /\
        curve_eval (k,l) h Q z = ring_0 k /\
        Q' IN dom /\ pm Q' = y /\ dest_frag de Q' = &1
        ==> abv(curve_eval (k,l) h Q' z) pow p <= abv c /\
            abv(ring_of_num k p) * abv(curve_eval (k,l) h Q' z) <= abv c /\
            (~(r eps = ring_0 fb) ==> -- &p <= curve_ord fb y (r eps)) /\
            (abv(curve_eval (k,l) h Q' z) pow p < abv c /\
             ~(r eps = ring_0 fb)
             ==> -- &1 <= curve_ord fb y (r eps))`
  (LABEL_TAC "claim") THENL
   [REPEAT GEN_TAC THEN INTRO_TAC "yu zc qd qy eq qz q'd q'y dq'" THEN
    USE_THEN "zc" (MP_TAC o GEN_REWRITE_RULE I
     [component_chart_coordinate]) THEN
    INTRO_TAC "zw zn zo zl zb" THEN
    USE_THEN "yu" (fun th -> USE_THEN "up" (fun up ->
      STRIP_ASSUME_TAC(MATCH_MP up th))) THEN
    MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `u:(C->bool)->bool`; `ez:(B->bool)frag`; `y:C->bool`; `Q:B->bool`]
     CURVE_CHART_SECTION_POINT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "fe1")] THEN
    MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `u:(C->bool)->bool`; `de:(B->bool)frag`; `y:C->bool`; `Q':B->bool`]
     CURVE_CHART_SECTION_POINT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "fd1")] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
      `z:B`; `Q:B->bool`; `Q':B->bool`; `curve_eval (k,l) (h:A->B) Q' z`;
      `p:num`; `c:A`; `eps:B`; `gf:B`] COMPONENT_CHART_KUMMER_FIBRE) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> USE_THEN "og" (fun og ->
      SUBST1_TAC(MATCH_MP og (CONJUNCT1 th)))) THEN
    FIRST_ASSUM(fun th -> USE_THEN "fd1" (fun f -> USE_THEN "fe1" (fun g ->
      REWRITE_TAC[MATCH_MP f th; MATCH_MP g th])));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN u
        ==> ?z Q Q'.
              component_chart_coordinate (k,l) (h:A->B) v (fb:C ring) (w,r)
                (dom,pm) y z /\
              Q IN dom /\ pm Q = y /\ dest_frag ez Q = &1 /\
              curve_eval (k,l) h Q z = ring_0 k /\
              Q' IN dom /\ pm Q' = y /\ dest_frag de Q' = &1`
  (LABEL_TAC "on") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_THEN(LABEL_TAC "yu") THEN
    USE_THEN "yu" (fun th -> USE_THEN "up" (fun up ->
      STRIP_ASSUME_TAC(MATCH_MP up th))) THEN
    MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `u:(C->bool)->bool`; `ez:(B->bool)frag`; `y:C->bool`]
     CURVE_CHART_SECTION_FIBRE) THEN
    MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `u:(C->bool)->bool`; `de:(B->bool)frag`; `y:C->bool`]
     CURVE_CHART_SECTION_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q':B->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
      `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
      `Q:B->bool`] COMPONENT_CHART_COORDINATE_AT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`z:B`; `Q:B->bool`; `Q':B->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((r:B->C) eps = ring_0 fb)
    ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
            ~(y IN nodes) /\ ~(y IN u)
            ==> &0 <= curve_ord fb y (r eps)`
  (LABEL_TAC "off") THENL
   [DISCH_TAC THEN X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `eps:B`; `y:C->bool`]
     COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pd1") (LABEL_TAC "py")) THEN
    MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `u:(C->bool)->bool`; `ez:(B->bool)frag`; `y:C->bool`]
     CURVE_CHART_SECTION_FIBRE) THEN
    MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `u:(C->bool)->bool`; `de:(B->bool)frag`; `y:C->bool`]
     CURVE_CHART_SECTION_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    USE_THEN "pd1" (fun th -> USE_THEN "og" (fun og ->
      MP_TAC(MATCH_MP og th))) THEN
    REWRITE_TAC[ASSUME `dest_frag (de:(B->bool)frag) P = &0`;
                ASSUME `dest_frag (ez:(B->bool)frag) P = &0`;
                INT_SUB_REFL; INT_MUL_RZERO] THEN
    DISCH_THEN(LABEL_TAC "og0") THEN
    USE_THEN "pd1" (fun th -> USE_THEN "dpl" (fun dpl ->
      LABEL_TAC "pp1" (MATCH_MP dpl th))) THEN
    USE_THEN "pp1" (fun th -> USE_THEN "deg" (fun dg ->
      LABEL_TAC "dg1" (MATCH_MP dg th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "og0" SUBST1_TAC THEN REWRITE_TAC[INT_LE_REFL];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`; `c:A`;
      `eps:B`] CURVE_PLACE_ONE_ADD_SMUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(LABEL_TAC "re") THEN X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(y:C->bool) IN u` THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "on" (MP_TAC o C MATCH_MP (ASSUME `(y:C->bool) IN u`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `Q:B->bool`
       (X_CHOOSE_THEN `Q':B->bool` (LABEL_TAC "dat")))) THEN
      USE_THEN "claim" (fun cl -> USE_THEN "dat" (fun dat ->
        USE_THEN "re" (fun re -> MP_TAC(MP
         (el 2 (CONJUNCTS(MATCH_MP cl
           (CONJ (ASSUME `(y:C->bool) IN u`) dat)))) re)))) THEN
      INT_ARITH_TAC;
      USE_THEN "off" (fun off -> USE_THEN "re" (fun re ->
        MP_TAC(SPEC `y:C->bool` (MP off re)))) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "re") (CONJUNCTS_THEN2
     (LABEL_TAC "sm") (LABEL_TAC "lp"))) THEN
    X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(y:C->bool) IN u` THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "on" (MP_TAC o C MATCH_MP (ASSUME `(y:C->bool) IN u`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `Q:B->bool`
       (X_CHOOSE_THEN `Q':B->bool` (LABEL_TAC "dat")))) THEN
      USE_THEN "claim" (fun cl -> USE_THEN "dat" (fun dat ->
        MP_TAC(MATCH_MP cl (CONJ (ASSUME `(y:C->bool) IN u`) dat)))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b1") (CONJUNCTS_THEN2
       (LABEL_TAC "b2") (LABEL_TAC "b4" o CONJUNCT2))) THEN
      MP_TAC(SPECL
       [`p:num`; `(abv:A->real) (curve_eval (k,l) (h:A->B) Q' z)`;
        `(abv:A->real) lam`; `(abv:A->real) c`;
        `(abv:A->real) (ring_of_num k p)`] REAL_POW_KUMMER_SMALL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
        REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC] THEN
      USE_THEN "b4" (fun b4 -> USE_THEN "re" (fun re ->
        MP_TAC(MP b4 (CONJ
         (ASSUME `(abv:A->real) (curve_eval (k,l) (h:A->B) Q' z) pow p <
                  abv(c:A)`) re)))) THEN
      INT_ARITH_TAC;
      USE_THEN "off" (fun off -> USE_THEN "re" (fun re ->
        MP_TAC(SPEC `y:C->bool` (MP off re)))) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    DISCH_THEN(LABEL_TAC "le") THEN
    REWRITE_TAC[curve_chart_section_close] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "claim" (fun cl ->
      ASSUME_TAC(CONJUNCT1(MATCH_MP cl th)))) THEN
    MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `p:num` THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `2 <= p` THEN ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abv:A->real) c` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A function of a sum on one chart: fi = 1 + c eps has the divisor          *)
(* de1 + de2 - de0 - ez on the chart, all four sections over u. If ez and    *)
(* de1 are close within |lam| and |lam| <= |c|, then the residue of eps, if  *)
(* it is not 0, has at most simple poles at the places of u and no other     *)
(* pole off the nodes. (The polar part is COMPONENT_CHART_FIBRE_POLAR_PART_  *)
(* ADD of FLT/mg_cover_fibre_local.ml; its coefficient of 1 / u^2 is         *)
(* the residue of a1 a2 / c, a1 and a2 the coordinates of de1 and de2, and   *)
(* |a1 a2| < |lam|.)                                                         *)
(* ------------------------------------------------------------------------- *)

let COMPONENT_CHART_ADD_SIMPLE_POLES = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w r dom nodes pm u ez de0 de1 de2
    c eps fi lam.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!x. x IN ring_carrier k ==> (x IN v <=> abv x <= &1)) /\
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        component_chart_discs (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        (!P. curve_place (k,l) h P ==> curve_place_degree (k,l) h P = 1) /\
        field fb /\
        field_extension (subfield_generated fb (IMAGE s v),fb) I /\
        ring_carrier (subfield_generated fb (IMAGE s v)) = IMAGE s v /\
        (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y
             ==> curve_place_degree
                  (subfield_generated fb (IMAGE s v),fb) I y = 1) /\
        FINITE u /\
        (!y. y IN u
             ==> curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                 ~(y IN nodes)) /\
        curve_chart_section (dom,pm) u ez /\
        curve_chart_section (dom,pm) u de0 /\
        curve_chart_section (dom,pm) u de1 /\
        curve_chart_section (dom,pm) u de2 /\
        c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
        eps IN w /\ fi = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
        (!P. P IN dom
             ==> curve_ord l P fi =
                 (dest_frag de1 P + dest_frag de2 P) -
                 (dest_frag de0 P + dest_frag ez P)) /\
        curve_chart_section_close (k,l) h v abv fb (w,r) (dom,pm) u
          (ez,de1) lam /\
        abv lam <= abv c /\ ~(r eps = ring_0 fb)
        ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN nodes)
                ==> &0 <= curve_ord fb y (r eps) +
                          (if y IN u then &1 else &0)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub ch dsc pd deg ff feb kb degb fu up sez s0 s1 s2
             cv c0 ci ew ge og cl lc re" THEN
  USE_THEN "fe" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th) in
    LABEL_TAC "fk" (el 0 ths) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "ch" (fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP th) in
    LABEL_TAC "rp" (el 0 ths) THEN LABEL_TAC "dpl" (el 1 ths)) THEN
  USE_THEN "vs" (fun th -> LABEL_TAC "vk" (GEN_REWRITE_RULE I [SUBSET]
    (MATCH_MP SUBRING_OF_IMP_SUBSET
      (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th)))))) THEN
  USE_THEN "cv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk th))) THEN
  USE_THEN "ew" (fun th -> USE_THEN "rp" (fun rp -> LABEL_TAC "ec"
    (MATCH_MP (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))
              th))) THEN
  SUBGOAL_THEN `(fi:B) IN ring_carrier l` (LABEL_TAC "gc") THENL
   [USE_THEN "ge" SUBST1_TAC THEN MATCH_MP_TAC RING_ADD THEN
    REWRITE_TAC[RING_1] THEN MATCH_MP_TAC RING_MUL THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (abv:A->real) c` (LABEL_TAC "cp") THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
        ~(y IN nodes) /\ ~(y IN u)
        ==> &0 <= curve_ord fb y ((r:B->C) eps)`
  (LABEL_TAC "off") THENL
   [X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `eps:B`; `y:C->bool`]
     COMPONENT_CHART_ORD_RESIDUE_FIBRE_NONNEG) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pd1") (LABEL_TAC "py")) THEN
    MAP_EVERY (fun d -> MP_TAC(ISPECL
     [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
      `u:(C->bool)->bool`; d; `y:C->bool`] CURVE_CHART_SECTION_FIBRE))
     [`de2:(B->bool)frag`; `de1:(B->bool)frag`; `de0:(B->bool)frag`;
      `ez:(B->bool)frag`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP th
     (CONJ (ASSUME `(P:B->bool) IN dom`)
           (ASSUME `(pm:(B->bool)->(C->bool)) P = y`))))) THEN
    USE_THEN "pd1" (fun th -> USE_THEN "og" (fun og ->
      MP_TAC(MATCH_MP og th))) THEN
    REWRITE_TAC[ASSUME `dest_frag (de1:(B->bool)frag) P = &0`;
                ASSUME `dest_frag (de2:(B->bool)frag) P = &0`;
                ASSUME `dest_frag (de0:(B->bool)frag) P = &0`;
                ASSUME `dest_frag (ez:(B->bool)frag) P = &0`;
                INT_ADD_LID; INT_SUB_REFL] THEN
    DISCH_THEN(LABEL_TAC "og0") THEN
    USE_THEN "pd1" (fun th -> USE_THEN "dpl" (fun dpl ->
      LABEL_TAC "pp1" (MATCH_MP dpl th))) THEN
    USE_THEN "pp1" (fun th -> USE_THEN "deg" (fun dg ->
      LABEL_TAC "dg1" (MATCH_MP dg th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `fi:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "og0" SUBST1_TAC THEN REWRITE_TAC[INT_LE_REFL];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `fi:B`; `c:A`;
      `eps:B`] CURVE_PLACE_ONE_ADD_SMUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2)];
    ALL_TAC] THEN
  X_GEN_TAC `y:C->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yp") (LABEL_TAC "yn")) THEN
  ASM_CASES_TAC `(y:C->bool) IN u` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REMOVE_THEN "off" (MP_TAC o SPEC `y:C->bool`) THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC] THEN
  POP_ASSUM(LABEL_TAC "yu") THEN
  MAP_EVERY (fun d -> MP_TAC(ISPECL
   [`dom:(B->bool)->bool`; `pm:(B->bool)->(C->bool)`;
    `u:(C->bool)->bool`; d; `y:C->bool`] CURVE_CHART_SECTION_FIBRE))
   [`de2:(B->bool)frag`; `de1:(B->bool)frag`; `de0:(B->bool)frag`;
    `ez:(B->bool)frag`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "qd")
   (CONJUNCTS_THEN2 (LABEL_TAC "qy") (CONJUNCTS_THEN2 (LABEL_TAC "qe")
     (LABEL_TAC "fq"))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q0:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "q0d")
   (CONJUNCTS_THEN2 (LABEL_TAC "q0y") (CONJUNCTS_THEN2 (LABEL_TAC "q0e")
     (LABEL_TAC "f0"))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q1:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "q1d")
   (CONJUNCTS_THEN2 (LABEL_TAC "q1y") (CONJUNCTS_THEN2 (LABEL_TAC "q1e")
     (LABEL_TAC "f1"))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Q2:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "q2d")
   (CONJUNCTS_THEN2 (LABEL_TAC "q2y") (CONJUNCTS_THEN2 (LABEL_TAC "q2e")
     (LABEL_TAC "f2"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
    `Q:B->bool`] COMPONENT_CHART_COORDINATE_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "degb" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 (LABEL_TAC "zc")
   (LABEL_TAC "qz"))) THEN
  USE_THEN "zc" (MP_TAC o GEN_REWRITE_RULE I
   [component_chart_coordinate]) THEN
  INTRO_TAC "zw zn zo zl zb" THEN
  USE_THEN "cl" (MP_TAC o SPECL
    [`y:C->bool`; `z:B`; `Q:B->bool`; `Q1:B->bool`] o
    GEN_REWRITE_RULE I [curve_chart_section_close]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "a1l") THEN
  SUBGOAL_THEN
   `(abv:A->real) (curve_eval (k,l) (h:A->B) Q2 z) < &1 /\
    &0 <= abv(curve_eval (k,l) h Q2 z) /\
    abv(curve_eval (k,l) h Q1 z) <= abv(c:A)`
  (CONJUNCTS_THEN2 (LABEL_TAC "a21") (CONJUNCTS_THEN2 (LABEL_TAC "a20")
    (LABEL_TAC "a1c"))) THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`;
        `curve_eval (k,l) (h:A->B) Q2 z`]
        ABSOLUTE_VALUE_UNIT_BALL_NONUNIT) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "zl" (MP_TAC o SPEC `Q2:B->bool`) THEN
      USE_THEN "q2d" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "q2y" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
      MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abv:A->real) lam` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `a1:A = curve_eval (k,l) (h:A->B) Q1 z` THEN
  ABBREV_TAC `a2:A = curve_eval (k,l) (h:A->B) Q2 z` THEN
  ABBREV_TAC `a0:A = curve_eval (k,l) (h:A->B) Q0 z` THEN
  SUBGOAL_THEN
   `(a1:A) IN ring_carrier k /\ (a2:A) IN ring_carrier k /\
    (a0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a1"; "a2"; "a0"] THEN
    REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`;
    `nodes:(C->bool)->bool`; `pm:(B->bool)->(C->bool)`; `y:C->bool`;
    `z:B`; `Q1:B->bool`; `Q2:B->bool`; `Q0:B->bool`; `Q:B->bool`;
    `a1:A`; `a2:A`; `a0:A`; `c:A`; `eps:B`; `fi:B`]
   COMPONENT_CHART_FIBRE_POLAR_PART_ADD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> USE_THEN "og" (fun og ->
      SUBST1_TAC(MATCH_MP og (CONJUNCT1 th)))) THEN
    FIRST_ASSUM(fun th -> USE_THEN "f1" (fun g1 -> USE_THEN "f2" (fun g2 ->
      USE_THEN "f0" (fun g0 -> USE_THEN "fq" (fun gq ->
        REWRITE_TAC[MATCH_MP g1 th; MATCH_MP g2 th; MATCH_MP g0 th;
                    MATCH_MP gq th])))));
    ALL_TAC] THEN
  ABBREV_TAC
   `x1:A = ring_div k (ring_sub k a0 (ring_add k a1 a2)) c` THEN
  ABBREV_TAC `x2:A = ring_div k (ring_mul k a1 a2) c` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "x1v") (CONJUNCTS_THEN2
   (LABEL_TAC "x2v") (X_CHOOSE_THEN `rg:C` (CONJUNCTS_THEN2
     (LABEL_TAC "rgy") (LABEL_TAC "rex"))))) THEN
  SUBGOAL_THEN `(s:A->C) x2 = ring_0 fb` (LABEL_TAC "sx") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x2:A`]
     REGULAR_PROLONGATION_RESIDUE_SMALL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "vk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(abv:A->real) a1 * abv(a2:A) < abv(c:A)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `(abv:A->real) c * abv(a2:A)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    UNDISCH_THEN `ring_div k (ring_mul k a1 a2) c:A = x2`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_MUL; RING_MUL;
                 REAL_LT_LDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `y:C->bool`; `(r:B->C) z`; `rg:C`; `(s:A->C) x2`; `(s:A->C) x1`;
    `(r:B->C) eps`; `2`] CURVE_ORD_POLAR_TWO) THEN
  REWRITE_TAC[I_THM; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "rp" (fun th -> MATCH_MP_TAC(el 3 (CONJUNCTS(MATCH_MP
        REGULAR_PROLONGATION_HOM_FACTS th)))) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kb" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "kb" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "sx" (fun th -> REWRITE_TAC[th]) THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* 3. THE COVERING: RESIDUES WITH SIMPLE POLES, THE NORMAL FORM AT A PLACE,  *)
(* THE THREE CASES.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The facts of a covering that the proofs below use, as labelled            *)
(* assumptions (from the assumption "cov").                                  *)
(* ------------------------------------------------------------------------- *)

let WILD_COVER_TAC =
  USE_THEN "cov" (fun th ->
    let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
    and f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)
    and c1,c2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th)
    and d1,d2 = CONJ_PAIR(MATCH_MP CURVE_TWO_COMPONENT_COVERING_DISCS th)
    and n = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    let i1 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c1)
    and i2 = CONJUNCTS(MATCH_MP COMPONENT_CHART_IMP c2) in
    MAP_EVERY (fun (s,t) -> LABEL_TAC s t)
     ["fe",el 0 b; "vs",el 4 b; "av",el 5 b; "ub",el 6 b;
      "fk",el 0 f; "fl",el 1 f; "hom",el 2 f; "pd",el 3 f; "deg",el 4 f;
      "rp1",el 5 f; "rp2",el 6 f; "ff",el 7 f; "feb",el 8 f; "kb",el 10 f;
      "degb",el 12 f; "vk",el 13 f; "ch1",c1; "ch2",c2; "dsc1",d1;
      "dsc2",d2; "m0",el 0 n; "nd",el 5 n; "dp1",el 1 i1; "dp2",el 1 i2;
      "np1",el 3 i1; "np2",el 3 i2]);;

(* ------------------------------------------------------------------------- *)
(* A function eps that is integral on both charts, has no pole on the        *)
(* annulus of the node 0 and vanishes at a place R of that annulus: if its   *)
(* two residues are one and the same constant, that constant is 0.           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUES_CONSTANT_ZERO = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !eps R c0.
           eps IN w1 /\ eps IN w2 /\
           (!P. P IN adom 0 ==> &0 <= curve_ord l P eps) /\
           R IN adom 0 /\ curve_eval (k,l) h R eps = ring_0 k /\
           c0 IN IMAGE s v /\ r1 eps = c0 /\ r2 eps = c0
           ==> c0 = ring_0 fb`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "e1 e2 ann ra ev cc r1e r2e" THEN WILD_COVER_TAC THEN
  ASM_CASES_TAC `c0 = ring_0 (fb:C ring)` THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "cn") THEN
  SUBGOAL_THEN
   `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
               ((xs:num->C->bool) 0) c0 = c0`
  (LABEL_TAC "ec") THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) 0`; `c0:C`] CURVE_EVAL_CONST) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "np1" MATCH_MP_TAC THEN
      USE_THEN "nd" (fun nd -> USE_THEN "m0" (fun m0 ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP nd m0))));
      USE_THEN "kb" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL [`0`; `eps:B`; `R:B->bool`] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_EVAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "r1e" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "r2e" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "ev" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "r1e" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ec" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zv") (LABEL_TAC "sz")) THEN
  USE_THEN "sz" (SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_0 k:A` o last o CONJUNCTS) THEN
  USE_THEN "zv" (fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* A function eps that is integral on both charts, has no pole on the annuli *)
(* and vanishes at a place R of the annulus of the node 0: if its residues   *)
(* have at most simple poles on u1 and on u2 (places in general position)    *)
(* and no other pole off the nodes, both residues are 0. (By CURVE_COVER_    *)
(* RESIDUES_CONSTANT of FLT/mg_cover_sp.ml the residues are one              *)
(* constant.)                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SIMPLE_POLES_ZERO = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 eps R.
           curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
             (u1,u2) /\
           eps IN w1 /\ eps IN w2 /\
           (!e P. e < m /\ P IN adom e ==> &0 <= curve_ord l P eps) /\
           R IN adom 0 /\ curve_eval (k,l) h R eps = ring_0 k /\
           (~(r1 eps = ring_0 fb)
            ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN nodes1)
                    ==> &0 <= curve_ord fb y (r1 eps) +
                              (if y IN u1 then &1 else &0)) /\
           (~(r2 eps = ring_0 fb)
            ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN nodes2)
                    ==> &0 <= curve_ord fb y (r2 eps) +
                              (if y IN u2 then &1 else &0))
           ==> r1 eps = ring_0 fb /\ r2 eps = ring_0 fb`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "gpos e1 e2 ann ra ev o1 o2" THEN WILD_COVER_TAC THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_ord fb ((xs:num->C->bool) e) (ring_1 fb) = &0 /\
            curve_ord fb ((xt:num->C->bool) e) (ring_1 fb) = &0 /\
            curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                       (xs e) (ring_1 fb) =
            curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       (xt e) (ring_1 fb)`
  (LABEL_TAC "gl1") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "nd" (fun nd -> FIRST_ASSUM(fun th ->
      STRIP_ASSUME_TAC(MATCH_MP nd th))) THEN
    USE_THEN "np1" (fun np -> FIRST_ASSUM(fun th ->
      ASSUME_TAC(MATCH_MP np th))) THEN
    USE_THEN "np2" (fun np -> FIRST_ASSUM(fun th ->
      ASSUME_TAC(MATCH_MP np th))) THEN
    MAP_EVERY (fun w ->
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; w] CURVE_ORD_1) THEN
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; w] CURVE_EVAL_1))
     [`(xs:num->C->bool) e`; `(xt:num->C->bool) e`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(~((r1:B->C) eps = ring_0 fb)
     ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
             ~(y IN nodes1)
             ==> &0 <= curve_ord fb y (r1 eps) +
                       curve_ord fb y (ring_1 fb) +
                       (if y IN u1 then &1 else &0)) /\
    (~((r2:B->C) eps = ring_0 fb)
     ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
             ~(y IN nodes2)
             ==> &0 <= curve_ord fb y (r2 eps) +
                       curve_ord fb y (ring_1 fb) +
                       (if y IN u2 then &1 else &0))`
  (CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THENL
   [CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`] CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ADD_LID] THENL
     [USE_THEN "o1" (fun th -> MATCH_MP_TAC(MP th
       (ASSUME `~((r1:B->C) eps = ring_0 fb)`)));
      USE_THEN "o2" (fun th -> MATCH_MP_TAC(MP th
       (ASSUME `~((r2:B->C) eps = ring_0 fb)`)))] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "ff" (ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  USE_THEN "e1" (fun th -> USE_THEN "rp1" (fun rp -> LABEL_TAC "c1"
    (MATCH_MP (el 3 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))
              th))) THEN
  USE_THEN "e2" (fun th -> USE_THEN "rp2" (fun rp -> LABEL_TAC "c2"
    (MATCH_MP (el 3 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))
              th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `eps:B`; `ring_1 (fb:C ring)`;
    `ring_1 (fb:C ring)`] CURVE_COVER_RESIDUES_CONSTANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  USE_THEN "c1" (fun th -> REWRITE_TAC[MATCH_MP RING_MUL_RID th]) THEN
  USE_THEN "c2" (fun th -> REWRITE_TAC[MATCH_MP RING_MUL_RID th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:C` (CONJUNCTS_THEN2 (LABEL_TAC "cc")
   (CONJUNCTS_THEN2 (LABEL_TAC "r1e") (LABEL_TAC "r2e")))) THEN
  USE_THEN "cov" (MP_TAC o SPECL [`eps:B`; `R:B->bool`; `c0:C`] o
    MATCH_MP CURVE_COVER_RESIDUES_CONSTANT_ZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `0` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The normal form at a given place: a good principal divisor dg with both   *)
(* reductions 0 is the divisor of a function that is integral with residue 1 *)
(* on both charts and has the value 1 at a GIVEN place R of the annulus of   *)
(* the node 0 (CURVE_COVER_NORMAL_FORM of FLT/mg_cover_k0.ml gives such      *)
(* a function for some place; its value at R is a unit of v with residue 1,  *)
(* by which it is divided). So products and quotients of such functions are  *)
(* again normalized at R.                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NORMAL_FORM_AT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !dg R.
           curve_cover_good_divisor (dom1,dom2) dg /\
           curve_chart_reduction (dom1,pm1) dg = frag_0 /\
           curve_chart_reduction (dom2,pm2) dg = frag_0 /\
           dg IN curve_principal_divisors (k,l) h /\
           R IN adom 0
           ==> ?gf. gf IN w1 /\ gf IN w2 /\ ~(gf = ring_0 l) /\
                    r1 gf = ring_1 fb /\ r2 gf = ring_1 fb /\
                    (!P. curve_place (k,l) h P
                         ==> curve_ord l P gf = dest_frag dg P) /\
                    gf IN R /\ curve_eval (k,l) h R gf = ring_1 k`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "gd rd1 rd2 pr ra" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `dg:(B->bool)frag`]
   CURVE_COVER_NORMAL_FORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:B` (X_CHOOSE_THEN `R0:B->bool` MP_TAC)) THEN
  INTRO_TAC "gw1 gw2 gn rg1 rg2 og ra0 gr0 ev0" THEN WILD_COVER_TAC THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  USE_THEN "ff" (LABEL_TAC "nt" o MATCH_MP FIELD_NONTRIVIAL) THEN
  USE_THEN "gw1" (fun th -> USE_THEN "rp1" (fun rp -> LABEL_TAC "gc"
    (MATCH_MP (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))
              th))) THEN
  SUBGOAL_THEN
   `!P. P IN (adom:num->(B->bool)->bool) 0
        ==> curve_place (k,l) (h:A->B) P /\ curve_ord l P (g0:B) = &0`
  (LABEL_TAC "a0") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "anp" (fun anp -> USE_THEN "m0" (fun m0 ->
      STRIP_ASSUME_TAC(MATCH_MP anp (CONJ m0
       (ASSUME `(P:B->bool) IN (adom:num->(B->bool)->bool) 0`))))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "og" (fun og -> SUBST1_TAC(MATCH_MP og
     (ASSUME `curve_place (k,l) (h:A->B) P`))) THEN
    USE_THEN "gan" (fun gan -> USE_THEN "gd" (fun gd ->
      USE_THEN "m0" (fun m0 -> ACCEPT_TAC(MATCH_MP gan (CONJ gd (CONJ m0
       (ASSUME `(P:B->bool) IN (adom:num->(B->bool)->bool) 0`)))))));
    ALL_TAC] THEN
  USE_THEN "a0" (fun a0 -> USE_THEN "ra" (fun ra ->
    let th = MATCH_MP a0 ra in
    LABEL_TAC "rpl" (CONJUNCT1 th) THEN LABEL_TAC "ro" (CONJUNCT2 th))) THEN
  USE_THEN "rpl" (fun th -> USE_THEN "deg" (fun dg ->
    LABEL_TAC "rdg" (MATCH_MP dg th))) THEN
  SUBGOAL_THEN `(g0:B) IN R` (LABEL_TAC "gr") THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g0:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "ro" SUBST1_TAC THEN REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL [`0`; `g0:B`; `R:B->bool`] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_EVAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "rg1" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rg2" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "a0" (fun a0 -> FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP a0 th; INT_LE_REFL]))];
    ALL_TAC] THEN
  ABBREV_TAC `bv = curve_eval (k,l) (h:A->B) R g0` THEN
  INTRO_TAC "bvv sb" THEN
  SUBGOAL_THEN `(s:A->C) bv = ring_1 fb` (LABEL_TAC "sb1") THENL
   [USE_THEN "sb" SUBST1_TAC THEN USE_THEN "rg1" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) 0`] CURVE_EVAL_1) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 SUBFIELD_GENERATED))] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "np1" MATCH_MP_TAC THEN
      USE_THEN "nd" (fun nd -> USE_THEN "m0" (fun m0 ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP nd m0))))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "sc" (el 0 ths) THEN LABEL_TAC "s1" (el 1 ths) THEN
    LABEL_TAC "shom" (el 2 ths) THEN MP_TAC(SPEC `bv:A` (el 3 ths))) THEN
  USE_THEN "bvv" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sb1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "nt" (fun th -> REWRITE_TAC[th; DE_MORGAN_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b0") (LABEL_TAC "biv")) THEN
  USE_THEN "bvv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "bk" (MATCH_MP vk th))) THEN
  SUBGOAL_THEN
   `ring_inv k (bv:A) IN ring_carrier k /\ ~(ring_inv k bv = ring_0 k) /\
    ring_inv k (ring_inv k bv) = bv /\
    ring_mul k (ring_inv k bv) bv = ring_1 k`
  (CONJUNCTS_THEN2 (LABEL_TAC "ik") (CONJUNCTS_THEN2 (LABEL_TAC "i0")
    (CONJUNCTS_THEN2 (LABEL_TAC "ii") (LABEL_TAC "im")))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fk" (fun fk -> USE_THEN "bk" (fun bk ->
        REWRITE_TAC[MATCH_MP FIELD_INV_EQ_0 (CONJ fk bk)])) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_INV_INV THEN
      USE_THEN "fk" (fun fk -> REWRITE_TAC[MATCH_MP FIELD_UNIT fk]) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_LINV THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `ib:A = ring_inv k bv` THEN
  SUBGOAL_THEN `(s:A->C) ib = ring_1 fb` (LABEL_TAC "si") THENL
   [USE_THEN "shom" (fun sh -> USE_THEN "biv" (fun iv ->
      USE_THEN "bvv" (fun bv ->
        MP_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP sh (CONJ iv bv))))))) THEN
    USE_THEN "im" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "s1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sb1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sc" (fun sc -> USE_THEN "biv" (fun iv -> REWRITE_TAC
     [MATCH_MP RING_MUL_RID (CONJUNCT2(MATCH_MP sc iv))])) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  USE_THEN "ik" (fun ik -> USE_THEN "rpl" (fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
    LABEL_TAC "rsub" (el 2 ths) THEN
    LABEL_TAC "hr" (MATCH_MP (el 6 ths) ik))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `g0:B`; `ib:A`]
   REGULAR_PROLONGATION_UNIT_SCALING) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `g0:B`; `ib:A`]
   REGULAR_PROLONGATION_UNIT_SCALING) THEN
  USE_THEN "rg1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "rg2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ii" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "si" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[MATCH_MP RING_MUL_LID (ISPEC `fb:C ring` RING_1)] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gf = ring_mul l ((h:A->B) ib) g0` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fw1") (CONJUNCTS_THEN2
   (LABEL_TAC "fr1") (LABEL_TAC "fn1"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fw2")
   (LABEL_TAC "fr2" o CONJUNCT1)) THEN
  EXISTS_TAC `gf:B` THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [DISCH_THEN(fun th -> USE_THEN "fn1" (MP_TAC o REWRITE_RULE[th])) THEN
    USE_THEN "rp1" (fun rp -> REWRITE_TAC
     [el 4 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp))]);
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "gf" THEN
    USE_THEN "og" (fun og -> FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP og th)])) THEN
    MATCH_MP_TAC CURVE_ORD_SMUL THEN EXISTS_TAC `k:A ring` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    EXPAND_TAC "gf" THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    EXPAND_TAC "gf" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `(h:A->B) ib`;
      `g0:B`] CURVE_EVAL_MUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `ib:A`]
      CURVE_EVAL_CONST) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE KUMMER FUNCTION OF A SECTION. Fixed: places u1, u2 of the residue     *)
(* curve in general position, a good divisor ez that is a section over u1 on *)
(* the first chart and over u2 on the second (the divisor of the lifts), a   *)
(* place R of the annulus of the node 0 and a prime p. gf is a Kummer        *)
(* function of the section de if de is a good divisor and a section over u1  *)
(* and u2 like ez, gf is integral with residue 1 on both charts, its divisor *)
(* is p (de - ez), and gf (R) = 1.                                           *)
(* ------------------------------------------------------------------------- *)

let curve_cover_kummer_function = new_definition
 `curve_cover_kummer_function (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C)
        (w1:B->bool,r1:B->C)
        (dom1:(B->bool)->bool,nodes1:(C->bool)->bool,
         pm1:(B->bool)->(C->bool))
        (w2:B->bool,r2:B->C)
        (dom2:(B->bool)->bool,nodes2:(C->bool)->bool,
         pm2:(B->bool)->(C->bool))
        (m:num,adom:num->(B->bool)->bool,xs:num->C->bool)
        (u1:(C->bool)->bool,u2:(C->bool)->bool) (ez:(B->bool)frag)
        (R:B->bool) (p:num) (de:(B->bool)frag,gf:B) <=>
        curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
          (u1,u2) /\
        curve_cover_good_divisor (dom1,dom2) ez /\
        curve_chart_section (dom1,pm1) u1 ez /\
        curve_chart_section (dom2,pm2) u2 ez /\
        curve_cover_good_divisor (dom1,dom2) de /\
        curve_chart_section (dom1,pm1) u1 de /\
        curve_chart_section (dom2,pm2) u2 de /\
        prime p /\ gf IN w1 /\ gf IN w2 /\
        r1 gf = ring_1 fb /\ r2 gf = ring_1 fb /\
        (!P. curve_place (k,l) h P
             ==> curve_ord l P gf =
                 &p * (dest_frag de P - dest_frag ez P)) /\
        R IN adom 0 /\ gf IN R /\ curve_eval (k,l) h R gf = ring_1 k`;;

(* ------------------------------------------------------------------------- *)
(* A Kummer function gf = 1 + c eps with eps integral on both charts: eps    *)
(* has no pole on the annuli and vanishes at R, and the two charts give the  *)
(* three statements of COMPONENT_CHART_KUMMER_POLES for its residues.        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_RESIDUES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p de gf c eps lam.
           curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p (de,gf) /\
           c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
           eps IN w1 /\ eps IN w2 /\
           gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
           lam IN ring_carrier k
           ==> (!e P. e < m /\ P IN adom e ==> &0 <= curve_ord l P eps) /\
               curve_eval (k,l) h R eps = ring_0 k /\
               ((~(r1 eps = ring_0 fb)
                 ==> !y. curve_place
                           (subfield_generated fb (IMAGE s v),fb) I y /\
                         ~(y IN nodes1)
                         ==> &0 <= curve_ord fb y (r1 eps) +
                                   (if y IN u1 then &p else &0)) /\
                (~(r1 eps = ring_0 fb) /\ abv c < abv lam pow p /\
                 abv lam pow (p - 1) = abv(ring_of_num k p)
                 ==> !y. curve_place
                           (subfield_generated fb (IMAGE s v),fb) I y /\
                         ~(y IN nodes1)
                         ==> &0 <= curve_ord fb y (r1 eps) +
                                   (if y IN u1 then &1 else &0)) /\
                (abv c <= abv lam pow p
                 ==> curve_chart_section_close (k,l) h v abv fb (w1,r1)
                       (dom1,pm1) u1 (ez,de) lam)) /\
               ((~(r2 eps = ring_0 fb)
                 ==> !y. curve_place
                           (subfield_generated fb (IMAGE s v),fb) I y /\
                         ~(y IN nodes2)
                         ==> &0 <= curve_ord fb y (r2 eps) +
                                   (if y IN u2 then &p else &0)) /\
                (~(r2 eps = ring_0 fb) /\ abv c < abv lam pow p /\
                 abv lam pow (p - 1) = abv(ring_of_num k p)
                 ==> !y. curve_place
                           (subfield_generated fb (IMAGE s v),fb) I y /\
                         ~(y IN nodes2)
                         ==> &0 <= curve_ord fb y (r2 eps) +
                                   (if y IN u2 then &1 else &0)) /\
                (abv c <= abv lam pow p
                 ==> curve_chart_section_close (k,l) h v abv fb (w2,r2)
                       (dom2,pm2) u2 (ez,de) lam))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_kummer_function; GSYM CONJ_ASSOC] THEN
  INTRO_TAC "gpos gz sz1 sz2 gd sd1 sd2 pp gw1 gw2 rg1 rg2 og ra gr ev
             cv c0 ci ew1 ew2 ge lk" THEN
  WILD_COVER_TAC THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    LABEL_TAC "fu1" (el 0 ths) THEN LABEL_TAC "fu2" (el 1 ths) THEN
    LABEL_TAC "up1" (el 2 ths) THEN LABEL_TAC "up2" (el 3 ths)) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  USE_THEN "cv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk th))) THEN
  USE_THEN "rp1" (fun rp ->
    let wc = el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)) in
    USE_THEN "ew1" (fun th -> LABEL_TAC "ec" (MATCH_MP wc th)) THEN
    USE_THEN "gw1" (fun th -> LABEL_TAC "gc" (MATCH_MP wc th))) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ curve_ord l P (gf:B) = &0
        ==> &0 <= curve_ord l P (eps:B) /\
            (curve_eval (k,l) h P gf = ring_1 k
             ==> curve_eval (k,l) h P eps = ring_0 k)`
  (LABEL_TAC "at") THENL
   [X_GEN_TAC `P:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "o0")) THEN
    USE_THEN "p1" (fun th -> USE_THEN "deg" (fun dg ->
      LABEL_TAC "d1" (MATCH_MP dg th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "o0" SUBST1_TAC THEN REWRITE_TAC[INT_LE_REFL];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`; `c:A`;
      `eps:B`] CURVE_PLACE_ONE_ADD_SMUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> curve_place (k,l) (h:A->B) P /\ curve_ord l P (gf:B) = &0`
  (LABEL_TAC "a0") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ep") THEN
    USE_THEN "ep" (fun ep -> USE_THEN "anp" (fun anp ->
      LABEL_TAC "p1" (CONJUNCT1(MATCH_MP anp ep)))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "p1" (fun th -> USE_THEN "og" (fun og ->
      SUBST1_TAC(MATCH_MP og th))) THEN
    USE_THEN "ep" (fun ep -> USE_THEN "gan" (fun gan ->
      USE_THEN "gd" (fun gd -> USE_THEN "gz" (fun gz ->
        REWRITE_TAC[MATCH_MP gan (CONJ gd ep); MATCH_MP gan (CONJ gz ep);
                    INT_SUB_REFL; INT_MUL_RZERO]))));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun ep -> USE_THEN "a0" (fun a0 -> USE_THEN "at" (fun at ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP at (MATCH_MP a0 ep))))));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "a0" (fun a0 -> USE_THEN "at" (fun at ->
      USE_THEN "m0" (fun m0 -> USE_THEN "ra" (fun ra ->
        USE_THEN "ev" (fun ev -> ACCEPT_TAC(MP
         (CONJUNCT2(MATCH_MP at (MATCH_MP a0 (CONJ m0 ra)))) ev))))));
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `de:(B->bool)frag`; `p:num`; `c:A`; `eps:B`; `gf:B`; `lam:A`]
   COMPONENT_CHART_KUMMER_POLES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "og" MATCH_MP_TAC THEN USE_THEN "dp2" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `u1:(C->bool)->bool`; `ez:(B->bool)frag`;
    `de:(B->bool)frag`; `p:num`; `c:A`; `eps:B`; `gf:B`; `lam:A`]
   COMPONENT_CHART_KUMMER_POLES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "og" MATCH_MP_TAC THEN USE_THEN "dp1" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun t1 -> DISCH_THEN(fun t2 ->
    ACCEPT_TAC(end_itlist CONJ (CONJUNCTS t1 @ CONJUNCTS t2)))));;

(* ------------------------------------------------------------------------- *)
(* THE CASE |c| < |lam|^p (no hypothesis on the residues): both residues of  *)
(* eps are 0.                                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_SMALL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p de gf c eps lam.
           curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p (de,gf) /\
           c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
           eps IN w1 /\ eps IN w2 /\
           gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
           lam IN ring_carrier k /\ abv c < abv lam pow p /\
           abv lam pow (p - 1) = abv(ring_of_num k p)
           ==> r1 eps = ring_0 fb /\ r2 eps = ring_0 fb`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "kf cv c0 ci ew1 ew2 ge lk sm lp" THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `c:A`; `eps:B`;
    `lam:A`] o MATCH_MP CURVE_COVER_KUMMER_RESIDUES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "ann" (el 0 ths) THEN LABEL_TAC "evz" (el 1 ths) THEN
    LABEL_TAC "b1" (el 3 ths) THEN LABEL_TAC "b2" (el 6 ths)) THEN
  USE_THEN "kf" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th))))
   ["gpos",0; "ra",13]) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `eps:B`; `R:B->bool`] o
    MATCH_MP CURVE_COVER_SIMPLE_POLES_ZERO) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN DISCH_TAC THENL
   [USE_THEN "b1" MATCH_MP_TAC; USE_THEN "b2" MATCH_MP_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The residues of a function eps without poles on the annuli, as p-th       *)
(* powers or as values of h^p - h: if r1 eps and r2 eps have poles of order  *)
(* at most p on u1 and u2 and no other pole off the nodes, and h1, h2 are    *)
(* functions on the residue curve with r_i eps = h_i^p (or h_i^p - h_i),     *)
(* then h_i has at most simple poles on u_i and is regular elsewhere, the    *)
(* nodes included.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ROOT_POLES = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 p eps h1 h2.
           curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
             (u1,u2) /\
           prime p /\ eps IN w1 /\ eps IN w2 /\
           (!e P. e < m /\ P IN adom e ==> &0 <= curve_ord l P eps) /\
           (~(r1 eps = ring_0 fb)
            ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN nodes1)
                    ==> &0 <= curve_ord fb y (r1 eps) +
                              (if y IN u1 then &p else &0)) /\
           (~(r2 eps = ring_0 fb)
            ==> !y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN nodes2)
                    ==> &0 <= curve_ord fb y (r2 eps) +
                              (if y IN u2 then &p else &0)) /\
           h1 IN ring_carrier fb /\ h2 IN ring_carrier fb /\
           (r1 eps = ring_pow fb h1 p \/
            r1 eps = ring_sub fb (ring_pow fb h1 p) h1) /\
           (r2 eps = ring_pow fb h2 p \/
            r2 eps = ring_sub fb (ring_pow fb h2 p) h2)
           ==> (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN u1)
                    ==> &0 <= curve_ord fb y h1) /\
               (!y. y IN u1 ==> -- &1 <= curve_ord fb y h1) /\
               (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN u2)
                    ==> &0 <= curve_ord fb y h2) /\
               (!y. y IN u2 ==> -- &1 <= curve_ord fb y h2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "gpos pp e1 e2 ann a1 a2 hc1 hc2 f1 f2" THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    LABEL_TAC "up1" (el 2 ths) THEN LABEL_TAC "up2" (el 3 ths)) THEN
  USE_THEN "cov" (fun th ->
    let n = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) in
    LABEL_TAC "n1" (el 1 n) THEN LABEL_TAC "n2" (el 2 n)) THEN
  SUBGOAL_THEN
   `(~((r1:B->C) eps = ring_0 fb)
     ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
             y IN nodes1
             ==> &0 <= curve_ord fb y (r1 eps)) /\
    (~((r2:B->C) eps = ring_0 fb)
     ==> !y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
             y IN nodes2
             ==> &0 <= curve_ord fb y (r2 eps))`
  (CONJUNCTS_THEN2 (LABEL_TAC "nv1") (LABEL_TAC "nv2")) THENL
   [CONJ_TAC THEN DISCH_TAC THEN X_GEN_TAC `y:C->bool` THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THENL
     [USE_THEN "n1" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th));
      USE_THEN "n2" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th))] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (SUBST1_TAC o SYM))) THEN
    USE_THEN "cov" (MP_TAC o SPECL [`e:num`; `eps:B`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_VALUES) THEN
    (ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
       X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
       USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
       CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
       ALL_TAC]) THENL
     [DISCH_THEN(MP_TAC o CONJUNCT1);
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `h2:C`; `(r2:B->C) eps`; `p:num`; `u2:(C->bool)->bool`;
    `nodes2:(C->bool)->bool`] CURVE_ORD_ROOT_POLES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `h1:C`; `(r1:B->C) eps`; `p:num`; `u1:(C->bool)->bool`;
    `nodes1:(C->bool)->bool`] CURVE_ORD_ROOT_POLES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun t1 -> DISCH_THEN(fun t2 ->
    ACCEPT_TAC(CONJ (CONJUNCT1 t1) (CONJ (CONJUNCT2 t1) t2)))));;

(* ------------------------------------------------------------------------- *)
(* THE CASE |c| > |lam|^p, in the form in which it is used: if the residues  *)
(* of eps are p-th powers h1^p, h2^p on the residue curve (of characteristic *)
(* p), both are 0. (h1 and h2 have at most simple poles on u1, u2 and equal  *)
(* values at the nodes, p-th roots being unique: they are one constant c0,   *)
(* and c0^p = 0 because eps (R) = 0.)                                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_LARGE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p de gf c eps h1 h2.
           curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p (de,gf) /\
           c IN v /\ ~(c = ring_0 k) /\ ~(ring_inv k c IN v) /\
           eps IN w1 /\ eps IN w2 /\
           gf = ring_add l (ring_1 l) (ring_mul l (h c) eps) /\
           ring_of_num fb p = ring_0 fb /\
           h1 IN ring_carrier fb /\ h2 IN ring_carrier fb /\
           r1 eps = ring_pow fb h1 p /\ r2 eps = ring_pow fb h2 p
           ==> r1 eps = ring_0 fb /\ r2 eps = ring_0 fb`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "kf cv c0 ci ew1 ew2 ge chp hc1 hc2 f1 f2" THEN
  WILD_COVER_TAC THEN
  USE_THEN "cv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk th))) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `c:A`; `eps:B`;
    `c:A`] o MATCH_MP CURVE_COVER_KUMMER_RESIDUES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "ann" (el 0 ths) THEN LABEL_TAC "evz" (el 1 ths) THEN
    LABEL_TAC "a1" (el 2 ths) THEN LABEL_TAC "a2" (el 5 ths)) THEN
  USE_THEN "kf" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th))))
   ["gpos",0; "pp",7; "ra",13]) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `p:num`; `eps:B`;
    `h1:C`; `h2:C`] o MATCH_MP CURVE_COVER_ROOT_POLES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  INTRO_TAC "o1 q1 o2 q2" THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["fu1",0; "fu2",1; "up1",2; "up2",3; "gp1",4; "gp2",5]) THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                       ((xs:num->C->bool) e) h1 =
            curve_eval (subfield_generated fb (IMAGE s v),fb) I
                       ((xt:num->C->bool) e) h2`
  (LABEL_TAC "nv") THENL
   [X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
    USE_THEN "em" (fun th -> USE_THEN "nd" (fun nd ->
      let t = MATCH_MP nd th in
      LABEL_TAC "x1" (CONJUNCT1 t) THEN LABEL_TAC "x2" (CONJUNCT2 t))) THEN
    USE_THEN "x1" (fun th -> USE_THEN "np1" (fun np ->
      LABEL_TAC "pl1" (MATCH_MP np th))) THEN
    USE_THEN "x2" (fun th -> USE_THEN "np2" (fun np ->
      LABEL_TAC "pl2" (MATCH_MP np th))) THEN
    USE_THEN "pl1" (fun th -> USE_THEN "degb" (fun dg ->
      LABEL_TAC "dg1" (MATCH_MP dg th))) THEN
    USE_THEN "pl2" (fun th -> USE_THEN "degb" (fun dg ->
      LABEL_TAC "dg2" (MATCH_MP dg th))) THEN
    SUBGOAL_THEN
     `~((xs:num->C->bool) e IN u1) /\ ~((xt:num->C->bool) e IN u2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THENL
       [USE_THEN "up1" (fun up -> FIRST_ASSUM(fun th ->
          MP_TAC(CONJUNCT2(MATCH_MP up th))));
        USE_THEN "up2" (fun up -> FIRST_ASSUM(fun th ->
          MP_TAC(CONJUNCT2(MATCH_MP up th))))] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h1:C) IN (xs:num->C->bool) e /\ (h2:C) IN (xt:num->C->bool) e`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `(xs:num->C->bool) e`; `h1:C`]
         CURVE_PLACE_MEM_OF_ORD_NONNEG);
        MP_TAC(ISPECL
         [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `(xt:num->C->bool) e`; `h2:C`]
         CURVE_PLACE_MEM_OF_ORD_NONNEG)] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "o1" MATCH_MP_TAC; USE_THEN "o2" MATCH_MP_TAC] THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "cov" (MP_TAC o SPECL [`e:num`; `eps:B`] o
      MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_VALUES) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (MP_TAC o CONJUNCT2) o
      CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(fun th ->
      MP_TAC(TRANS (SYM(CONJUNCT1 th)) (CONJUNCT2 th))) THEN
    USE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "f2" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xt:num->C->bool) e`; `h2:C`; `p:num`] CURVE_EVAL_POW) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `h1:C`; `p:num`] CURVE_EVAL_POW) THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC FIELD_FROBENIUS_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`fb:C ring`; `p:num`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    EXISTS_TAC `IMAGE (s:A->C) v` THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `h1:C`; `h2:C`] CURVE_COVER_CONSTANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:C` (CONJUNCTS_THEN2 (LABEL_TAC "cc")
   (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC))) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`eps:B`; `R:B->bool`; `ring_pow fb (c0:C) p`] o
    MATCH_MP CURVE_COVER_RESIDUES_CONSTANT_ZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `0` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `c0:C`; `p:num`]
       RING_POW) THEN
      REWRITE_TAC[RING_POW_SUBFIELD_GENERATED] THEN
      USE_THEN "kb" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "f1" SUBST1_TAC; USE_THEN "f2" SUBST1_TAC] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE THREE CASES TOGETHER. A Kummer function gf with the property          *)
(* curve_cover_kummer_residues is 1 modulo lam^p on both charts: gf = 1 +    *)
(* lam^p eps with eps integral on both charts. (Write gf = 1 + c eps0 with   *)
(* a residue of eps0 not 0: |c| > |lam|^p is excluded by CURVE_COVER_KUMMER_ *)
(* LARGE and the hypothesis, |c| < |lam|^p by CURVE_COVER_KUMMER_SMALL; if   *)
(* |c| = |lam|^p take eps = (c / lam^p) eps0.)                               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_INTEGRAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p de gf lam.
           curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p (de,gf) /\
           ring_of_num fb p = ring_0 fb /\
           lam IN ring_carrier k /\ ~(lam = ring_0 k) /\
           abv lam pow (p - 1) = abv(ring_of_num k p) /\
           curve_cover_kummer_residues (k,l) h abv fb (w1,r1) (w2,r2) p
             lam gf
           ==> ?eps. eps IN w1 /\ eps IN w2 /\
                     gf = ring_add l (ring_1 l)
                           (ring_mul l (h(ring_pow k lam p)) eps)`,
  let alg = prove
   (`!f c lp:A.
        field f /\ c IN ring_carrier f /\ lp IN ring_carrier f /\
        ~(lp = ring_0 f)
        ==> ring_mul f lp (ring_div f c lp) = c`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "kf chp lk l0 lp kr" THEN WILD_COVER_TAC THEN
  USE_THEN "kf" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th))))
   ["gw1",8; "gw2",9; "rg1",10; "rg2",11]) THEN
  USE_THEN "fe" (fun th -> LABEL_TAC "hz" (CONJUNCT2(GEN_REWRITE_RULE I
    [RING_MONOMORPHISM_ALT_EQ]
    (MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM th)))) THEN
  USE_THEN "fk" (LABEL_TAC "nt" o MATCH_MP FIELD_NONTRIVIAL) THEN
  ABBREV_TAC `lq:A = ring_pow k lam p` THEN
  SUBGOAL_THEN
   `(lq:A) IN ring_carrier k /\ ~(lq = ring_0 k) /\
    (abv:A->real) lq = abv lam pow p /\
    (h:A->B) lq IN ring_carrier l`
  (CONJUNCTS_THEN2 (LABEL_TAC "qk") (CONJUNCTS_THEN2 (LABEL_TAC "q0")
    (CONJUNCTS_THEN2 (LABEL_TAC "aq") (LABEL_TAC "hq")))) THENL
   [SUBGOAL_THEN `(lq:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "lq" THEN MATCH_MP_TAC RING_POW THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "lq" THEN
      USE_THEN "fk" (fun fk -> USE_THEN "lk" (fun lk ->
        REWRITE_TAC[MATCH_MP FIELD_POW_EQ_0 (CONJ fk lk)])) THEN
      USE_THEN "l0" (fun th -> REWRITE_TAC[th]);
      EXPAND_TAC "lq" THEN MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `gf:B = ring_1 l` THENL
   [EXISTS_TAC `ring_0 l:B` THEN
    USE_THEN "rp1" (fun rp -> REWRITE_TAC
     [el 1 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp))]) THEN
    USE_THEN "rp2" (fun rp -> REWRITE_TAC
     [el 1 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp))]) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    USE_THEN "hq" (fun th -> REWRITE_TAC[MATCH_MP RING_MUL_RZERO th]) THEN
    REWRITE_TAC[MATCH_MP RING_ADD_RZERO (ISPEC `l:B ring` RING_1)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `gf:B`]
   REGULAR_PROLONGATIONS_UNIT_RESIDUE_SCALING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `ce:A`
   (X_CHOOSE_THEN `eps0:B` MP_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2
   (LABEL_TAC "c0") (CONJUNCTS_THEN2 (LABEL_TAC "ci") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "ew1") (CONJUNCTS_THEN2 (LABEL_TAC "ew2") (CONJUNCTS_THEN2
      (LABEL_TAC "ge") (LABEL_TAC "nz"))))))))) THEN
  USE_THEN "cv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk th))) THEN
  USE_THEN "ew1" (fun th -> USE_THEN "rp1" (fun rp -> LABEL_TAC "ec"
    (MATCH_MP (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))
              th))) THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hc") (LABEL_TAC "hc0")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ck" (fun ck -> USE_THEN "hz" (fun hz ->
        REWRITE_TAC[MATCH_MP hz ck])) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) c`; `eps0:B`; `gf:B`]
    FIELD_ONE_ADD_MUL_DIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ed" o CONJUNCT1) THEN
  MP_TAC(SPECL [`(abv:A->real) lam pow p`; `(abv:A->real) c`]
   (REAL_ARITH `!x y:real. x < y \/ y < x \/ x = y`)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (LABEL_TAC "cmp")) THENL
   [USE_THEN "kr" (MP_TAC o SPEC `c:A` o CONJUNCT1 o
      GEN_REWRITE_RULE I [curve_cover_kummer_residues]) THEN
    USE_THEN "ed" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h1:C` (X_CHOOSE_THEN `h2:C`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "cov" (MP_TAC o SPECL
     [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
      `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `c:A`; `eps0:B`;
      `h1:C`; `h2:C`] o MATCH_MP CURVE_COVER_KUMMER_LARGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "nz" MP_TAC THEN REWRITE_TAC[th]);
    USE_THEN "cov" (MP_TAC o SPECL
     [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
      `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `c:A`; `eps0:B`;
      `lam:A`] o MATCH_MP CURVE_COVER_KUMMER_SMALL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "nz" MP_TAC THEN REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `abv:A->real`; `v:A->bool`; `c:A`; `lq:A`]
   ABSOLUTE_VALUE_LE_UNIT_BALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "q0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "aq" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "cmp" (fun th -> REWRITE_TAC[th; REAL_LE_REFL]) THEN
  DISCH_THEN(LABEL_TAC "uv") THEN
  USE_THEN "uv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "uk" (MATCH_MP vk th))) THEN
  SUBGOAL_THEN `(h:A->B) (ring_div k c lq) IN ring_carrier l`
  (LABEL_TAC "hu") THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul l ((h:A->B) (ring_div k c lq)) eps0` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "rp1" (fun rp -> USE_THEN "vs" (fun vs ->
      USE_THEN "uv" (fun uv -> USE_THEN "ew1" (fun ew ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP
         (el 8 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))
         (CONJ (CONJUNCT1(MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
            REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) uv)) ew)))))));
    USE_THEN "rp2" (fun rp -> USE_THEN "vs" (fun vs ->
      USE_THEN "uv" (fun uv -> USE_THEN "ew2" (fun ew ->
        ACCEPT_TAC(CONJUNCT1(MATCH_MP
         (el 8 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))
         (CONJ (CONJUNCT1(MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
            REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) uv)) ew)))))));
    USE_THEN "ge" SUBST1_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `(h:A->B) c = ring_mul l (h lq) (h (ring_div k c lq))`
    SUBST1_TAC THENL
     [USE_THEN "hom" (fun hom -> USE_THEN "qk" (fun qk ->
        USE_THEN "uk" (fun uk -> REWRITE_TAC[GSYM(MATCH_MP
         (MATCH_MP RING_HOMOMORPHISM_MUL hom) (CONJ qk uk))]))) THEN
      AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC alg THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* 4. THE ARTIN-SCHREIER DATUM.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A Kummer function gf = 1 + lam^p eps with eps integral on both charts     *)
(* and residues r_i eps = h_i^p - h_i (the residue curve has characteristic  *)
(* p, |lam| < 1): h_1 and h_2 have at most simple poles on u1 and u2 and are *)
(* regular elsewhere, the nodes included; the sections ez and de are close   *)
(* within |lam| on both charts; eps has no pole on the annuli and vanishes   *)
(* at R; and the jumps h_1 (xs e) - h_2 (xt e) at the nodes are natural      *)
(* numbers below p.                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_ARTIN_SCHREIER = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p de gf lam eps h1 h2.
           curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p (de,gf) /\
           ring_char fb = p /\
           lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ abv lam < &1 /\
           eps IN w1 /\ eps IN w2 /\
           gf = ring_add l (ring_1 l)
                 (ring_mul l (h(ring_pow k lam p)) eps) /\
           h1 IN ring_carrier fb /\ h2 IN ring_carrier fb /\
           r1 eps = ring_sub fb (ring_pow fb h1 p) h1 /\
           r2 eps = ring_sub fb (ring_pow fb h2 p) h2
           ==> (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN u1)
                    ==> &0 <= curve_ord fb y h1) /\
               (!y. y IN u1 ==> -- &1 <= curve_ord fb y h1) /\
               (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                    ~(y IN u2)
                    ==> &0 <= curve_ord fb y h2) /\
               (!y. y IN u2 ==> -- &1 <= curve_ord fb y h2) /\
               curve_chart_section_close (k,l) h v abv fb (w1,r1)
                 (dom1,pm1) u1 (ez,de) lam /\
               curve_chart_section_close (k,l) h v abv fb (w2,r2)
                 (dom2,pm2) u2 (ez,de) lam /\
               (!e P. e < m /\ P IN adom e ==> &0 <= curve_ord l P eps) /\
               curve_eval (k,l) h R eps = ring_0 k /\
               (!e. e < m
                    ==> ?j. j < p /\
                            ring_sub fb
                             (curve_eval
                               (subfield_generated fb (IMAGE s v),fb) I
                               (xs e) h1)
                             (curve_eval
                               (subfield_generated fb (IMAGE s v),fb) I
                               (xt e) h2) =
                            ring_of_num fb j)`,
  let frob = prove
   (`!f p a b:C.
        field f /\ prime p /\ ring_of_num f p = ring_0 f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ring_sub f (ring_pow f a p) a = ring_sub f (ring_pow f b p) b
        ==> ring_pow f (ring_sub f a b) p = ring_sub f a b`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`f:C ring`; `p:num`; `a:C`; `b:C`]
      RING_FROBENIUS_SUB) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`f:C ring`; `ring_pow f (a:C) p`; `a:C`; `ring_pow f (b:C) p`;
      `b:C`] (RING_RULE
       `!r ap a bp b:C.
          ring_sub r ap a = ring_sub r bp b
          ==> ring_sub r ap bp = ring_sub r a b`)) THEN
    ASM_SIMP_TAC[RING_POW]) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "kf chr lk l0 l1 ew1 ew2 ge hc1 hc2 f1 f2" THEN
  WILD_COVER_TAC THEN
  USE_THEN "kf" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th))))
   ["gpos",0; "pp",7; "ra",13]) THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_of_num fb p = ring_0 (fb:C ring)` (LABEL_TAC "chp") THENL
   [USE_THEN "chr" (SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `lam:A`; `p:num`]
    ABSOLUTE_VALUE_POW_NONUNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `lq:A = ring_pow k lam p` THEN
  INTRO_TAC "qk qv q0 qi aq" THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `lq:A`; `eps:B`;
    `lam:A`] o MATCH_MP CURVE_COVER_KUMMER_RESIDUES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["ann",0; "evz",1; "a1",2; "c1",4; "a2",5; "c2",7]) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `p:num`; `eps:B`;
    `h1:C`; `h2:C`] o MATCH_MP CURVE_COVER_ROOT_POLES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  INTRO_TAC "o1 q1 o2 q2" THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [USE_THEN "c1" MATCH_MP_TAC THEN USE_THEN "aq" SUBST1_TAC THEN
    REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "c2" MATCH_MP_TAC THEN USE_THEN "aq" SUBST1_TAC THEN
    REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    LABEL_TAC "up1" (el 2 ths) THEN LABEL_TAC "up2" (el 3 ths)) THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
  USE_THEN "em" (fun th -> USE_THEN "nd" (fun nd ->
    let t = MATCH_MP nd th in
    LABEL_TAC "x1" (CONJUNCT1 t) THEN LABEL_TAC "x2" (CONJUNCT2 t))) THEN
  USE_THEN "x1" (fun th -> USE_THEN "np1" (fun np ->
    LABEL_TAC "pl1" (MATCH_MP np th))) THEN
  USE_THEN "x2" (fun th -> USE_THEN "np2" (fun np ->
    LABEL_TAC "pl2" (MATCH_MP np th))) THEN
  USE_THEN "pl1" (fun th -> USE_THEN "degb" (fun dg ->
    LABEL_TAC "dg1" (MATCH_MP dg th))) THEN
  USE_THEN "pl2" (fun th -> USE_THEN "degb" (fun dg ->
    LABEL_TAC "dg2" (MATCH_MP dg th))) THEN
  SUBGOAL_THEN
   `~((xs:num->C->bool) e IN u1) /\ ~((xt:num->C->bool) e IN u2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [USE_THEN "up1" (fun up -> FIRST_ASSUM(fun th ->
        MP_TAC(CONJUNCT2(MATCH_MP up th))));
      USE_THEN "up2" (fun up -> FIRST_ASSUM(fun th ->
        MP_TAC(CONJUNCT2(MATCH_MP up th))))] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h1:C) IN (xs:num->C->bool) e /\ (h2:C) IN (xt:num->C->bool) e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `(xs:num->C->bool) e`; `h1:C`]
       CURVE_PLACE_MEM_OF_ORD_NONNEG);
      MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `(xt:num->C->bool) e`; `h2:C`]
       CURVE_PLACE_MEM_OF_ORD_NONNEG)] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "o1" MATCH_MP_TAC; USE_THEN "o2" MATCH_MP_TAC] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow fb (h1:C) p IN (xs:num->C->bool) e /\
    ring_pow fb (h2:C) p IN (xt:num->C->bool) e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN
    (CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]) THENL
     [USE_THEN "pl1" (fun th ->
        ACCEPT_TAC(el 2 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))));
      USE_THEN "pl2" (fun th ->
        ACCEPT_TAC(el 2 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th))))];
    ALL_TAC] THEN
  ABBREV_TAC
   `ja = curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    ((xs:num->C->bool) e) h1` THEN
  ABBREV_TAC
   `jb = curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    ((xt:num->C->bool) e) h2` THEN
  SUBGOAL_THEN `(ja:C) IN ring_carrier fb /\ (jb:C) IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ja"; "jb"] THEN CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    EXISTS_TAC `IMAGE (s:A->C) v` THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL [`e:num`; `eps:B`] o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODE_VALUES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ann" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (MP_TAC o CONJUNCT2) o
    CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    MP_TAC(TRANS (SYM(CONJUNCT1 th)) (CONJUNCT2 th))) THEN
  USE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "f2" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xt:num->C->bool) e`; `ring_pow fb (h2:C) p`; `h2:C`]
   CURVE_EVAL_RING_SUB) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xs:num->C->bool) e`; `ring_pow fb (h1:C) p`; `h1:C`]
   CURVE_EVAL_RING_SUB) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xt:num->C->bool) e`; `h2:C`; `p:num`] CURVE_EVAL_POW) THEN
  MP_TAC(ISPECL
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
    `(xs:num->C->bool) e`; `h1:C`; `p:num`] CURVE_EVAL_POW) THEN
  ASM_REWRITE_TAC[RING_POW_SUBFIELD_GENERATED;
                  RING_SUB_SUBFIELD_GENERATED] THEN
  REPLICATE_TAC 4 (DISCH_THEN SUBST1_TAC) THEN DISCH_TAC THEN
  MATCH_MP_TAC FIELD_FROBENIUS_FIXED_OF_NUM THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC frob THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* 5. INJECTIVITY.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A multiple of an integral function by a constant of residue 0 is integral *)
(* with residue 0.                                                           *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATION_SMALL_MUL = prove
 (`!k l (h:A->B) v (fb:C ring) s w r a x.
        valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        a IN v /\ s a = ring_0 fb /\ x IN w
        ==> ring_mul l (h a) x IN w /\
            r(ring_mul l (h a) x) = ring_0 fb`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs rp av sa xw" THEN
  USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_MUL_FACTS
                (CONJ vs rp)) in
    LABEL_TAC "mul" (el 0 ths) THEN LABEL_TAC "rc" (el 1 ths) THEN
    LABEL_TAC "hv" (el 2 ths))) THEN
  USE_THEN "av" (fun av -> USE_THEN "hv" (fun hv ->
    let t = MATCH_MP hv av in
    LABEL_TAC "haw" (CONJUNCT1 t) THEN LABEL_TAC "rha" (CONJUNCT2 t))) THEN
  USE_THEN "haw" (fun a -> USE_THEN "xw" (fun x -> USE_THEN "mul" (fun ml ->
    REWRITE_TAC[MATCH_MP ml (CONJ a x)]))) THEN
  USE_THEN "rha" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sa" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC RING_MUL_LZERO THEN USE_THEN "rc" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The p-th power of a function close to 1: if fi = 1 + t ph with ph         *)
(* integral for two regular prolongations and |t| < |lam|, where             *)
(* |lam|^(p - 1) = |p| and |lam| < 1, then fi^p = 1 + lam^p psi with psi     *)
(* integral and of residue 0 for both. (By the binomial theorem in the form  *)
(* RING_POW_ONE_ADD_PRIME_SUBRING: the coefficients p t / lam^p and          *)
(* t^p / lam^p have absolute value below 1.)                                 *)
(* ------------------------------------------------------------------------- *)

let REGULAR_PROLONGATIONS_POW_PRIME_CONGRUENT = prove
 (`!k l (h:A->B) v abv (fb:C ring) s w1 r1 w2 r2 p lam t ph fi.
        field_extension (k,l) h /\ valuation_subring k v /\
        absolute_value k abv /\
        (!a. a IN ring_carrier k ==> (a IN v <=> abv a <= &1)) /\
        regular_prolongation (k,l) h v (fb,s) (w1,r1) /\
        regular_prolongation (k,l) h v (fb,s) (w2,r2) /\
        prime p /\ lam IN ring_carrier k /\ ~(lam = ring_0 k) /\
        abv lam < &1 /\ abv lam pow (p - 1) = abv(ring_of_num k p) /\
        t IN ring_carrier k /\ abv t < abv lam /\
        ph IN w1 /\ ph IN w2 /\
        fi = ring_add l (ring_1 l) (ring_mul l (h t) ph)
        ==> ?psi. psi IN w1 /\ psi IN w2 /\
                  r1 psi = ring_0 fb /\ r2 psi = ring_0 fb /\
                  ring_pow l fi p =
                  ring_add l (ring_1 l)
                    (ring_mul l (h(ring_pow k lam p)) psi)`,
  let idl = prove
   (`!f np ht ph wb hl hu1 hu3 tp pq:B.
        np IN ring_carrier f /\ ht IN ring_carrier f /\
        ph IN ring_carrier f /\ wb IN ring_carrier f /\
        hl IN ring_carrier f /\ hu1 IN ring_carrier f /\
        hu3 IN ring_carrier f /\ tp IN ring_carrier f /\
        pq IN ring_carrier f /\
        ring_mul f hl hu1 = ring_mul f np ht /\ ring_mul f hl hu3 = tp
        ==> ring_add f
             (ring_add f
               (ring_add f (ring_1 f) (ring_mul f np (ring_mul f ht ph)))
               (ring_mul f
                 (ring_mul f np (ring_pow f (ring_mul f ht ph) 2)) wb))
             (ring_mul f tp pq) =
            ring_add f (ring_1 f)
             (ring_mul f hl
               (ring_add f
                 (ring_mul f hu1
                   (ring_add f ph
                     (ring_mul f (ring_mul f (ring_mul f ht ph) ph) wb)))
                 (ring_mul f hu3 pq)))`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and alg = prove
   (`!f c lp:A.
        field f /\ c IN ring_carrier f /\ lp IN ring_carrier f /\
        ~(lp = ring_0 f)
        ==> ring_mul f lp (ring_div f c lp) = c`,
    FIELD_TAC)
  and chart = prove
   (`!k l (h:A->B) v (fb:C ring) s w r t u1 u3 ph wb p.
        valuation_subring k v /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        t IN v /\ u1 IN v /\ s u1 = ring_0 fb /\
        u3 IN v /\ s u3 = ring_0 fb /\ ph IN w /\ wb IN w
        ==> ring_add l
             (ring_mul l (h u1)
               (ring_add l ph
                 (ring_mul l (ring_mul l (ring_mul l (h t) ph) ph) wb)))
             (ring_mul l (h u3) (ring_pow l ph p)) IN w /\
            r(ring_add l
               (ring_mul l (h u1)
                 (ring_add l ph
                   (ring_mul l (ring_mul l (ring_mul l (h t) ph) ph) wb)))
               (ring_mul l (h u3) (ring_pow l ph p))) = ring_0 fb`,
    REPEAT GEN_TAC THEN INTRO_TAC "vs rp tv u1v u1s u3v u3s pw ww" THEN
    USE_THEN "rp" (fun rp ->
      let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
      LABEL_TAC "add" (el 6 ths)) THEN
    USE_THEN "rp" (fun rp ->
      let vw = el 0 (CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] rp))
      in LABEL_TAC "sub"
          (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] vw)))) THEN
    USE_THEN "vs" (fun vs -> USE_THEN "rp" (fun rp -> USE_THEN "tv" (fun tv ->
      LABEL_TAC "htw" (CONJUNCT1(MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
        REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) tv))))) THEN
    SUBGOAL_THEN
     `ring_add l ph
       (ring_mul l (ring_mul l (ring_mul l ((h:A->B) t) ph) ph) wb) IN w /\
      ring_pow l ph p IN w`
    (CONJUNCTS_THEN2 (LABEL_TAC "aw") (LABEL_TAC "bw")) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_ADD THEN REPEAT CONJ_TAC THEN
        TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        REPEAT(MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
               TRY(FIRST_ASSUM ACCEPT_TAC));
        MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `u3:A`; `ring_pow l (ph:B) p`]
     REGULAR_PROLONGATION_SMALL_MUL) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `u1:A`;
      `ring_add l ph
        (ring_mul l (ring_mul l (ring_mul l ((h:A->B) t) ph) ph) wb)`]
     REGULAR_PROLONGATION_SMALL_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "s1")) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m3") (LABEL_TAC "s3")) THEN
    USE_THEN "m1" (fun a -> USE_THEN "m3" (fun b -> USE_THEN "add" (fun th ->
      REWRITE_TAC[MATCH_MP th (CONJ a b)]))) THEN
    USE_THEN "s1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "s3" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_ADD_LZERO THEN REWRITE_TAC[RING_0]) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "fe vs av ub rp1 rp2 pp lk l0 l1 lp tk tl pw1 pw2 fe1" THEN
  USE_THEN "fe" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [field_extension] th) in
    LABEL_TAC "fk" (el 0 ths) THEN LABEL_TAC "fl" (el 1 ths) THEN
    LABEL_TAC "hom" (MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM th)) THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "pp" (LABEL_TAC "p2" o MATCH_MP PRIME_GE_2) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `lam:A`; `p:num`]
    ABSOLUTE_VALUE_POW_NONUNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `lq:A = ring_pow k lam p` THEN
  INTRO_TAC "qk qv q0 qi aq" THEN
  USE_THEN "fk" (LABEL_TAC "nt" o MATCH_MP FIELD_NONTRIVIAL) THEN
  ABBREV_TAC `pk:A = ring_of_num k p` THEN
  SUBGOAL_THEN `(pk:A) IN ring_carrier k` (LABEL_TAC "pkk") THENL
   [EXPAND_TAC "pk" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= (abv:A->real) t /\ &0 < abv(lam:A) /\
    &0 < abv lam pow (p - 1) /\ &0 < abv lam pow p /\
    abv lam pow (p - 1) * abv lam = abv lam pow p`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < (abv:A->real) lam` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_POW_LT THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_POW_LT THEN FIRST_ASSUM ACCEPT_TAC;
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `2 <= p` THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div k (ring_mul k pk t) lq:A IN ring_carrier k /\
    ring_div k (ring_pow k t p) lq:A IN ring_carrier k /\
    ring_mul k lq (ring_div k (ring_mul k pk t) lq):A = ring_mul k pk t /\
    ring_mul k lq (ring_div k (ring_pow k t p) lq):A = ring_pow k t p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV; MATCH_MP_TAC RING_DIV;
      MATCH_MP_TAC alg; MATCH_MP_TAC alg] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC RING_POW) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abv:A->real) (ring_div k (ring_mul k pk t) lq) < &1 /\
    abv(ring_div k (ring_pow k t p) lq:A) < &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW;
                 RING_MUL; RING_POW; REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
    CONJ_TAC THENL
     [USE_THEN "lp" (SUBST1_TAC o SYM) THEN
      GEN_REWRITE_TAC RAND_CONV [SYM(ASSUME
       `(abv:A->real) lam pow (p - 1) * abv lam = abv lam pow p`)] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC REAL_POW_LT2 THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `ring_div k (ring_pow k t p) lq:A`]
   REGULAR_PROLONGATION_RESIDUE_SMALL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `ring_div k (ring_mul k pk t) lq:A`]
   REGULAR_PROLONGATION_RESIDUE_SMALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1v") (LABEL_TAC "u1s")) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u3v") (LABEL_TAC "u3s")) THEN
  ABBREV_TAC `u1:A = ring_div k (ring_mul k pk t) lq` THEN
  ABBREV_TAC `u3:A = ring_div k (ring_pow k t p) lq` THEN
  SUBGOAL_THEN `(t:A) IN v` (LABEL_TAC "tv") THENL
   [USE_THEN "ub" (fun ub -> USE_THEN "tk" (fun tk ->
      REWRITE_TAC[MATCH_MP ub tk])) THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LT_TRANS THEN
    EXISTS_TAC `(abv:A->real) lam` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "rp1" (fun rp -> LABEL_TAC "sb1"
   (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring]
     (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] rp))))))) THEN
  USE_THEN "rp2" (fun rp -> LABEL_TAC "sb2"
   (el 1 (CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring]
     (el 0 (CONJUNCTS(GEN_REWRITE_RULE I [regular_prolongation] rp))))))) THEN
  USE_THEN "vs" (fun vs -> USE_THEN "tv" (fun tv ->
    USE_THEN "rp1" (fun rp -> LABEL_TAC "ht1"
     (CONJUNCT1(MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
        REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) tv))) THEN
    USE_THEN "rp2" (fun rp -> LABEL_TAC "ht2"
     (CONJUNCT1(MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
        REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) tv))))) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(w1:B->bool) INTER w2`; `p:num`;
    `ring_mul l ((h:A->B) t) ph`] RING_POW_ONE_ADD_PRIME_SUBRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_INTER THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[IN_INTER] THEN CONJ_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `wb:B` (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "wb1") (LABEL_TAC "wb2"))
   (LABEL_TAC "bin"))) THEN
  EXISTS_TAC
   `ring_add l
     (ring_mul l ((h:A->B) u1)
       (ring_add l ph
         (ring_mul l (ring_mul l (ring_mul l (h t) ph) ph) wb)))
     (ring_mul l (h u3) (ring_pow l ph p))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `t:A`; `u1:A`; `u3:A`; `ph:B`; `wb:B`;
    `p:num`] chart) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `t:A`; `u1:A`; `u3:A`; `ph:B`; `wb:B`;
    `p:num`] chart) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  USE_THEN "hom" (fun hom -> LABEL_TAC "hk" (MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) hom)) THEN
  USE_THEN "rp1" (fun rp -> LABEL_TAC "wc"
    (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))) THEN
  SUBGOAL_THEN
   `(h:A->B) pk IN ring_carrier l /\ h t IN ring_carrier l /\
    (ph:B) IN ring_carrier l /\ (wb:B) IN ring_carrier l /\
    h lq IN ring_carrier l /\ h u1 IN ring_carrier l /\
    h u3 IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [USE_THEN "hk" MATCH_MP_TAC; USE_THEN "wc" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "fe1" SUBST1_TAC THEN USE_THEN "bin" SUBST1_TAC THEN
  USE_THEN "hom" (fun hom -> REWRITE_TAC
   [GSYM(SPEC `p:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hom))]) THEN
  REWRITE_TAC[ASSUME `ring_of_num k p:A = pk`] THEN
  SUBGOAL_THEN
   `ring_pow l (ring_mul l ((h:A->B) t) ph) p =
    ring_mul l (ring_pow l (h t) p) (ring_pow l ph p)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_POW THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC idl THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "hom" (fun hom -> REWRITE_TAC
     [GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hom)
        (CONJ (ASSUME `(lq:A) IN ring_carrier k`)
              (ASSUME `(u1:A) IN ring_carrier k`)));
      GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hom)
        (CONJ (ASSUME `(pk:A) IN ring_carrier k`)
              (ASSUME `(t:A) IN ring_carrier k`)))]) THEN
    AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "hom" (fun hom -> REWRITE_TAC
     [GSYM(MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL hom)
        (CONJ (ASSUME `(lq:A) IN ring_carrier k`)
              (ASSUME `(u3:A) IN ring_carrier k`)));
      GSYM(SPEC `p:num` (MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW hom)
        (ASSUME `(t:A) IN ring_carrier k`)))]) THEN
    AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* AN ARTIN-SCHREIER DATUM of a section de: a Kummer function gf of de with  *)
(* gf = 1 + lam^p eps, eps integral on both charts, and functions h1, h2 on  *)
(* the residue curve with r_i eps = h_i^p - h_i.                             *)
(* ------------------------------------------------------------------------- *)

let curve_cover_artin_schreier_datum = new_definition
 `curve_cover_artin_schreier_datum (k:A ring,l:B ring) (h:A->B) (v:A->bool)
        (fb:C ring,s:A->C)
        (w1:B->bool,r1:B->C)
        (dom1:(B->bool)->bool,nodes1:(C->bool)->bool,
         pm1:(B->bool)->(C->bool))
        (w2:B->bool,r2:B->C)
        (dom2:(B->bool)->bool,nodes2:(C->bool)->bool,
         pm2:(B->bool)->(C->bool))
        (m:num,adom:num->(B->bool)->bool,xs:num->C->bool)
        (u1:(C->bool)->bool,u2:(C->bool)->bool) (ez:(B->bool)frag)
        (R:B->bool) (p:num) (lam:A)
        (de:(B->bool)frag,gf:B,eps:B,h1:C,h2:C) <=>
        curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
          (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
          (u1,u2) ez R p (de,gf) /\
        eps IN w1 /\ eps IN w2 /\
        gf = ring_add l (ring_1 l) (ring_mul l (h(ring_pow k lam p)) eps) /\
        h1 IN ring_carrier fb /\ h2 IN ring_carrier fb /\
        r1 eps = ring_sub fb (ring_pow fb h1 p) h1 /\
        r2 eps = ring_sub fb (ring_pow fb h2 p) h2`;;

(* ------------------------------------------------------------------------- *)
(* A Kummer function that is 1 modulo lam^p times the maximal ideals of both *)
(* charts is 1, and its section is ez. (If gf <> 1 write gf = 1 + c eps with *)
(* a residue of eps not 0: then |c| < |lam|^p, which CURVE_COVER_KUMMER_     *)
(* SMALL excludes.)                                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_ONE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p de gf lam ph.
           curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p (de,gf) /\
           lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ abv lam < &1 /\
           abv lam pow (p - 1) = abv(ring_of_num k p) /\
           ph IN w1 /\ ph IN w2 /\
           r1 ph = ring_0 fb /\ r2 ph = ring_0 fb /\
           gf = ring_add l (ring_1 l)
                 (ring_mul l (h(ring_pow k lam p)) ph)
           ==> !P. curve_place (k,l) h P
                   ==> dest_frag de P = dest_frag ez P`,
  let alg = prove
   (`!f hc hi hq e ph:B.
        hc IN ring_carrier f /\ hi IN ring_carrier f /\
        hq IN ring_carrier f /\ e IN ring_carrier f /\
        ph IN ring_carrier f /\ ring_mul f hi hc = ring_1 f /\
        ring_add f (ring_1 f) (ring_mul f hc e) =
        ring_add f (ring_1 f) (ring_mul f hq ph)
        ==> e = ring_mul f (ring_mul f hq hi) ph`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "kf lk l0 l1 lp pw1 pw2 pr1 pr2 ge" THEN WILD_COVER_TAC THEN
  USE_THEN "kf" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th))))
   ["pp",7; "gw1",8; "gw2",9; "rg1",10; "rg2",11; "og",12]) THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_CASES_TAC `gf:B = ring_1 l` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "og" (fun og -> FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP og th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
      CURVE_ORD_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ARITH `&0:int = x <=> x = &0`; INT_ENTIRE; INT_SUB_0;
                INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `gf:B`]
   REGULAR_PROLONGATIONS_UNIT_RESIDUE_SCALING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `ce:A`
   (X_CHOOSE_THEN `eps0:B` MP_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2
   (LABEL_TAC "c0") (CONJUNCTS_THEN2 (LABEL_TAC "ci") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "ew1") (CONJUNCTS_THEN2 (LABEL_TAC "ew2") (CONJUNCTS_THEN2
      (LABEL_TAC "gs") (LABEL_TAC "nz"))))))))) THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  ASM_CASES_TAC `(abv:A->real) c < abv lam pow p` THENL
   [USE_THEN "cov" (MP_TAC o SPECL
     [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
      `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `c:A`; `eps0:B`;
      `lam:A`] o MATCH_MP CURVE_COVER_KUMMER_SMALL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "nz" MP_TAC THEN REWRITE_TAC[th]);
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ge2" o REWRITE_RULE[REAL_NOT_LT]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `lam:A`; `p:num`]
    ABSOLUTE_VALUE_POW_NONUNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `lq:A = ring_pow k lam p` THEN
  INTRO_TAC "qk qv q0 qi aq" THEN
  USE_THEN "cv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `abv:A->real`; `v:A->bool`; `lq:A`; `c:A`]
   ABSOLUTE_VALUE_LE_UNIT_BALL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "aq" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ge2" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ring_div] THEN DISCH_THEN(LABEL_TAC "av1") THEN
  USE_THEN "hom" (fun hom -> LABEL_TAC "hk" (MATCH_MP
    (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER) hom)) THEN
  USE_THEN "rp1" (fun rp -> LABEL_TAC "wc"
    (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))) THEN
  SUBGOAL_THEN
   `ring_inv k (c:A) IN ring_carrier k /\
    ring_mul k (ring_inv k c) c = ring_1 k`
  (CONJUNCTS_THEN2 (LABEL_TAC "ik") (LABEL_TAC "im")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_LINV THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) c IN ring_carrier l /\ h (ring_inv k c) IN ring_carrier l /\
    h lq IN ring_carrier l /\ (eps0:B) IN ring_carrier l /\
    (ph:B) IN ring_carrier l /\
    ring_mul l (h (ring_inv k c)) (h c) = ring_1 l /\
    ring_add l (ring_1 l) (ring_mul l (h c) eps0) =
    ring_add l (ring_1 l) (ring_mul l (h lq) ph)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "hk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hk" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "wc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "wc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hom" (fun hom -> USE_THEN "ik" (fun ik ->
        USE_THEN "ck" (fun ck -> REWRITE_TAC[GSYM(MATCH_MP
         (MATCH_MP RING_HOMOMORPHISM_MUL hom) (CONJ ik ck))]))) THEN
      USE_THEN "im" SUBST1_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "gs" (fun gs -> USE_THEN "ge" (fun ge ->
        ACCEPT_TAC(TRANS (SYM gs) ge)))];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(eps0:B) =
    ring_mul l ((h:A->B) (ring_mul k lq (ring_inv k c))) ph`
  SUBST_ALL_TAC THENL
   [USE_THEN "hom" (fun hom -> USE_THEN "qk" (fun qk ->
      USE_THEN "ik" (fun ik -> REWRITE_TAC[MATCH_MP
       (MATCH_MP RING_HOMOMORPHISM_MUL hom) (CONJ qk ik)]))) THEN
    MATCH_MP_TAC alg THEN EXISTS_TAC `(h:A->B) c` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "av1" (fun av ->
    LABEL_TAC "sac" (CONJUNCT2(MATCH_MP (el 0 (CONJUNCTS th)) av)))) THEN
  USE_THEN "nz" MP_TAC THEN
  USE_THEN "vs" (fun vs -> USE_THEN "av1" (fun av ->
    USE_THEN "rp1" (fun rp -> USE_THEN "pw1" (fun pw ->
      let hv = MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
                 REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) av in
      REWRITE_TAC[CONJUNCT2(MATCH_MP (el 8 (CONJUNCTS(MATCH_MP
        REGULAR_PROLONGATION_HOM_FACTS rp))) (CONJ (CONJUNCT1 hv) pw));
        CONJUNCT2 hv])) THEN
    USE_THEN "rp2" (fun rp -> USE_THEN "pw2" (fun pw ->
      let hv = MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
                 REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) av in
      REWRITE_TAC[CONJUNCT2(MATCH_MP (el 8 (CONJUNCTS(MATCH_MP
        REGULAR_PROLONGATION_HOM_FACTS rp))) (CONJ (CONJUNCT1 hv) pw));
        CONJUNCT2 hv])))) THEN
  USE_THEN "pr1" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pr2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sac" (fun th -> REWRITE_TAC[MATCH_MP RING_MUL_RZERO th]));;

(* ------------------------------------------------------------------------- *)
(* THE DIFFERENCE OF TWO SECTIONS. For sections de, de' (good divisors that  *)
(* are sections over u1 and u2 like ez) the class of de - de' is that of     *)
(* de'' - ez for a third section de'' (CURVE_COVER_SECTION for the           *)
(* admissible divisor de - de', whose gluing datum is trivial): there is f   *)
(* with de'' = div f + (de - de') + ez, and the divisor de' + de'' - de - ez *)
(* is the divisor of a function fi that is integral with residue 1 on both   *)
(* charts and has the value 1 at R.                                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SECTION_SUM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R de de'.
           curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
             (u1,u2) /\
           curve_cover_good_divisor (dom1,dom2) ez /\
           curve_chart_section (dom1,pm1) u1 ez /\
           curve_chart_section (dom2,pm2) u2 ez /\
           curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h) /\
           curve_cover_good_divisor (dom1,dom2) de /\
           curve_chart_section (dom1,pm1) u1 de /\
           curve_chart_section (dom2,pm2) u2 de /\
           curve_cover_good_divisor (dom1,dom2) de' /\
           curve_chart_section (dom1,pm1) u1 de' /\
           curve_chart_section (dom2,pm2) u2 de' /\
           R IN adom 0
           ==> ?f de'' fi.
                 f IN ring_carrier l /\ ~(f = ring_0 l) /\
                 (!P. curve_place (k,l) h P
                      ==> dest_frag de'' P =
                          curve_ord l P f +
                          (dest_frag de P - dest_frag de' P) +
                          dest_frag ez P) /\
                 curve_cover_good_divisor (dom1,dom2) de'' /\
                 curve_chart_section (dom1,pm1) u1 de'' /\
                 curve_chart_section (dom2,pm2) u2 de'' /\
                 fi IN w1 /\ fi IN w2 /\ ~(fi = ring_0 l) /\
                 r1 fi = ring_1 fb /\ r2 fi = ring_1 fb /\
                 (!P. curve_place (k,l) h P
                      ==> curve_ord l P fi =
                          (dest_frag de' P + dest_frag de'' P) -
                          (dest_frag de P + dest_frag ez P)) /\
                 fi IN R /\ curve_eval (k,l) h R fi = ring_1 k`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "gpos gz sz1 sz2 dz gd sd1 sd2 ge se1 se2 ra" THEN
  WILD_COVER_TAC THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["fu1",0; "fu2",1; "up1",2; "up2",3]) THEN
  MAP_EVERY (fun (a,b) -> USE_THEN a (fun th ->
    LABEL_TAC b (CONJUNCT2(REWRITE_RULE[curve_chart_section] th))))
   ["sz1","z1"; "sz2","z2"; "sd1","d1"; "sd2","d2"; "se1","e1";
    "se2","e2"] THEN
  SUBGOAL_THEN
   `curve_cover_good_divisor ((dom1:(B->bool)->bool),dom2)
      (frag_sub de de') /\
    curve_chart_reduction (dom1,(pm1:(B->bool)->(C->bool)))
      (frag_sub de de') = frag_0 /\
    curve_chart_reduction (dom2,(pm2:(B->bool)->(C->bool)))
      (frag_sub de de') = frag_0`
  (CONJUNCTS_THEN2 (LABEL_TAC "gdd") (CONJUNCTS_THEN2 (LABEL_TAC "rd1")
    (LABEL_TAC "rd2"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[CURVE_CHART_REDUCTION_SUB] THEN
      USE_THEN "d1" SUBST1_TAC THEN USE_THEN "e1" SUBST1_TAC THEN
      REWRITE_TAC[FRAG_MODULE `frag_sub (x:(C->bool)frag) x = frag_0`];
      REWRITE_TAC[CURVE_CHART_REDUCTION_SUB] THEN
      USE_THEN "d2" SUBST1_TAC THEN USE_THEN "e2" SUBST1_TAC THEN
      REWRITE_TAC[FRAG_MODULE `frag_sub (x:(C->bool)frag) x = frag_0`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible (v:A->bool) ((fb:C ring),(s:A->C))
      ((dom1:(B->bool)->bool),pm1) (dom2,pm2) (frag_sub de de')`
  (LABEL_TAC "adm") THENL
   [REWRITE_TAC[curve_cover_admissible] THEN
    USE_THEN "rd1" SUBST1_TAC THEN USE_THEN "rd2" SUBST1_TAC THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" (fun cov -> USE_THEN "adm" (fun adm -> LABEL_TAC "dd0"
    (MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ cov adm)))) THEN
  SUBGOAL_THEN
   `curve_cover_glue (fb:C ring) ((dom1:(B->bool)->bool),pm1) (dom2,pm2)
      (curve_cover_nodes m ((xs:num->C->bool),xt)) (frag_sub de de') IN
    curve_glued_principal (subfield_generated fb (IMAGE (s:A->C) v),fb) I
      (curve_cover_nodes m (xs,xt))`
  (LABEL_TAC "glu") THENL
   [SUBGOAL_THEN
     `curve_cover_glue (fb:C ring) ((dom1:(B->bool)->bool),pm1) (dom2,pm2)
        (curve_cover_nodes m ((xs:num->C->bool),xt)) (frag_sub de de') =
      curve_cover_glue fb (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) frag_0`
    SUBST1_TAC THENL
     [REWRITE_TAC[curve_cover_glue; CURVE_CHART_REDUCTION_0] THEN
      USE_THEN "rd1" SUBST1_TAC THEN USE_THEN "rd2" SUBST1_TAC THEN
      REFL_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ISPECL [`fb:C ring`; `s:A->C`; `v:A->bool`]
      CURVE_COVER_GLUE_0] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN
    MATCH_MP_TAC cgp_principal_subgroup THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cov" (fun cov -> ACCEPT_TAC(CONJUNCT1(MATCH_MP
        CURVE_COVER_NODES_PLACES cov)))];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `frag_sub de de':(B->bool)frag`;
    `ez:(B->bool)frag`] CURVE_COVER_SECTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (X_CHOOSE_THEN `de2:(B->bool)frag`
    MP_TAC)) THEN
  INTRO_TAC "fc f0 g2 o2 eff2 pw1 pw2 dg1 dg2" THEN
  USE_THEN "o2" (LABEL_TAC "o3" o REWRITE_RULE[DEST_FRAG_SUB]) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "g2" (fun g2 -> LABEL_TAC "dv2"
    (MATCH_MP (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS cov) g2))) THEN
  SUBGOAL_THEN
   `(!P. P IN (dom1:(B->bool)->bool)
         ==> &0 <= dest_frag (de2:(B->bool)frag) P) /\
    (!P. P IN (dom2:(B->bool)->bool) ==> &0 <= dest_frag de2 P)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ef1") (LABEL_TAC "ef2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "eff2" MATCH_MP_TAC THENL
     [USE_THEN "dp1" MATCH_MP_TAC; USE_THEN "dp2" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `u2:(C->bool)->bool`; `de2:(B->bool)frag`]
   COMPONENT_CHART_SECTION_POINTWISE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `u1:(C->bool)->bool`; `de2:(B->bool)frag`]
   COMPONENT_CHART_SECTION_POINTWISE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "s21") THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "s22") THEN
  MAP_EVERY (fun (a,b) -> USE_THEN a (fun th ->
    LABEL_TAC b (CONJUNCT2(REWRITE_RULE[curve_chart_section] th))))
   ["s21","c1"; "s22","c2"] THEN
  SUBGOAL_THEN
   `curve_cover_good_divisor ((dom1:(B->bool)->bool),dom2)
      (frag_sub (frag_add de' de2) (frag_add de ez)) /\
    curve_chart_reduction (dom1,(pm1:(B->bool)->(C->bool)))
      (frag_sub (frag_add de' de2) (frag_add de ez)) = frag_0 /\
    curve_chart_reduction (dom2,(pm2:(B->bool)->(C->bool)))
      (frag_sub (frag_add de' de2) (frag_add de ez)) = frag_0 /\
    frag_sub (frag_add de' de2) (frag_add de ez) IN
    curve_principal_divisors (k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_ADD THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_ADD] THEN
      MAP_EVERY (fun s -> USE_THEN s SUBST1_TAC) ["e1"; "c1"; "d1"; "z1"] THEN
      REWRITE_TAC[FRAG_MODULE `frag_sub (x:(C->bool)frag) x = frag_0`];
      REWRITE_TAC[CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_ADD] THEN
      MAP_EVERY (fun s -> USE_THEN s SUBST1_TAC) ["e2"; "c2"; "d2"; "z2"] THEN
      REWRITE_TAC[FRAG_MODULE `frag_sub (x:(C->bool)frag) x = frag_0`];
      REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
       [USE_THEN "cov" (MATCH_MP_TAC o
          MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
        MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_ADD THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `f:B` THEN
        REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
        X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
        REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD] THEN
        USE_THEN "o3" (fun o3 -> FIRST_ASSUM(fun th ->
          SUBST1_TAC(MATCH_MP o3 th))) THEN
        INT_ARITH_TAC]];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`frag_sub (frag_add de' de2) (frag_add de ez):(B->bool)frag`;
    `R:B->bool`] o MATCH_MP CURVE_COVER_NORMAL_FORM_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fi:B` MP_TAC) THEN
  INTRO_TAC "iw1 iw2 i0 ri1 ri2 oi ir ie" THEN
  USE_THEN "oi" (LABEL_TAC "oj" o
    REWRITE_RULE[DEST_FRAG_SUB; DEST_FRAG_ADD]) THEN
  MAP_EVERY EXISTS_TAC [`f:B`; `de2:(B->bool)frag`; `fi:B`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
(* ------------------------------------------------------------------------- *)
(* THE FUNCTION OF A SUM IS CLOSE TO 1. Let fi be integral with residue 1 on *)
(* both charts, with divisor de1 + de2 - de0 - ez for sections de0, de1, de2 *)
(* and value 1 at R. If ez and de1 are close within |lam| on both charts,    *)
(* then fi = 1 + t ph with |t| < |lam| and ph integral on both charts.       *)
(* (Write fi = 1 + c eps with a residue of eps not 0. If |lam| <= |c| the    *)
(* residues of eps have at most simple poles on u1 and u2 by COMPONENT_      *)
(* CHART_ADD_SIMPLE_POLES, so they are 0 by CURVE_COVER_SIMPLE_POLES_ZERO.)  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SECTION_SUM_CLOSE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R de0 de1 de2 fi lam.
           curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
             (u1,u2) /\
           curve_cover_good_divisor (dom1,dom2) ez /\
           curve_chart_section (dom1,pm1) u1 ez /\
           curve_chart_section (dom2,pm2) u2 ez /\
           curve_cover_good_divisor (dom1,dom2) de0 /\
           curve_chart_section (dom1,pm1) u1 de0 /\
           curve_chart_section (dom2,pm2) u2 de0 /\
           curve_cover_good_divisor (dom1,dom2) de1 /\
           curve_chart_section (dom1,pm1) u1 de1 /\
           curve_chart_section (dom2,pm2) u2 de1 /\
           curve_cover_good_divisor (dom1,dom2) de2 /\
           curve_chart_section (dom1,pm1) u1 de2 /\
           curve_chart_section (dom2,pm2) u2 de2 /\
           fi IN w1 /\ fi IN w2 /\
           r1 fi = ring_1 fb /\ r2 fi = ring_1 fb /\
           (!P. curve_place (k,l) h P
                ==> curve_ord l P fi =
                    (dest_frag de1 P + dest_frag de2 P) -
                    (dest_frag de0 P + dest_frag ez P)) /\
           R IN adom 0 /\ fi IN R /\ curve_eval (k,l) h R fi = ring_1 k /\
           lam IN ring_carrier k /\ ~(lam = ring_0 k) /\
           curve_chart_section_close (k,l) h v abv fb (w1,r1) (dom1,pm1) u1
             (ez,de1) lam /\
           curve_chart_section_close (k,l) h v abv fb (w2,r2) (dom2,pm2) u2
             (ez,de1) lam
           ==> ?t ph. t IN ring_carrier k /\ abv t < abv lam /\
                       ph IN w1 /\ ph IN w2 /\
                       fi = ring_add l (ring_1 l) (ring_mul l (h t) ph)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "gpos gz sz1 sz2 g0 s01 s02 g1 s11 s12 g2 s21 s22
             iw1 iw2 ri1 ri2 oi ra ir ie lk l0 cl1 cl2" THEN
  WILD_COVER_TAC THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["fu1",0; "fu2",1; "up1",2; "up2",3]) THEN
  ASM_CASES_TAC `fi:B = ring_1 l` THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 k:A`; `ring_0 l:B`] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
    USE_THEN "rp1" (fun rp -> REWRITE_TAC
     [el 1 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp))]) THEN
    USE_THEN "rp2" (fun rp -> REWRITE_TAC
     [el 1 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp))]) THEN
    USE_THEN "av" (fun av -> REWRITE_TAC[MATCH_MP ABSOLUTE_VALUE_0 av]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) (ring_0 k)`] RING_MUL_RZERO) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN REWRITE_TAC[RING_0] THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[MATCH_MP RING_ADD_RZERO (ISPEC `l:B ring` RING_1)]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `w2:B->bool`; `r2:B->C`; `fi:B`]
   REGULAR_PROLONGATIONS_UNIT_RESIDUE_SCALING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `ce:A`
   (X_CHOOSE_THEN `eps:B` MP_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cv") (CONJUNCTS_THEN2
   (LABEL_TAC "c0") (CONJUNCTS_THEN2 (LABEL_TAC "ci") (CONJUNCTS_THEN2
    (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "ew1") (CONJUNCTS_THEN2 (LABEL_TAC "ew2") (CONJUNCTS_THEN2
      (LABEL_TAC "ge") (LABEL_TAC "nz"))))))))) THEN
  USE_THEN "cv" (fun th -> USE_THEN "vk" (fun vk ->
    LABEL_TAC "ck" (MATCH_MP vk th))) THEN
  MAP_EVERY EXISTS_TAC [`c:A`; `eps:B`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_THEN(LABEL_TAC "lc") THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  USE_THEN "rp1" (fun rp ->
    let wc = el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)) in
    USE_THEN "ew1" (fun th -> LABEL_TAC "ec" (MATCH_MP wc th)) THEN
    USE_THEN "iw1" (fun th -> LABEL_TAC "gc" (MATCH_MP wc th))) THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P /\ curve_ord l P (fi:B) = &0
        ==> &0 <= curve_ord l P (eps:B) /\
            (curve_eval (k,l) h P fi = ring_1 k
             ==> curve_eval (k,l) h P eps = ring_0 k)`
  (LABEL_TAC "at") THENL
   [X_GEN_TAC `P:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "o0")) THEN
    USE_THEN "p1" (fun th -> USE_THEN "deg" (fun dg ->
      LABEL_TAC "d1" (MATCH_MP dg th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `fi:B`]
      CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "o0" SUBST1_TAC THEN REWRITE_TAC[INT_LE_REFL];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `fi:B`; `c:A`;
      `eps:B`] CURVE_PLACE_ONE_ADD_SMUL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e P. e < m /\ P IN (adom:num->(B->bool)->bool) e
          ==> curve_place (k,l) (h:A->B) P /\ curve_ord l P (fi:B) = &0`
  (LABEL_TAC "a0") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "ep") THEN
    USE_THEN "ep" (fun ep -> USE_THEN "anp" (fun anp ->
      LABEL_TAC "p1" (CONJUNCT1(MATCH_MP anp ep)))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "p1" (fun th -> USE_THEN "oi" (fun oi ->
      SUBST1_TAC(MATCH_MP oi th))) THEN
    USE_THEN "ep" (fun ep -> USE_THEN "gan" (fun gan ->
      MAP_EVERY (fun s -> USE_THEN s (fun gd ->
        REWRITE_TAC[MATCH_MP gan (CONJ gd ep)]))
       ["g1"; "g2"; "g0"; "gz"])) THEN
    REWRITE_TAC[INT_ADD_LID; INT_SUB_REFL];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `eps:B`; `R:B->bool`] o
   MATCH_MP CURVE_COVER_SIMPLE_POLES_ZERO) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> USE_THEN "nz" MP_TAC THEN REWRITE_TAC[th])] THEN
  REPLICATE_TAC 3 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun ep -> USE_THEN "a0" (fun a0 -> USE_THEN "at" (fun at ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP at (MATCH_MP a0 ep))))));
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "a0" (fun a0 -> USE_THEN "at" (fun at ->
      USE_THEN "m0" (fun m0 -> USE_THEN "ra" (fun ra ->
        USE_THEN "ie" (fun ev -> ACCEPT_TAC(MP
         (CONJUNCT2(MATCH_MP at (MATCH_MP a0 (CONJ m0 ra)))) ev))))));
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
      `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
      `pm1:(B->bool)->(C->bool)`; `u1:(C->bool)->bool`; `ez:(B->bool)frag`;
      `de0:(B->bool)frag`; `de1:(B->bool)frag`; `de2:(B->bool)frag`;
      `c:A`; `eps:B`; `fi:B`; `lam:A`] COMPONENT_CHART_ADD_SIMPLE_POLES);
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
      `fb:C ring`; `s:A->C`; `w2:B->bool`; `r2:B->C`;
      `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
      `pm2:(B->bool)->(C->bool)`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
      `de0:(B->bool)frag`; `de1:(B->bool)frag`; `de2:(B->bool)frag`;
      `c:A`; `eps:B`; `fi:B`; `lam:A`] COMPONENT_CHART_ADD_SIMPLE_POLES)] THEN
  (ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  USE_THEN "oi" MATCH_MP_TAC THENL
   [USE_THEN "dp1" MATCH_MP_TAC; USE_THEN "dp2" MATCH_MP_TAC] THEN
  FIRST_ASSUM ACCEPT_TAC);;
(* ------------------------------------------------------------------------- *)
(* TWO ARTIN-SCHREIER PAIRS WITH THE SAME JUMPS UP TO A CONSTANT. Let        *)
(* (a1,a2) and (b1,b2) be pairs of functions on the two residue curves with  *)
(* at most simple poles on u1 and u2 and no other pole. If their jumps at    *)
(* the nodes differ by one constant cst with cst^p = cst, then (b1 - a1) -   *)
(* cst and b2 - a2 are one and the same constant c0 (CURVE_COVER_CONSTANT of *)
(* FLT/mg_cover_sp.ml), so that in characteristic p                          *)
(*   (b_i^p - b_i) - (a_i^p - a_i) = c0^p - c0   for i = 1, 2.               *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_ARTIN_SCHREIER_CONSTANT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 p a1 a2 b1 b2 cst.
           curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
             (u1,u2) /\
           prime p /\ ring_of_num fb p = ring_0 fb /\
           a1 IN ring_carrier fb /\ a2 IN ring_carrier fb /\
           b1 IN ring_carrier fb /\ b2 IN ring_carrier fb /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN u1) ==> &0 <= curve_ord fb y a1) /\
           (!y. y IN u1 ==> -- &1 <= curve_ord fb y a1) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN u2) ==> &0 <= curve_ord fb y a2) /\
           (!y. y IN u2 ==> -- &1 <= curve_ord fb y a2) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN u1) ==> &0 <= curve_ord fb y b1) /\
           (!y. y IN u1 ==> -- &1 <= curve_ord fb y b1) /\
           (!y. curve_place (subfield_generated fb (IMAGE s v),fb) I y /\
                ~(y IN u2) ==> &0 <= curve_ord fb y b2) /\
           (!y. y IN u2 ==> -- &1 <= curve_ord fb y b2) /\
           cst IN IMAGE s v /\ ring_pow fb cst p = cst /\
           (!e. e < m
                ==> ring_sub fb
                     (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                 (xs e) b1)
                     (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                 (xt e) b2) =
                    ring_add fb
                     (ring_sub fb
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                   (xs e) a1)
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                   (xt e) a2))
                     cst)
           ==> ?c0. c0 IN IMAGE s v /\
                    ring_sub fb (ring_sub fb (ring_pow fb b1 p) b1)
                                (ring_sub fb (ring_pow fb a1 p) a1) =
                    ring_sub fb (ring_pow fb c0 p) c0 /\
                    ring_sub fb (ring_sub fb (ring_pow fb b2 p) b2)
                                (ring_sub fb (ring_pow fb a2 p) a2) =
                    ring_sub fb (ring_pow fb c0 p) c0`,
  let alg1 = prove
   (`!f a b a' b' c:C.
        a IN ring_carrier f /\ b IN ring_carrier f /\
        a' IN ring_carrier f /\ b' IN ring_carrier f /\
        c IN ring_carrier f /\
        ring_sub f a' b' = ring_add f (ring_sub f a b) c
        ==> ring_sub f (ring_sub f a' a) c = ring_sub f b' b`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and alg2 = prove
   (`!f x y b a c:C.
        x IN ring_carrier f /\ y IN ring_carrier f /\
        b IN ring_carrier f /\ a IN ring_carrier f /\ c IN ring_carrier f
        ==> ring_sub f (ring_sub f x b) (ring_sub f y a) =
            ring_sub f (ring_sub f (ring_sub f x y) c)
                       (ring_sub f (ring_sub f b a) c)`,
    REPEAT STRIP_TAC THEN RING_TAC)
  and alg3 = prove
   (`!f x y b a:C.
        x IN ring_carrier f /\ y IN ring_carrier f /\
        b IN ring_carrier f /\ a IN ring_carrier f
        ==> ring_sub f (ring_sub f x b) (ring_sub f y a) =
            ring_sub f (ring_sub f x y) (ring_sub f b a)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "gpos pp chp ac1 ac2 bc1 bc2 oa1 qa1 oa2 qa2 ob1 qb1 ob2 qb2
             ci cp jj" THEN
  WILD_COVER_TAC THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [curve_cover_general_position] th)
    in MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
        ["fu1",0; "fu2",1; "up1",2; "up2",3; "gq1",4; "gq2",5]) THEN
  SUBGOAL_THEN
   `(cst:C) IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))`
  (LABEL_TAC "ckb") THENL
   [USE_THEN "kb" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(cst:C) IN ring_carrier fb` (LABEL_TAC "cc") THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
    EXISTS_TAC `IMAGE (s:A->C) v` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y
        ==> curve_ord fb y (cst:C) = &0`
  (LABEL_TAC "oc") THENL
   [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `cst:C`] CURVE_ORD_CONST) THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub fb (b1:C) a1 IN ring_carrier fb /\
    ring_sub fb (ring_sub fb (b1:C) a1) cst IN ring_carrier fb /\
    ring_sub fb (b2:C) a2 IN ring_carrier fb`
  (CONJUNCTS_THEN2 (LABEL_TAC "dc1") (CONJUNCTS_THEN2 (LABEL_TAC "gc1")
    (LABEL_TAC "gc2"))) THENL
   [REPEAT CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC RING_SUB THEN CONJ_TAC) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y n. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
          n <= &0 /\ n <= curve_ord fb y (b1:C) /\ n <= curve_ord fb y a1
          ==> n <= curve_ord fb y (ring_sub fb (ring_sub fb b1 a1) cst)`
  (LABEL_TAC "og1") THENL
   [REPEAT GEN_TAC THEN INTRO_TAC "pl n0 nb na" THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `ring_sub fb (b1:C) a1`; `cst:C`; `n:int`]
     CURVE_ORD_SUB_LE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(ISPECL
       [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
        `y:C->bool`; `b1:C`; `a1:C`; `n:int`] CURVE_ORD_SUB_LE) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "pl" (fun pl -> USE_THEN "oc" (fun oc ->
        SUBST1_TAC(MATCH_MP oc pl))) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y n. curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I y /\
          n <= &0 /\ n <= curve_ord fb y (b2:C) /\ n <= curve_ord fb y a2
          ==> n <= curve_ord fb y (ring_sub fb b2 a2)`
  (LABEL_TAC "og2") THENL
   [REPEAT GEN_TAC THEN INTRO_TAC "pl n0 nb na" THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `y:C->bool`; `b2:C`; `a2:C`; `n:int`] CURVE_ORD_SUB_LE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `ring_sub fb (ring_sub fb (b1:C) a1) cst`;
    `ring_sub fb (b2:C) a2`] CURVE_COVER_CONSTANT) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 9 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
      USE_THEN "og1" MATCH_MP_TAC THEN REWRITE_TAC[INT_LE_REFL] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ob1" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "oa1" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
      USE_THEN "og1" MATCH_MP_TAC THEN
      REWRITE_TAC[INT_ARITH `-- &1:int <= &0`] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "up1" (fun up -> FIRST_ASSUM(fun th ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP up th))));
        USE_THEN "qb1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "qa1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:C->bool` THEN STRIP_TAC THEN
      USE_THEN "og2" MATCH_MP_TAC THEN REWRITE_TAC[INT_LE_REFL] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "ob2" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "oa2" MATCH_MP_TAC THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
      USE_THEN "og2" MATCH_MP_TAC THEN
      REWRITE_TAC[INT_ARITH `-- &1:int <= &0`] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "up2" (fun up -> FIRST_ASSUM(fun th ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP up th))));
        USE_THEN "qb2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "qa2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
    USE_THEN "em" (fun th -> USE_THEN "nd" (fun nd ->
      let t = MATCH_MP nd th in
      LABEL_TAC "x1" (CONJUNCT1 t) THEN LABEL_TAC "x2" (CONJUNCT2 t))) THEN
    USE_THEN "x1" (fun th -> USE_THEN "np1" (fun np ->
      LABEL_TAC "pl1" (MATCH_MP np th))) THEN
    USE_THEN "x2" (fun th -> USE_THEN "np2" (fun np ->
      LABEL_TAC "pl2" (MATCH_MP np th))) THEN
    USE_THEN "pl1" (fun th -> USE_THEN "degb" (fun dg ->
      LABEL_TAC "dg1" (MATCH_MP dg th))) THEN
    USE_THEN "pl2" (fun th -> USE_THEN "degb" (fun dg ->
      LABEL_TAC "dg2" (MATCH_MP dg th))) THEN
    USE_THEN "pl1" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
      LABEL_TAC "sr1" (el 2 ths) THEN
      LABEL_TAC "kw1" (REWRITE_RULE[I_THM] (el 6 ths))) THEN
    USE_THEN "pl2" (fun th ->
      LABEL_TAC "sr2" (el 2 (CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th)))) THEN
    SUBGOAL_THEN
     `~((xs:num->C->bool) e IN u1) /\ ~((xt:num->C->bool) e IN u2)`
    (CONJUNCTS_THEN2 (LABEL_TAC "nu1") (LABEL_TAC "nu2")) THENL
     [CONJ_TAC THEN DISCH_TAC THENL
       [USE_THEN "up1" (fun up -> FIRST_ASSUM(fun th ->
          MP_TAC(CONJUNCT2(MATCH_MP up th))));
        USE_THEN "up2" (fun up -> FIRST_ASSUM(fun th ->
          MP_TAC(CONJUNCT2(MATCH_MP up th))))] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(a1:C) IN (xs:num->C->bool) e /\ (b1:C) IN xs e /\
      (cst:C) IN xs e /\
      (a2:C) IN (xt:num->C->bool) e /\ (b2:C) IN xt e`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `(xs:num->C->bool) e`; `a1:C`]
         CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "oa1" MATCH_MP_TAC;
        MP_TAC(ISPECL
         [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `(xs:num->C->bool) e`; `b1:C`]
         CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "ob1" MATCH_MP_TAC;
        USE_THEN "kw1" MATCH_MP_TAC;
        MP_TAC(ISPECL
         [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `(xt:num->C->bool) e`; `a2:C`]
         CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "oa2" MATCH_MP_TAC;
        MP_TAC(ISPECL
         [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `(xt:num->C->bool) e`; `b2:C`]
         CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "ob2" MATCH_MP_TAC] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub fb (b1:C) a1 IN (xs:num->C->bool) e`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `ring_sub fb (b1:C) a1`; `cst:C`]
     CURVE_EVAL_RING_SUB) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `b1:C`; `a1:C`] CURVE_EVAL_RING_SUB) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xt:num->C->bool) e`; `b2:C`; `a2:C`] CURVE_EVAL_RING_SUB) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`;
      `(xs:num->C->bool) e`; `cst:C`] CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED; I_THM] THEN
    REPLICATE_TAC 4 (DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC alg1 THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC(REWRITE_RULE[SUBSET]
          RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
        EXISTS_TAC `IMAGE (s:A->C) v` THEN
        REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN NO_TAC) THEN
    USE_THEN "jj" (fun jj -> USE_THEN "em" (fun em ->
      ACCEPT_TAC(MATCH_MP jj em)));
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:C` (CONJUNCTS_THEN2 (LABEL_TAC "c0i")
   (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")))) THEN
  EXISTS_TAC `c0:C` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "e1" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`fb:C ring`; `p:num`; `b1:C`; `a1:C`]
      RING_FROBENIUS_SUB) THEN
    MP_TAC(ISPECL
     [`fb:C ring`; `p:num`; `ring_sub fb (b1:C) a1`; `cst:C`]
     RING_FROBENIUS_SUB) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cp" SUBST1_TAC THEN MATCH_MP_TAC alg2 THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "e2" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`fb:C ring`; `p:num`; `b2:C`; `a2:C`]
      RING_FROBENIUS_SUB) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC alg3 THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* TWO ARTIN-SCHREIER DATA WITH THE SAME JUMPS UP TO A CONSTANT HAVE THE     *)
(* SAME RESIDUES. Let (de,gf,eps,h1,h2) and (de',gf',eps',h1',h2') be data   *)
(* whose jumps at the nodes differ by one constant cst with cst^p = cst.     *)
(* By CURVE_COVER_ARTIN_SCHREIER_CONSTANT the residues of eps' - eps on the  *)
(* two charts are one constant c0^p - c0; eps' - eps has no pole on the      *)
(* annulus of the node 0 and vanishes at R, so that constant is 0            *)
(* (CURVE_COVER_RESIDUES_CONSTANT_ZERO).                                     *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_RESIDUES_EQ = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p lam de gf eps h1 h2 de' gf' eps' h1' h2' cst.
           curve_cover_artin_schreier_datum (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p lam (de,gf,eps,h1,h2) /\
           curve_cover_artin_schreier_datum (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p lam (de',gf',eps',h1',h2') /\
           ring_char fb = p /\
           lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ abv lam < &1 /\
           cst IN IMAGE s v /\ ring_pow fb cst p = cst /\
           (!e. e < m
                ==> ring_sub fb
                     (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                 (xs e) h1')
                     (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                 (xt e) h2') =
                    ring_add fb
                     (ring_sub fb
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                   (xs e) h1)
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                   (xt e) h2))
                     cst)
           ==> r1 eps' = r1 eps /\ r2 eps' = r2 eps`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_artin_schreier_datum; GSYM CONJ_ASSOC] THEN
  INTRO_TAC "kfa ea1 ea2 gea ha1 ha2 fa1 fa2 kfb eb1 eb2 geb hb1 hb2 fb1 fb2
             chr lk l0 l1 ci cp jj" THEN
  WILD_COVER_TAC THEN
  USE_THEN "kfa" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th))))
   ["gpos",0; "pp",7; "ra",13]) THEN
  SUBGOAL_THEN `ring_of_num fb p = ring_0 (fb:C ring)` (LABEL_TAC "chp") THENL
   [USE_THEN "chr" (SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `de':(B->bool)frag`; `gf':B`; `lam:A`; `eps':B`;
    `h1':C`; `h2':C`] o MATCH_MP CURVE_COVER_KUMMER_ARTIN_SCHREIER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["ob1",0; "qb1",1; "ob2",2; "qb2",3; "annb",6; "evb",7]) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `lam:A`; `eps:B`;
    `h1:C`; `h2:C`] o MATCH_MP CURVE_COVER_KUMMER_ARTIN_SCHREIER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["oa1",0; "qa1",1; "oa2",2; "qa2",3; "anna",6; "eva",7]) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `p:num`; `h1:C`; `h2:C`;
    `h1':C`; `h2':C`; `cst:C`] o
    MATCH_MP CURVE_COVER_ARTIN_SCHREIER_CONSTANT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:C` (CONJUNCTS_THEN2 (LABEL_TAC "c0i")
   (CONJUNCTS_THEN2 (LABEL_TAC "i1") (LABEL_TAC "i2")))) THEN
  USE_THEN "rp1" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    USE_THEN "ea1" (fun a -> USE_THEN "eb1" (fun b ->
      let t = MATCH_MP (el 7 ths) (CONJ b a) in
      LABEL_TAC "dw1" (CONJUNCT1 t) THEN LABEL_TAC "dr1" (CONJUNCT2 t) THEN
      LABEL_TAC "ac" (MATCH_MP (el 0 ths) a) THEN
      LABEL_TAC "bc" (MATCH_MP (el 0 ths) b) THEN
      LABEL_TAC "ra1" (MATCH_MP (el 3 ths) a) THEN
      LABEL_TAC "rb1" (MATCH_MP (el 3 ths) b)))) THEN
  USE_THEN "rp2" (fun rp ->
    let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
    USE_THEN "ea2" (fun a -> USE_THEN "eb2" (fun b ->
      let t = MATCH_MP (el 7 ths) (CONJ b a) in
      LABEL_TAC "dw2" (CONJUNCT1 t) THEN LABEL_TAC "dr2" (CONJUNCT2 t) THEN
      LABEL_TAC "ra2" (MATCH_MP (el 3 ths) a) THEN
      LABEL_TAC "rb2" (MATCH_MP (el 3 ths) b)))) THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  SUBGOAL_THEN
   `!P. P IN (adom:num->(B->bool)->bool) 0
        ==> &0 <= curve_ord l P (ring_sub l (eps':B) eps)`
  (LABEL_TAC "od") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `eps':B`; `eps:B`;
      `&0:int`] CURVE_ORD_SUB_LE) THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[INT_LE_REFL] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "anp" (fun anp -> USE_THEN "m0" (fun m0 ->
        FIRST_ASSUM(fun th ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP anp (CONJ m0 th))))));
      USE_THEN "annb" MATCH_MP_TAC THEN EXISTS_TAC `0` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "anna" MATCH_MP_TAC THEN EXISTS_TAC `0` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "anp" (fun anp -> USE_THEN "m0" (fun m0 ->
    USE_THEN "ra" (fun ra ->
      LABEL_TAC "rpl" (CONJUNCT1(MATCH_MP anp (CONJ m0 ra)))))) THEN
  USE_THEN "rpl" (fun th -> USE_THEN "deg" (fun dg ->
    LABEL_TAC "rdg" (MATCH_MP dg th))) THEN
  SUBGOAL_THEN `(eps':B) IN R /\ (eps:B) IN R` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `eps':B`]
       CURVE_PLACE_MEM_OF_ORD_NONNEG);
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `eps:B`]
       CURVE_PLACE_MEM_OF_ORD_NONNEG)] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "annb" MATCH_MP_TAC; USE_THEN "anna" MATCH_MP_TAC] THEN
    EXISTS_TAC `0` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) R (ring_sub l (eps':B) eps) = ring_0 k`
  (LABEL_TAC "ed") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `eps':B`; `eps:B`]
     CURVE_EVAL_RING_SUB) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "evb" SUBST1_TAC THEN USE_THEN "eva" SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub fb (ring_pow fb (c0:C) p) c0 IN IMAGE (s:A->C) v`
  (LABEL_TAC "cci") THENL
   [MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `ring_pow fb (c0:C) p`;
      `c0:C`] RING_SUB) THEN
    MP_TAC(ISPECL
     [`subfield_generated fb (IMAGE (s:A->C) v)`; `c0:C`; `p:num`]
     RING_POW) THEN
    REWRITE_TAC[RING_POW_SUBFIELD_GENERATED;
                RING_SUB_SUBFIELD_GENERATED] THEN
    USE_THEN "kb" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "c0i" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`ring_sub l (eps':B) eps`; `R:B->bool`;
    `ring_sub fb (ring_pow fb (c0:C) p) c0`] o
    MATCH_MP CURVE_COVER_RESIDUES_CONSTANT_ZERO) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 6 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    CONJ_TAC THENL
     [USE_THEN "dr1" SUBST1_TAC THEN USE_THEN "fb1" SUBST1_TAC THEN
      USE_THEN "fa1" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "dr2" SUBST1_TAC THEN USE_THEN "fb2" SUBST1_TAC THEN
      USE_THEN "fa2" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "cz")] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`fb:C ring`; `(r1:B->C) eps'`; `(r1:B->C) eps`]
      RING_SUB_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "fb1" SUBST1_TAC THEN USE_THEN "fa1" SUBST1_TAC THEN
    USE_THEN "i1" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`fb:C ring`; `(r2:B->C) eps'`; `(r2:B->C) eps`]
      RING_SUB_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "fb2" SUBST1_TAC THEN USE_THEN "fa2" SUBST1_TAC THEN
    USE_THEN "i2" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* INJECTIVITY. Two Artin-Schreier data (de,gf,eps,h1,h2) and                *)
(* (de',gf',eps',h1',h2') whose jumps at the nodes differ by one constant    *)
(* cst with cst^p = cst have linearly equivalent sections: there is f with   *)
(* div f = de' - de. (The residues of eps and eps' agree by CURVE_COVER_     *)
(* KUMMER_RESIDUES_EQ. Let de'' be the section of the class of de - de' and  *)
(* fi the function with divisor de' + de'' - de - ez (CURVE_COVER_SECTION_   *)
(* SUM); fi = 1 + t ph with |t| < |lam| (CURVE_COVER_SECTION_SUM_CLOSE), so  *)
(* fi^p = 1 + lam^p psi with psi of residue 0. Then gf fi^p / gf' is a       *)
(* Kummer function of de'' that is 1 modulo lam^p times the maximal ideals,  *)
(* and de'' = ez by CURVE_COVER_KUMMER_ONE.)                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_INJECTIVE = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p lam de gf eps h1 h2 de' gf' eps' h1' h2' cst.
           curve_cover_artin_schreier_datum (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p lam (de,gf,eps,h1,h2) /\
           curve_cover_artin_schreier_datum (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p lam (de',gf',eps',h1',h2') /\
           curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h) /\
           ring_char fb = p /\
           lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ abv lam < &1 /\
           abv lam pow (p - 1) = abv(ring_of_num k p) /\
           cst IN IMAGE s v /\ ring_pow fb cst p = cst /\
           (!e. e < m
                ==> ring_sub fb
                     (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                 (xs e) h1')
                     (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                 (xt e) h2') =
                    ring_add fb
                     (ring_sub fb
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                   (xs e) h1)
                       (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                                   (xt e) h2))
                     cst)
           ==> ?f. f IN ring_carrier l /\ ~(f = ring_0 l) /\
                   !P. curve_place (k,l) h P
                       ==> curve_ord l P f =
                           dest_frag de' P - dest_frag de P`,
  let kord = prove
   (`!k l (h:A->B) P g1 fi g2 p a b c.
        field l /\ curve_place (k,l) h P /\
        g1 IN ring_carrier l /\ ~(g1 = ring_0 l) /\
        fi IN ring_carrier l /\ ~(fi = ring_0 l) /\
        g2 IN ring_carrier l /\ ~(g2 = ring_0 l) /\ ~(p = 0) /\
        curve_ord l P g1 = &p * a /\ curve_ord l P fi = b /\
        curve_ord l P g2 = &p * c
        ==> curve_ord l P
             (ring_mul l (ring_mul l g1 (ring_pow l fi p)) (ring_inv l g2)) =
            &p * ((a + b) - c)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow l (fi:B) p IN ring_carrier l /\
      ~(ring_pow l fi p = ring_0 l) /\
      ring_inv l (g2:B) IN ring_carrier l /\
      ~(ring_inv l g2 = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (g1:B) (ring_pow l fi p) IN ring_carrier l /\
      ~(ring_mul l g1 (ring_pow l fi p) = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
      `ring_mul l (g1:B) (ring_pow l fi p)`; `ring_inv l (g2:B)`]
     CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g1:B`;
      `ring_pow l (fi:B) p`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `fi:B`; `p:num`]
     CURVE_ORD_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `g2:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC INT_RING)
  and kev = prove
   (`!k l (h:A->B) R g1 fi g2 p.
        field_extension (k,l) h /\ curve_place (k,l) h R /\
        curve_place_degree (k,l) h R = 1 /\
        g1 IN R /\ fi IN R /\ g2 IN R /\ ~(g2 = ring_0 l) /\
        curve_ord l R g2 = &0 /\
        curve_eval (k,l) h R g1 = ring_1 k /\
        curve_eval (k,l) h R fi = ring_1 k /\
        curve_eval (k,l) h R g2 = ring_1 k
        ==> ring_mul l (ring_mul l g1 (ring_pow l fi p)) (ring_inv l g2)
            IN R /\
            curve_eval (k,l) h R
             (ring_mul l (ring_mul l g1 (ring_pow l fi p)) (ring_inv l g2)) =
            ring_1 k`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe pl dg g1r fir g2r g20 o2 e1 ef e2" THEN
    USE_THEN "pl" (fun th ->
      let ths = CONJUNCTS(MATCH_MP CURVE_PLACE_IMP th) in
      LABEL_TAC "sr" (el 2 ths) THEN
      LABEL_TAC "sub" (GEN_REWRITE_RULE I [SUBSET] (el 3 ths))) THEN
    USE_THEN "g2r" (fun th -> USE_THEN "sub" (fun sb ->
      LABEL_TAC "g2c" (MATCH_MP sb th))) THEN
    SUBGOAL_THEN `ring_inv l (g2:B) IN R` (LABEL_TAC "ir") THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `ring_inv l (g2:B)`]
       CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g2:B`]
        CURVE_ORD_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_INV] THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow l (fi:B) p IN R /\ ring_mul l g1 (ring_pow l fi p) IN R`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_POW THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g2:B`]
      CURVE_EVAL_INV) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `fi:B`; `p:num`]
     CURVE_EVAL_POW) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g1:B`;
      `ring_pow l (fi:B) p`] CURVE_EVAL_MUL) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`;
      `ring_mul l (g1:B) (ring_pow l fi p)`; `ring_inv l (g2:B)`]
     CURVE_EVAL_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    REPLICATE_TAC 4 (DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[RING_POW_ONE; RING_INV_1] THEN
    SIMP_TAC[RING_MUL_LID; RING_1])
  and chart = prove
   (`!k l (h:A->B) v (fb:C ring) s w r g1 fi g2 hl e e' ps p.
        field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
        regular_prolongation (k,l) h v (fb,s) (w,r) /\
        g1 IN w /\ fi IN w /\ g2 IN w /\
        r g1 = ring_1 fb /\ r fi = ring_1 fb /\ r g2 = ring_1 fb /\
        hl IN w /\ e IN w /\ e' IN w /\ ps IN w /\
        r e' = r e /\ r ps = ring_0 fb
        ==> ring_mul l (ring_mul l g1 (ring_pow l fi p)) (ring_inv l g2)
            IN w /\
            r(ring_mul l (ring_mul l g1 (ring_pow l fi p)) (ring_inv l g2)) =
            ring_1 fb /\
            ring_mul l
             (ring_add l (ring_sub l e e')
               (ring_add l ps (ring_mul l (ring_mul l hl e) ps)))
             (ring_inv l g2) IN w /\
            r(ring_mul l
               (ring_add l (ring_sub l e e')
                 (ring_add l ps (ring_mul l (ring_mul l hl e) ps)))
               (ring_inv l g2)) = ring_0 fb`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "fe vs ff rp g1w fiw g2w r1 rf r2 hw ew ew' pw re rp0" THEN
    USE_THEN "rp" (fun rp ->
      let ths = CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp) in
      MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
       ["rc",3; "add",6; "sub",7; "mul",8; "pow",9]) THEN
    USE_THEN "ff" (LABEL_TAC "nt" o MATCH_MP FIELD_NONTRIVIAL) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `g2:B`] REGULAR_PROLONGATION_INV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "r2" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "r2" SUBST1_TAC THEN REWRITE_TAC[RING_INV_1] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iw") (LABEL_TAC "ri")) THEN
    SUBGOAL_THEN
     `ring_mul l (hl:B) e IN w /\ (r:B->C) hl IN ring_carrier fb /\
      r e IN ring_carrier fb`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_mul l (hl:B) e) ps IN w /\
      ring_mul fb ((r:B->C) hl) (r e) IN ring_carrier fb`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_LID; RING_MUL_RID; RING_1;
                 RING_SUB_REFL; RING_MUL_RZERO; RING_ADD_LZERO; RING_0])
  and alg = prove
   (`!r hl e e' ps g2 gi:B.
        hl IN ring_carrier r /\ e IN ring_carrier r /\
        e' IN ring_carrier r /\ ps IN ring_carrier r /\
        g2 IN ring_carrier r /\ gi IN ring_carrier r /\
        g2 = ring_add r (ring_1 r) (ring_mul r hl e') /\
        ring_mul r g2 gi = ring_1 r
        ==> ring_mul r
             (ring_mul r (ring_add r (ring_1 r) (ring_mul r hl e))
                         (ring_add r (ring_1 r) (ring_mul r hl ps))) gi =
            ring_add r (ring_1 r)
             (ring_mul r hl
               (ring_mul r
                 (ring_add r (ring_sub r e e')
                   (ring_add r ps (ring_mul r (ring_mul r hl e) ps)))
                 gi))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "da db dz chr lk l0 l1 lp ci cp jj" THEN WILD_COVER_TAC THEN
  USE_THEN "da" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_artin_schreier_datum] th))))
   ["kfa",0; "ea1",1; "ea2",2; "gea",3]) THEN
  USE_THEN "db" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_artin_schreier_datum] th))))
   ["kfb",0; "eb1",1; "eb2",2; "geb",3; "hb1",4; "hb2",5; "fb1",6;
    "fb2",7]) THEN
  USE_THEN "kfa" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th))))
   ["gpos",0; "gz",1; "sz1",2; "sz2",3; "gd",4; "sd1",5; "sd2",6; "pp",7;
    "gw1",8; "gw2",9; "rg1",10; "rg2",11; "og",12; "ra",13; "gr",14;
    "ev",15]) THEN
  USE_THEN "kfb" (fun th -> MAP_EVERY (fun (s,i) -> LABEL_TAC s
    (el i (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th))))
   ["gdb",4; "sb1",5; "sb2",6; "hw1",8; "hw2",9; "rh1",10; "rh2",11;
    "ogb",12; "grb",14; "evb",15]) THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `lam:A`; `de:(B->bool)frag`; `gf:B`; `eps:B`;
    `h1:C`; `h2:C`; `de':(B->bool)frag`; `gf':B`; `eps':B`; `h1':C`;
    `h2':C`; `cst:C`] o MATCH_MP CURVE_COVER_KUMMER_RESIDUES_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q1") (LABEL_TAC "q2")) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `de':(B->bool)frag`; `gf':B`; `lam:A`; `eps':B`;
    `h1':C`; `h2':C`] o MATCH_MP CURVE_COVER_KUMMER_ARTIN_SCHREIER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "cl1" (el 4 ths) THEN LABEL_TAC "cl2" (el 5 ths)) THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `de:(B->bool)frag`; `de':(B->bool)frag`] o
    MATCH_MP CURVE_COVER_SECTION_SUM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (X_CHOOSE_THEN `dx:(B->bool)frag`
   (X_CHOOSE_THEN `fi:B` MP_TAC))) THEN
  INTRO_TAC "fc f0 o3 gx sx1 sx2 iw1 iw2 i0 ri1 ri2 oi ir ie" THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `de:(B->bool)frag`; `de':(B->bool)frag`;
    `dx:(B->bool)frag`; `fi:B`; `lam:A`] o
    MATCH_MP CURVE_COVER_SECTION_SUM_CLOSE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `ph:B` MP_TAC)) THEN
  INTRO_TAC "tk tl pw1 pw2 fe1" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`; `w2:B->bool`;
    `r2:B->C`; `p:num`; `lam:A`; `t:A`; `ph:B`; `fi:B`]
   REGULAR_PROLONGATIONS_POW_PRIME_CONGRUENT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:B` MP_TAC) THEN
  INTRO_TAC "sw1 sw2 rs1 rs2 fip" THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `lam:A`; `p:num`]
    ABSOLUTE_VALUE_POW_NONUNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  INTRO_TAC "qk qv q0 qi aq" THEN
  USE_THEN "vs" (fun vs -> USE_THEN "qv" (fun qv ->
    USE_THEN "rp1" (fun rp -> LABEL_TAC "lw1"
     (CONJUNCT1(MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
        REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) qv))) THEN
    USE_THEN "rp2" (fun rp -> LABEL_TAC "lw2"
     (CONJUNCT1(MATCH_MP (CONJUNCT2(CONJUNCT2(MATCH_MP
        REGULAR_PROLONGATION_MUL_FACTS (CONJ vs rp)))) qv))))) THEN
  USE_THEN "ff" (LABEL_TAC "nt" o MATCH_MP FIELD_NONTRIVIAL) THEN
  USE_THEN "rp1" (fun rp -> LABEL_TAC "wc"
    (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp))) THEN
    LABEL_TAC "rz"
    (el 4 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))) THEN
  SUBGOAL_THEN `~(gf:B = ring_0 l) /\ ~(gf':B = ring_0 l)`
  (CONJUNCTS_THEN2 (LABEL_TAC "gn") (LABEL_TAC "hn")) THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [USE_THEN "rg1" MP_TAC; USE_THEN "rh1" MP_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhand o concl)) THEN
    USE_THEN "rz" SUBST1_TAC THEN DISCH_THEN(MP_TAC o SYM) THEN
    USE_THEN "nt" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(gf:B) IN ring_carrier l /\ (gf':B) IN ring_carrier l /\
    (fi:B) IN ring_carrier l /\ (eps:B) IN ring_carrier l /\
    (eps':B) IN ring_carrier l /\ (ps:B) IN ring_carrier l /\
    (h:A->B) (ring_pow k lam p) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN USE_THEN "wc" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `gf:B`; `fi:B`; `gf':B`;
    `(h:A->B) (ring_pow k lam p)`; `eps:B`; `eps':B`; `ps:B`; `p:num`]
   chart) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `gf:B`; `fi:B`; `gf':B`;
    `(h:A->B) (ring_pow k lam p)`; `eps:B`; `eps':B`; `ps:B`; `p:num`]
   chart) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xw1") (CONJUNCTS_THEN2
   (LABEL_TAC "xr1") (CONJUNCTS_THEN2 (LABEL_TAC "yw1")
     (LABEL_TAC "yr1")))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xw2") (CONJUNCTS_THEN2
   (LABEL_TAC "xr2") (CONJUNCTS_THEN2 (LABEL_TAC "yw2")
     (LABEL_TAC "yr2")))) THEN
  SUBGOAL_THEN
   `ring_mul l (ring_mul l gf (ring_pow l fi p)) (ring_inv l gf') =
    ring_add l (ring_1 l)
     (ring_mul l ((h:A->B) (ring_pow k lam p))
       (ring_mul l
         (ring_add l (ring_sub l eps eps')
           (ring_add l ps
             (ring_mul l (ring_mul l (h (ring_pow k lam p)) eps) ps)))
         (ring_inv l gf')))`
  (LABEL_TAC "gid") THENL
   [USE_THEN "fip" SUBST1_TAC THEN USE_THEN "gea" SUBST1_TAC THEN
    MATCH_MP_TAC alg THEN EXISTS_TAC `gf':B` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FIELD_MUL_RINV THEN REPEAT CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "cov" (LABEL_TAC "anp" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULUS_PLACES) THEN
  USE_THEN "cov" (LABEL_TAC "gan" o
    MATCH_MP CURVE_TWO_COMPONENT_COVERING_GOOD_ANNULUS) THEN
  USE_THEN "anp" (fun anp -> USE_THEN "m0" (fun m0 ->
    USE_THEN "ra" (fun ra ->
      LABEL_TAC "rpl" (CONJUNCT1(MATCH_MP anp (CONJ m0 ra)))))) THEN
  USE_THEN "rpl" (fun th -> USE_THEN "deg" (fun dg ->
    LABEL_TAC "rdg" (MATCH_MP dg th))) THEN
  USE_THEN "gan" (fun gan -> USE_THEN "m0" (fun m0 ->
    USE_THEN "ra" (fun ra ->
      MAP_EVERY (fun (a,b) -> USE_THEN a (fun g ->
        LABEL_TAC b (MATCH_MP gan (CONJ g (CONJ m0 ra)))))
       ["gz","zr"; "gdb","br"; "gx","xr"]))) THEN
  SUBGOAL_THEN `curve_ord l R (gf':B) = &0` (LABEL_TAC "orb") THENL
   [USE_THEN "rpl" (fun th -> USE_THEN "ogb" (fun og ->
      SUBST1_TAC(MATCH_MP og th))) THEN
    USE_THEN "br" SUBST1_TAC THEN USE_THEN "zr" SUBST1_TAC THEN
    REWRITE_TAC[INT_SUB_REFL; INT_MUL_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `gf:B`; `fi:B`; `gf':B`;
    `p:num`] kev) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xev")) THEN
  ABBREV_TAC
   `gx:B = ring_mul l (ring_mul l gf (ring_pow l fi p)) (ring_inv l gf')` THEN
  SUBGOAL_THEN
   `!P. curve_place (k,l) (h:A->B) P
        ==> curve_ord l P (gx:B) =
            &p * (dest_frag (dx:(B->bool)frag) P - dest_frag ez P)`
  (LABEL_TAC "ox") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN EXPAND_TAC "gx" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gf:B`; `fi:B`;
      `gf':B`; `p:num`;
      `dest_frag (de:(B->bool)frag) P - dest_frag ez P`;
      `(dest_frag (de':(B->bool)frag) P + dest_frag dx P) -
       (dest_frag de P + dest_frag ez P)`;
      `dest_frag (de':(B->bool)frag) P - dest_frag ez P`] kord) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "og" MATCH_MP_TAC; USE_THEN "oi" MATCH_MP_TAC;
        USE_THEN "ogb" MATCH_MP_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `py:B =
    ring_mul l
     (ring_add l (ring_sub l eps eps')
       (ring_add l ps
         (ring_mul l (ring_mul l ((h:A->B) (ring_pow k lam p)) eps) ps)))
     (ring_inv l gf')` THEN
  SUBGOAL_THEN
   `curve_cover_kummer_function (k,l) (h:A->B) v ((fb:C ring),s) (w1,r1)
      (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
      (u1,u2) ez R p (dx,gx)`
  (LABEL_TAC "kfx") THENL
   [REWRITE_TAC[curve_cover_kummer_function] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `dx:(B->bool)frag`; `gx:B`; `lam:A`; `py:B`] o
    MATCH_MP CURVE_COVER_KUMMER_ONE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "dz2") THEN
  EXISTS_TAC `f:B` THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  USE_THEN "o3" (fun o3 -> FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP o3 th))) THEN
  USE_THEN "dz2" (fun dz -> FIRST_ASSUM(fun th ->
    SUBST1_TAC(MATCH_MP dz th))) THEN
  INT_ARITH_TAC);;

(* ========================================================================= *)
(* 6. THE COUNT.                                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* THE SECTION AND THE KUMMER FUNCTION OF A CLASS. A good class x of Pic0    *)
(* with x^p = 1 and with trivial specialization is the class of de - ez for  *)
(* a section de (CURVE_COVER_SECTION of FLT/mg_cover_sp.ml), and             *)
(* p (de - ez) is the divisor of a Kummer function gf, normalised to have    *)
(* residue 1 on both charts and the value 1 at R                             *)
(* (CURVE_COVER_NORMAL_FORM_AT).                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_FUNCTION_EXISTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p x.
           curve_cover_general_position (fb,s) v (m,xs) (nodes1,nodes2)
             (u1,u2) /\
           curve_cover_good_divisor (dom1,dom2) ez /\
           curve_chart_section (dom1,pm1) u1 ez /\
           curve_chart_section (dom2,pm2) u2 ez /\
           curve_divisor_degree (k,l) h ez = &(curve_genus (k,l) h) /\
           R IN adom 0 /\ prime p /\
           curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2) x /\
           group_pow (curve_pic0 (k,l) h) x p =
           group_id(curve_pic0 (k,l) h) /\
           curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
             (curve_cover_nodes m (xs,xt)) x =
           group_id(curve_glued_pic0
                     (subfield_generated fb (IMAGE s v),fb) I
                     (curve_cover_nodes m (xs,xt)))
           ==> ?de gf.
                 curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
                   (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
                   (u1,u2) ez R p (de,gf) /\
                 curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                   (frag_sub de ez) /\
                 x = right_coset
                      (free_abelian_group {P | curve_place (k,l) h P})
                      (curve_principal_divisors (k,l) h INTER
                       {c | curve_divisor_degree (k,l) h c = &0})
                      (frag_sub de ez)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "gpos gz sz1 sz2 dz ra pp gc pw sp" THEN WILD_COVER_TAC THEN
  USE_THEN "gpos" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_general_position] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["fu1",0; "fu2",1; "up1",2; "up2",3]) THEN
  MAP_EVERY (fun (a,b) -> USE_THEN a (fun th ->
    LABEL_TAC b (CONJUNCT2(REWRITE_RULE[curve_chart_section] th))))
   ["sz1","z1"; "sz2","z2"] THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "gc" (MP_TAC o REWRITE_RULE[curve_cover_good_class]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag`
   (CONJUNCTS_THEN2 (LABEL_TAC "adm") SUBST_ALL_TAC)) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "adm" (fun adm -> LABEL_TAC "d00"
    (MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ cov adm)))) THEN
  USE_THEN "adm" (LABEL_TAC "g0" o CONJUNCT1 o
    REWRITE_RULE[curve_cover_admissible]) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "g0" (fun g -> LABEL_TAC "dv0"
    (MATCH_MP (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS cov) g))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `d0:(B->bool)frag`; `p:num`]
   CURVE_PIC0_POW_EQ_ID_ORD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:B` MP_TAC) THEN INTRO_TAC "gc0 gn0 og0" THEN
  USE_THEN "cov" (fun cov -> USE_THEN "adm" (fun adm -> USE_THEN "sp"
   (fun sp -> LABEL_TAC "glu" (EQ_MP
     (MATCH_MP (MATCH_MP CURVE_COVER_SP_EQ_ID cov) adm) sp)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `u1:(C->bool)->bool`;
    `u2:(C->bool)->bool`; `d0:(B->bool)frag`; `ez:(B->bool)frag`]
   CURVE_COVER_SECTION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` (X_CHOOSE_THEN `de:(B->bool)frag`
    MP_TAC)) THEN
  INTRO_TAC "fc f0 gd o2 eff pw1 pw2 dg1 dg2" THEN
  USE_THEN "cov" (fun cov -> USE_THEN "gd" (fun g -> LABEL_TAC "dv"
    (MATCH_MP (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS cov) g))) THEN
  SUBGOAL_THEN
   `(!P. P IN (dom1:(B->bool)->bool)
         ==> &0 <= dest_frag (de:(B->bool)frag) P) /\
    (!P. P IN (dom2:(B->bool)->bool) ==> &0 <= dest_frag de P)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ef1") (LABEL_TAC "ef2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    USE_THEN "eff" MATCH_MP_TAC THENL
     [USE_THEN "dp1" MATCH_MP_TAC; USE_THEN "dp2" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w2:B->bool`; `r2:B->C`; `dom2:(B->bool)->bool`;
    `nodes2:(C->bool)->bool`; `pm2:(B->bool)->(C->bool)`;
    `u2:(C->bool)->bool`; `de:(B->bool)frag`]
   COMPONENT_CHART_SECTION_POINTWISE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `dom1:(B->bool)->bool`;
    `nodes1:(C->bool)->bool`; `pm1:(B->bool)->(C->bool)`;
    `u1:(C->bool)->bool`; `de:(B->bool)frag`]
   COMPONENT_CHART_SECTION_POINTWISE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sd1") THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sd2") THEN
  MAP_EVERY (fun (a,b) -> USE_THEN a (fun th ->
    LABEL_TAC b (CONJUNCT2(REWRITE_RULE[curve_chart_section] th))))
   ["sd1","c1"; "sd2","c2"] THEN
  SUBGOAL_THEN
   `curve_cover_good_divisor ((dom1:(B->bool)->bool),dom2)
      (frag_sub de ez) /\
    curve_chart_reduction (dom1,(pm1:(B->bool)->(C->bool)))
      (frag_sub de ez) = frag_0 /\
    curve_chart_reduction (dom2,(pm2:(B->bool)->(C->bool)))
      (frag_sub de ez) = frag_0`
  (CONJUNCTS_THEN2 (LABEL_TAC "gs") (CONJUNCTS_THEN2 (LABEL_TAC "rs1")
    (LABEL_TAC "rs2"))) THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[CURVE_CHART_REDUCTION_SUB] THEN
      USE_THEN "c1" SUBST1_TAC THEN USE_THEN "z1" SUBST1_TAC THEN
      REWRITE_TAC[FRAG_MODULE `frag_sub (x:(C->bool)frag) x = frag_0`];
      REWRITE_TAC[CURVE_CHART_REDUCTION_SUB] THEN
      USE_THEN "c2" SUBST1_TAC THEN USE_THEN "z2" SUBST1_TAC THEN
      REWRITE_TAC[FRAG_MODULE `frag_sub (x:(C->bool)frag) x = frag_0`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (ring_pow l (f:B) p) g0 IN ring_carrier l /\
    ~(ring_mul l (ring_pow l (f:B) p) g0 = ring_0 l) /\
    (!P. curve_place (k,l) (h:A->B) P
         ==> curve_ord l P (ring_mul l (ring_pow l f p) g0) =
             &p * (dest_frag (de:(B->bool)frag) P - dest_frag ez P))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow l (f:B) p IN ring_carrier l /\ ~(ring_pow l f p = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "fl" (fun fl -> USE_THEN "fc" (fun fc ->
          REWRITE_TAC[MATCH_MP FIELD_POW_EQ_0 (CONJ fl fc)])) THEN
        USE_THEN "f0" (fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`l:B ring`; `ring_pow l (f:B) p`; `g0:B`]
        FIELD_MUL_EQ_0) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pl") THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
        `ring_pow l (f:B) p`; `g0:B`] CURVE_ORD_MUL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`; `p:num`]
       CURVE_ORD_POW) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "pl" (fun pl -> USE_THEN "og0" (fun og ->
        SUBST1_TAC(MATCH_MP og pl))) THEN
      USE_THEN "pl" (fun pl -> USE_THEN "o2" (fun o2 ->
        SUBST1_TAC(MATCH_MP o2 pl))) THEN
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_good_divisor ((dom1:(B->bool)->bool),dom2)
      (frag_cmul (&p) (frag_sub de ez)) /\
    curve_chart_reduction (dom1,(pm1:(B->bool)->(C->bool)))
      (frag_cmul (&p) (frag_sub de ez)) = frag_0 /\
    curve_chart_reduction (dom2,(pm2:(B->bool)->(C->bool)))
      (frag_cmul (&p) (frag_sub de ez)) = frag_0 /\
    frag_cmul (&p) (frag_sub de ez) IN
    curve_principal_divisors (k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_CMUL THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[CURVE_CHART_REDUCTION_CMUL] THEN
      USE_THEN "rs1" SUBST1_TAC THEN
      REWRITE_TAC[FRAG_MODULE
       `frag_cmul n (frag_0:(C->bool)frag) = frag_0`];
      REWRITE_TAC[CURVE_CHART_REDUCTION_CMUL] THEN
      USE_THEN "rs2" SUBST1_TAC THEN
      REWRITE_TAC[FRAG_MODULE
       `frag_cmul n (frag_0:(C->bool)frag) = frag_0`];
      REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [USE_THEN "cov" (MATCH_MP_TAC o
          MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
        MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_CMUL THEN
        FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `ring_mul l (ring_pow l (f:B) p) g0` THEN
        REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
        X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
        REWRITE_TAC[DEST_FRAG_CMUL; DEST_FRAG_SUB] THEN
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`frag_cmul (&p) (frag_sub de ez):(B->bool)frag`; `R:B->bool`] o
   MATCH_MP CURVE_COVER_NORMAL_FORM_AT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gf:B` MP_TAC) THEN
  INTRO_TAC "gw1 gw2 gn rg1 rg2 og gr ev" THEN
  USE_THEN "og" (LABEL_TAC "oh" o
    REWRITE_RULE[DEST_FRAG_CMUL; DEST_FRAG_SUB]) THEN
  MAP_EVERY EXISTS_TAC [`de:(B->bool)frag`; `gf:B`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[curve_cover_kummer_function] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_cover_admissible (v:A->bool) ((fb:C ring),(s:A->C))
      ((dom1:(B->bool)->bool),pm1) (dom2,pm2) (frag_sub de ez)`
  (LABEL_TAC "ads") THENL
   [REWRITE_TAC[curve_cover_admissible] THEN
    USE_THEN "rs1" SUBST1_TAC THEN USE_THEN "rs2" SUBST1_TAC THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `d0:(B->bool)frag`;
    `frag_sub de ez:(B->bool)frag`] CURVE_PIC0_COSET_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "cov" (MATCH_MP_TAC o
        MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cov" (fun cov -> USE_THEN "ads" (fun a ->
        ACCEPT_TAC(MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ cov a))))];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "cov" (MATCH_MP_TAC o
      MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv l (f:B)` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fl" (fun fl -> USE_THEN "fc" (fun fc ->
      REWRITE_TAC[MATCH_MP FIELD_INV_EQ_0 (CONJ fl fc)])) THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pl") THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_ORD_INV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pl" (fun pl -> USE_THEN "o2" (fun o2 ->
      SUBST1_TAC(MATCH_MP o2 pl))) THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE ARTIN-SCHREIER DATUM OF A KUMMER FUNCTION with the property           *)
(* curve_cover_kummer_residues: eps = (gf - 1) / lam^p is integral on both   *)
(* charts (CURVE_COVER_KUMMER_INTEGRAL), its residues are h_i^p - h_i, and   *)
(* the jumps of (h1,h2) at the nodes are natural numbers js e < p            *)
(* (CURVE_COVER_KUMMER_ARTIN_SCHREIER).                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_KUMMER_DATUM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !u1 u2 ez R p de gf lam.
           curve_cover_kummer_function (k,l) h v (fb,s) (w1,r1)
             (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
             (u1,u2) ez R p (de,gf) /\
           ring_char fb = p /\
           lam IN ring_carrier k /\ ~(lam = ring_0 k) /\ abv lam < &1 /\
           abv lam pow (p - 1) = abv(ring_of_num k p) /\
           curve_cover_kummer_residues (k,l) h abv fb (w1,r1) (w2,r2) p
             lam gf
           ==> ?eps h1 h2 js.
                 curve_cover_artin_schreier_datum (k,l) h v (fb,s) (w1,r1)
                   (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) (m,adom,xs)
                   (u1,u2) ez R p lam (de,gf,eps,h1,h2) /\
                 eps = ring_div l (ring_sub l gf (ring_1 l))
                                  (h(ring_pow k lam p)) /\
                 (!e. e < m
                      ==> js e < p /\
                          ring_sub fb
                           (curve_eval
                             (subfield_generated fb (IMAGE s v),fb) I
                             (xs e) h1)
                           (curve_eval
                             (subfield_generated fb (IMAGE s v),fb) I
                             (xt e) h2) =
                          ring_of_num fb (js e))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "kf chr lk l0 l1 lp kr" THEN WILD_COVER_TAC THEN
  USE_THEN "kf" (fun th -> LABEL_TAC "pp"
    (el 7 (CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th)))) THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN `ring_of_num fb p = ring_0 (fb:C ring)` (LABEL_TAC "chp") THENL
   [USE_THEN "chr" (SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_OF_NUM_CHAR];
    ALL_TAC] THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `lam:A`] o
    MATCH_MP CURVE_COVER_KUMMER_INTEGRAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:B` (CONJUNCTS_THEN2 (LABEL_TAC "ew1")
   (CONJUNCTS_THEN2 (LABEL_TAC "ew2") (LABEL_TAC "ge")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `lam:A`; `p:num`]
    ABSOLUTE_VALUE_POW_NONUNIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  INTRO_TAC "qk qv q0 qi aq" THEN
  USE_THEN "fe" (fun th -> LABEL_TAC "hz" (CONJUNCT2(GEN_REWRITE_RULE I
    [RING_MONOMORPHISM_ALT_EQ]
    (MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM th)))) THEN
  SUBGOAL_THEN
   `(h:A->B) (ring_pow k lam p) IN ring_carrier l /\
    ~(h (ring_pow k lam p) = ring_0 l) /\ (eps:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "qk" (fun qk -> USE_THEN "hz" (fun hz ->
        REWRITE_TAC[MATCH_MP hz qk])) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rp1" (fun rp -> MATCH_MP_TAC
       (el 0 (CONJUNCTS(MATCH_MP REGULAR_PROLONGATION_HOM_FACTS rp)))) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `(h:A->B) (ring_pow k lam p)`; `eps:B`; `gf:B`]
   FIELD_ONE_ADD_MUL_DIV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ed" o CONJUNCT1) THEN
  USE_THEN "kr" (MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_cover_kummer_residues]) THEN
  USE_THEN "ed" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:C` (X_CHOOSE_THEN `h2:C` MP_TAC)) THEN
  INTRO_TAC "hc1 hc2 f1 f2" THEN
  USE_THEN "cov" (MP_TAC o SPECL
   [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
    `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `lam:A`; `eps:B`;
    `h1:C`; `h2:C`] o MATCH_MP CURVE_COVER_KUMMER_ARTIN_SCHREIER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `js:num->num` (LABEL_TAC "jj") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o last o CONJUNCTS) THEN
  MAP_EVERY EXISTS_TAC [`eps:B`; `h1:C`; `h2:C`; `js:num->num`] THEN
  REWRITE_TAC[curve_cover_artin_schreier_datum] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Two sections de, de' whose difference is the divisor of a function give   *)
(* the same class de - ez = de' - ez in Pic0.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_SECTION_CLASS_EQ = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt)
     ==> !ez de de' f.
           curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
             (frag_sub de ez) /\
           curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
             (frag_sub de' ez) /\
           f IN ring_carrier l /\ ~(f = ring_0 l) /\
           (!P. curve_place (k,l) h P
                ==> curve_ord l P f = dest_frag de' P - dest_frag de P)
           ==> right_coset
                 (free_abelian_group {P | curve_place (k,l) h P})
                 (curve_principal_divisors (k,l) h INTER
                  {c | curve_divisor_degree (k,l) h c = &0})
                 (frag_sub de ez) =
               right_coset
                 (free_abelian_group {P | curve_place (k,l) h P})
                 (curve_principal_divisors (k,l) h INTER
                  {c | curve_divisor_degree (k,l) h c = &0})
                 (frag_sub de' ez)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "cov") THEN REPEAT GEN_TAC THEN
  INTRO_TAC "a1 a2 fc f0 fo" THEN WILD_COVER_TAC THEN
  MAP_EVERY (fun (a,b) -> USE_THEN a (LABEL_TAC b o CONJUNCT1 o
    REWRITE_RULE[curve_cover_admissible])) ["a1","g1"; "a2","g2"] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_sub de ez:(B->bool)frag`;
    `frag_sub de' ez:(B->bool)frag`] CURVE_PIC0_COSET_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cov" (MATCH_MP_TAC o
        MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cov" (MATCH_MP_TAC o
        MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cov" (fun cov -> USE_THEN "a1" (fun a ->
        ACCEPT_TAC(MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ cov a))));
      USE_THEN "cov" (fun cov -> USE_THEN "a2" (fun a ->
        ACCEPT_TAC(MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ cov a))))];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
   [USE_THEN "cov" (MATCH_MP_TAC o
      MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS) THEN
    MATCH_MP_TAC CURVE_COVER_GOOD_DIVISOR_SUB THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv l (f:B)` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fl" (fun fl -> USE_THEN "fc" (fun fc ->
      REWRITE_TAC[MATCH_MP FIELD_INV_EQ_0 (CONJ fl fc)])) THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `P:B->bool` THEN DISCH_THEN(LABEL_TAC "pl") THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
      CURVE_ORD_INV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pl" (fun pl -> USE_THEN "fo" (fun o2 ->
      SUBST1_TAC(MATCH_MP o2 pl))) THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THEOREM W. Let p be a prime with |p| < 1 and zeta a primitive p-th root   *)
(* of unity in k, lam = zeta - 1. Let xset be a set of good classes x of     *)
(* Pic0 with x^p = 1 and trivial specialization, such that every Kummer      *)
(* function of x (residue 1 on both charts) has the property                 *)
(* curve_cover_kummer_residues. Then xset is finite with at most p^(m - 1)   *)
(* elements, m the number of nodes: every x has a Kummer function gf with    *)
(* (gf - 1) / lam^p integral on both charts and of residues h_i^p - h_i,     *)
(* the jumps psi x e of (h1,h2) at the nodes are natural numbers, and the    *)
(* jump vectors modulo p and modulo constant vectors separate the classes.   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_WILD_COUNT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) v abv pv (fb:C ring) s
   w1 r1 dom1 nodes1 pm1 w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt
   p zeta (xset:((B->bool)frag->bool)->bool).
    curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
      (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
      (adom,t1,t2,q,wd) (xs,xt) /\
    ring_char k = 0 /\ prime p /\ ~(p = 2) /\
    ~(ring_inv k (ring_of_num k p) IN v) /\
    zeta IN ring_carrier k /\ ring_pow k zeta p = ring_1 k /\
    ~(zeta = ring_1 k) /\
    (!x. x IN xset
         ==> x IN group_carrier(curve_pic0 (k,l) h) /\
             group_pow (curve_pic0 (k,l) h) x p =
             group_id(curve_pic0 (k,l) h) /\
             curve_cover_good_class (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               x /\
             curve_cover_sp (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
               (curve_cover_nodes m (xs,xt)) x =
             group_id(curve_glued_pic0
                       (subfield_generated fb (IMAGE s v),fb) I
                       (curve_cover_nodes m (xs,xt))) /\
             (!d gf.
                 curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) d /\
                 x = right_coset
                       (free_abelian_group {P | curve_place (k,l) h P})
                       (curve_principal_divisors (k,l) h INTER
                        {c | curve_divisor_degree (k,l) h c = &0}) d /\
                 gf IN w1 /\ gf IN w2 /\
                 r1 gf = ring_1 fb /\ r2 gf = ring_1 fb /\
                 (!P. curve_place (k,l) h P
                      ==> curve_ord l P gf = &p * dest_frag d P)
                 ==> curve_cover_kummer_residues (k,l) h abv fb
                       (w1,r1) (w2,r2) p (ring_sub k zeta (ring_1 k)) gf))
    ==> FINITE xset /\ CARD xset <= p EXP (m - 1) /\
        ?psi:((B->bool)frag->bool)->num->num.
           (!x x'. x IN xset /\ x' IN xset /\
                   (?c. !e. e < m ==> (psi x e + c == psi x' e) (mod p))
                   ==> x = x') /\
           (!x. x IN xset
                ==> ?d gf h1 h2.
                      curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                        d /\
                      x = right_coset
                            (free_abelian_group {P | curve_place (k,l) h P})
                            (curve_principal_divisors (k,l) h INTER
                             {c | curve_divisor_degree (k,l) h c = &0}) d /\
                      gf IN w1 /\ gf IN w2 /\
                      r1 gf = ring_1 fb /\ r2 gf = ring_1 fb /\
                      (!P. curve_place (k,l) h P
                           ==> curve_ord l P gf = &p * dest_frag d P) /\
                      ring_div l (ring_sub l gf (ring_1 l))
                        (h(ring_pow k (ring_sub k zeta (ring_1 k)) p)) IN
                      w1 /\
                      ring_div l (ring_sub l gf (ring_1 l))
                        (h(ring_pow k (ring_sub k zeta (ring_1 k)) p)) IN
                      w2 /\
                      h1 IN ring_carrier fb /\ h2 IN ring_carrier fb /\
                      r1(ring_div l (ring_sub l gf (ring_1 l))
                           (h(ring_pow k (ring_sub k zeta (ring_1 k)) p))) =
                      ring_sub fb (ring_pow fb h1 p) h1 /\
                      r2(ring_div l (ring_sub l gf (ring_1 l))
                           (h(ring_pow k (ring_sub k zeta (ring_1 k)) p))) =
                      ring_sub fb (ring_pow fb h2 p) h2 /\
                      !e. e < m
                          ==> ring_sub fb
                               (curve_eval
                                 (subfield_generated fb (IMAGE s v),fb) I
                                 (xs e) h1)
                               (curve_eval
                                 (subfield_generated fb (IMAGE s v),fb) I
                                 (xt e) h2) =
                              ring_of_num fb (psi x e))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov ch0 pp p2 pin zk zp zn hx" THEN WILD_COVER_TAC THEN
  USE_THEN "pp" (LABEL_TAC "p0" o MATCH_MP PRIME_IMP_NZ) THEN
  USE_THEN "cov" (fun cov ->
    let th = SPEC `p:num` (MATCH_MP CURVE_COVER_RESIDUE_OF_NUM cov) in
    LABEL_TAC "pkv" (CONJUNCT1 th) THEN LABEL_TAC "spk" (CONJUNCT2 th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "pkv" (fun pv ->
    MP_TAC(MATCH_MP (el 3 (CONJUNCTS th)) pv))) THEN
  USE_THEN "pin" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "spk" SUBST1_TAC THEN DISCH_THEN(LABEL_TAC "chp") THEN
  SUBGOAL_THEN `ring_char (fb:C ring) = p` (LABEL_TAC "chr") THENL
   [MP_TAC(ISPECL [`fb:C ring`; `p:num`] RING_CHAR_DIVIDES_PRIME) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [DISJ2_TAC; ALL_TAC] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" (fun cov -> USE_THEN "pp" (fun pp ->
    USE_THEN "chr" (fun chr -> LABEL_TAC "ap"
     (EQ_MP (MATCH_MP CURVE_COVER_RESIDUE_CHAR (CONJ cov pp)) chr)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `abv:A->real`; `p:num`; `zeta:A`]
   ABSOLUTE_VALUE_ROOT_OF_UNITY_SUB_1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `lam:A = ring_sub k zeta (ring_1 k)` THEN
  INTRO_TAC "lk l0 l1 lp" THEN
  USE_THEN "cov" (MP_TAC o MATCH_MP CURVE_COVER_GENERAL_POSITION_DIVISOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `u1:(C->bool)->bool`
   (X_CHOOSE_THEN `u2:(C->bool)->bool`
   (X_CHOOSE_THEN `lf1:(C->bool)->(B->bool)`
   (X_CHOOSE_THEN `lf2:(C->bool)->(B->bool)`
   (X_CHOOSE_THEN `ez:(B->bool)frag` MP_TAC))))) THEN
  INTRO_TAC "gpos lft1 lft2 ezd gz ze zi1 zi2 z1 z2 dz" THEN
  SUBGOAL_THEN
   `curve_chart_section
      ((dom1:(B->bool)->bool),(pm1:(B->bool)->(C->bool))) u1 ez /\
    curve_chart_section
      ((dom2:(B->bool)->bool),(pm2:(B->bool)->(C->bool))) u2 ez`
  (CONJUNCTS_THEN2 (LABEL_TAC "sz1") (LABEL_TAC "sz2")) THENL
   [REWRITE_TAC[curve_chart_section] THEN
    USE_THEN "ze" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "cov" (fun th -> LABEL_TAC "ack"
    (el 1 (CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)))) THEN
  USE_THEN "cov" (fun cov -> USE_THEN "m0" (fun m0 ->
    let th = MATCH_MP (MATCH_MP CURVE_TWO_COMPONENT_COVERING_ANNULI cov) m0 in
    LABEL_TAC "an0" (CONJUNCT1 th) THEN
    LABEL_TAC "q00" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`;
    `(adom:num->(B->bool)->bool) 0`; `(t1:num->B) 0`; `(q:num->A) 0`]
   CURVE_ANNULUS_TWO_DEPTHS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:B->bool` (X_CHOOSE_THEN `R':B->bool`
   (LABEL_TAC "ra" o CONJUNCT1))) THEN
  SUBGOAL_THEN
   `!x. x IN (xset:((B->bool)frag->bool)->bool)
        ==> ?de gf eps h1 h2 js.
              curve_cover_artin_schreier_datum (k,l) (h:A->B) v
                ((fb:C ring),s) (w1,r1) (dom1,nodes1,pm1) (w2,r2)
                (dom2,nodes2,pm2) (m,adom,xs) (u1,u2) ez R p lam
                (de,gf,eps,h1,h2) /\
              curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2)
                (frag_sub de ez) /\
              x = right_coset
                    (free_abelian_group {P | curve_place (k,l) h P})
                    (curve_principal_divisors (k,l) h INTER
                     {c | curve_divisor_degree (k,l) h c = &0})
                    (frag_sub de ez) /\
              eps = ring_div l (ring_sub l gf (ring_1 l))
                               (h(ring_pow k lam p)) /\
              (!e. e < m
                   ==> js e < p /\
                       ring_sub fb
                        (curve_eval
                          (subfield_generated fb (IMAGE s v),fb) I
                          (xs e) h1)
                        (curve_eval
                          (subfield_generated fb (IMAGE s v),fb) I
                          (xt e) h2) =
                       ring_of_num fb (js e))`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_TAC THEN
    USE_THEN "hx" (fun hx -> FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP hx th))) THEN
    INTRO_TAC "xc xp xg xsp hr" THEN
    USE_THEN "cov" (MP_TAC o SPECL
     [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
      `R:B->bool`; `p:num`; `x:(B->bool)frag->bool`] o
      MATCH_MP CURVE_COVER_KUMMER_FUNCTION_EXISTS) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `de:(B->bool)frag` (X_CHOOSE_THEN `gf:B`
     (CONJUNCTS_THEN2 (LABEL_TAC "kf") (CONJUNCTS_THEN2 (LABEL_TAC "ads")
       (LABEL_TAC "xe"))))) THEN
    USE_THEN "hr" (MP_TAC o
      SPECL [`frag_sub de ez:(B->bool)frag`; `gf:B`]) THEN
    ANTS_TAC THENL
     [USE_THEN "kf" (fun th ->
        let ths = CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th) in
        MAP_EVERY (fun i -> ASSUME_TAC(el i ths)) [8; 9; 10; 11] THEN
        LABEL_TAC "og" (el 12 ths)) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[DEST_FRAG_SUB] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(LABEL_TAC "kr")] THEN
    USE_THEN "cov" (MP_TAC o SPECL
     [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
      `R:B->bool`; `p:num`; `de:(B->bool)frag`; `gf:B`; `lam:A`] o
      MATCH_MP CURVE_COVER_KUMMER_DATUM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `eps:B` (X_CHOOSE_THEN `h1:C`
     (X_CHOOSE_THEN `h2:C` (X_CHOOSE_THEN `js:num->num`
       STRIP_ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC
     [`de:(B->bool)frag`; `gf:B`; `eps:B`; `h1:C`; `h2:C`;
      `js:num->num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dex:((B->bool)frag->bool)->(B->bool)frag`
   (X_CHOOSE_THEN `gfx:((B->bool)frag->bool)->B`
   (X_CHOOSE_THEN `epx:((B->bool)frag->bool)->B`
   (X_CHOOSE_THEN `hax:((B->bool)frag->bool)->C`
   (X_CHOOSE_THEN `hbx:((B->bool)frag->bool)->C`
   (X_CHOOSE_THEN `jsx:((B->bool)frag->bool)->num->num`
     (LABEL_TAC "dat"))))))) THEN
  SUBGOAL_THEN
   `!x x'. x IN (xset:((B->bool)frag->bool)->bool) /\ x' IN xset /\
           (?c. !e. e < m
                    ==> ((jsx:((B->bool)frag->bool)->num->num) x e + c ==
                         jsx x' e) (mod p))
           ==> x = x'`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC
     [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xi") (CONJUNCTS_THEN2
     (LABEL_TAC "yi") (X_CHOOSE_THEN `c:num` (LABEL_TAC "cg")))) THEN
    USE_THEN "dat" (fun dat -> USE_THEN "xi" (fun xi ->
      MP_TAC(MATCH_MP dat xi))) THEN
    INTRO_TAC "dx ax ex px jx" THEN
    USE_THEN "dat" (fun dat -> USE_THEN "yi" (fun yi ->
      MP_TAC(MATCH_MP dat yi))) THEN
    INTRO_TAC "dy ay ey py jy" THEN
    USE_THEN "cov" (MP_TAC o SPECL
     [`u1:(C->bool)->bool`; `u2:(C->bool)->bool`; `ez:(B->bool)frag`;
      `R:B->bool`; `p:num`; `lam:A`;
      `(dex:((B->bool)frag->bool)->(B->bool)frag) x`;
      `(gfx:((B->bool)frag->bool)->B) x`;
      `(epx:((B->bool)frag->bool)->B) x`;
      `(hax:((B->bool)frag->bool)->C) x`;
      `(hbx:((B->bool)frag->bool)->C) x`;
      `(dex:((B->bool)frag->bool)->(B->bool)frag) y`;
      `(gfx:((B->bool)frag->bool)->B) y`;
      `(epx:((B->bool)frag->bool)->B) y`;
      `(hax:((B->bool)frag->bool)->C) y`;
      `(hbx:((B->bool)frag->bool)->C) y`;
      `ring_of_num fb c:C`] o
      MATCH_MP CURVE_COVER_KUMMER_INJECTIVE) THEN
    ANTS_TAC THENL
     [REPLICATE_TAC 8 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "cov" (fun cov ->
          let th = SPEC `c:num` (MATCH_MP CURVE_COVER_RESIDUE_OF_NUM cov) in
          REWRITE_TAC[GSYM(CONJUNCT2 th)] THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN ACCEPT_TAC(CONJUNCT1 th));
        MATCH_MP_TAC RING_OF_NUM_POW_PRIME THEN
        CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `e:num` THEN DISCH_THEN(LABEL_TAC "em") THEN
        USE_THEN "em" (fun em -> USE_THEN "jx" (fun j ->
          SUBST1_TAC(CONJUNCT2(MATCH_MP j em)))) THEN
        USE_THEN "em" (fun em -> USE_THEN "jy" (fun j ->
          SUBST1_TAC(CONJUNCT2(MATCH_MP j em)))) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_ADD; RING_OF_NUM_EQ] THEN
        USE_THEN "chr" SUBST1_TAC THEN
        USE_THEN "em" (fun em -> USE_THEN "cg" (fun cg ->
          MP_TAC(MATCH_MP cg em))) THEN
        CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "ex" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    USE_THEN "ey" (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
    USE_THEN "cov" (MATCH_MP_TAC o
      MATCH_MP CURVE_COVER_SECTION_CLASS_EQ) THEN
    EXISTS_TAC `f:B` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`xset:((B->bool)frag->bool)->bool`;
    `jsx:((B->bool)frag->bool)->num->num`; `p:num`; `m:num`]
   CARD_INJECTIVE_MODULO_CONSTANTS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  EXISTS_TAC `jsx:((B->bool)frag->bool)->num->num` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_TAC THEN
  USE_THEN "dat" (fun dat -> FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP dat th))) THEN
  INTRO_TAC "dx ax ex px jx" THEN
  MAP_EVERY EXISTS_TAC
   [`frag_sub ((dex:((B->bool)frag->bool)->(B->bool)frag) x) ez`;
    `(gfx:((B->bool)frag->bool)->B) x`;
    `(hax:((B->bool)frag->bool)->C) x`;
    `(hbx:((B->bool)frag->bool)->C) x`] THEN
  USE_THEN "dx" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_artin_schreier_datum] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["kf",0; "ew1",1; "ew2",2; "hc1",4; "hc2",5; "f1",6; "f2",7]) THEN
  USE_THEN "kf" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[curve_cover_kummer_function] th) in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i ths))
     ["gw1",8; "gw2",9; "rg1",10; "rg2",11; "og",12]) THEN
  USE_THEN "px" (fun th -> REWRITE_TAC[SYM th]) THEN
  REWRITE_TAC[DEST_FRAG_SUB] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  USE_THEN "jx" (fun j -> FIRST_ASSUM(fun th ->
    ACCEPT_TAC(CONJUNCT2(MATCH_MP j th)))));;

(* ------------------------------------------------------------------------- *)
(* The interface and the flag as before this file.                           *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_cover_wild_saved_interface;;
type_invention_error := mg_cover_wild_saved_tie;;
