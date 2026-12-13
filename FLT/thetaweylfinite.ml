(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the concrete *)
(* theta kernel datum, part 7: on the families of local Schwartz functions   *)
(* the Weyl element is, up to a constant, a Fourier transform on the finite  *)
(* adeles of the quadratic extension m.                                      *)
(*                                                                           *)
(* Setting (FLT/thetakernel.ml): k and m number fields on one type, m        *)
(* of degree 2 over k (the inclusion is I); P a nonzero prime of the         *)
(* integers of k; theta_weil_local (k,m) P the datum of FLT/                 *)
(* weildatum.ml at P (the completion of k, the completion fibre of m, the    *)
(* standard local character psi_P, the self-dual measure mu_P), B_P =        *)
(* weil_polar of it, the polar form of the local norm form; a family fam     *)
(* gives a function fam P on the fibre at P, in the local Schwartz space,    *)
(* and equal to the indicator of the integers at almost all P. For a finite  *)
(* adele y of m, y_P = semilocal_idele (k,m) I P (0,y) is its component in   *)
(* the fibre at P.                                                           *)
(*                                                                           *)
(* The statement:                                                            *)
(* THETA_WEIL_FAM_WEYL_TRANSFORM                                             *)
(*     For a Haar measure nu of the finite adeles of m there is c, not 0,    *)
(*     such that for every (par,fam) in theta_weil_space (k,m) and every     *)
(*     adele x of m: the function y |-> theta_weil_fam_ev (k,m) fam (0,y) *  *)
(*     psi(0,B(x,(0,y))) is integrable for nu, and                           *)
(*       theta_weil_fam_ev (k,m) (theta_weil_fam_act (k,m) (WEYL,1) fam) x   *)
(*         = c * its integral,                                               *)
(*     psi = standard_adelic_character k, B(x,y) = the finite part of        *)
(*     Nm(x + y) - Nm x - Nm y for Nm = idelic_norm (k,m) I, WEYL = [0 1;    *)
(*     -1 0] over the adeles of k.                                           *)
(*                                                                           *)
(* The route. Write EV fam y for the value of the family at (0,y), CHI x y   *)
(* for psi(0,B(x,(0,y))) and TW fam x for the product over P of the local    *)
(* Weyl transforms weil_w (fam P) at the components x_P.                     *)
(*  a. The left side is TW fam x (TWFN_FAM_WEYL): the component of (WEYL,1)  *)
(*     at P is the local Weyl matrix and 1 (THETA_WEIL_COMPONENTS_FINITE of  *)
(*     thetaplaces.ml), and the local pair (w,1) acts by weil_w              *)
(*     (WEIL_PAIR_MUL, WEIL_REP_MUL of weilrep.ml).                          *)
(*  b. The character: the component of B(x,(0,y)) at P is B_P(x_P,y_P)       *)
(*     (TWFN_POLAR_COMPONENT), so CHI x y is the product over P of           *)
(*     psi_P(B_P(x_P,y_P)) (TWFN_CHI_PRODUCT, from the product formula       *)
(*     TWFN_STANDARD_CHARACTER_FINITE_PRODUCT for the finite part of the     *)
(*     standard character); CHI x is additive and continuous (TWFN_CHI_ADD,  *)
(*     TWFN_CHI_CONTINUOUS).                                                 *)
(*  c. Families of coset indicators: fam P the indicator of a P + ball (j P) *)
(*     with a P = 0, j P = 0 at almost all P. EV fam is the indicator of the *)
(*     set C of the y with y_P in a P + ball (j P) for all P (TWFN_COSET_    *)
(*     FAMILY_EV); C is open and compact (THETA_WEIL_FAM_SCHWARTZ_BRUHAT of  *)
(*     thetabounds.ml: TWFN_COSET_FAMILY_OPEN_COMPACT) and C = e + L for an  *)
(*     adele e                                                               *)
(*     with the components a P and the subgroup L of the y with y_P in ball  *)
(*     (j P) (TWFN_COSET_FAMILY_TRANSLATE). The integral of CHI x over e + L *)
(*     is CHI x e * nu(L) if CHI x is trivial on L, else 0 (TWFN_CHARACTER_  *)
(*     COSET_INTEGRAL), and CHI x is trivial on L iff x_P is in the dual of  *)
(*     ball (j P) for all P (TWFN_CHARACTER_TRIVIAL_DUAL). The Weyl side is  *)
(*     the product of the gamma_P mu_P(ball (j P)) psi_P(B_P(x_P,a P)) on    *)
(*     these x and 0 off them (WEIL_COSET_TRANSFORM of weilfourier.ml). So   *)
(*     the two sides are proportional with the constant G(j) / nu(L(j)),     *)
(*     G(j) the product of the gamma_P mu_P(ball (j P)) (TWFN_COSET_FAMILY). *)
(*  d. The constant does not depend on j (TWFN_CONSTANT): no index and no    *)
(*     modulus is computed. If j <= j' differ at one prime P0, the indicator *)
(*     of ball (j P0) is the sum of the indicators of the cosets of ball     *)
(*     (j' P0) in it (TWFN_COSET_SPLIT, from WEIL_INTEGRAL_COSETS of         *)
(*     weilfourier.ml);                                                      *)
(*     the property "TW = c * the integral" passes to finite linear          *)
(*     combinations in one component (TWFN_LINEAR_STEP: weil_w is linear,    *)
(*     WEIL_SCHWARTZ_OPERATORS of weilfourier.ml); so the indicators of the  *)
(*     balls j                                                               *)
(*     satisfy it with the constant of j and with that of j', and at x = 0   *)
(*     the integral is nu(L(j)) > 0 (TWFN_COSET_FAMILY_ORIGIN).              *)
(*  e. The reduction (TWFN_REDUCTION): induction on a finite set of primes   *)
(*     outside which fam P is a coset indicator; WEIL_SCHWARTZ_SPAN of       *)
(*     weilfourier.ml                                                        *)
(*     at one prime of the set and TWFN_LINEAR_STEP. The constant is c =     *)
(*     G(0) / nu(L(0)), L(0) the integral finite adeles.                     *)
(*                                                                           *)
(* General lemmas (first section; they do not mention the theta notions):    *)
(*     TWFN_CPRODUCT_FINITE_SUPPORT_SPLIT, _ZERO, _MUL: products over a set  *)
(*     on which finitely many factors differ from 1 (the first two from      *)
(*     theorems of Multivariate/complex_algebra.ml); TWFN_MEASURE_           *)
(*     INTEGRABLE_BOUNDED_SUPPORT;                                           *)
(*     TWFN_CHARACTER_COSET_INTEGRAL: the integral of a continuous additive  *)
(*     character of absolute value 1 over a coset of a compact subgroup, for *)
(*     a Haar measure of the additive group of a ring; TWFN_HAAR_MEASURE_    *)
(*     CARRIER, TWFN_CONTINUOUS_MAP_COMPOSE_LAMBDA, TWFN_VSUM_COMPLEX_MUL3,  *)
(*     TWFN_IDELIC_NORM_CARRIER; the finite part of the standard character:  *)
(*     TWFN_STANDARD_CHARACTER_FINITE_PART (additive, of absolute value 1,   *)
(*     continuous), TWFN_FINITE_ADELE_SINGLE (at an adele with one nonzero   *)
(*     component it is the standard local character), TWFN_STANDARD_         *)
(*     CHARACTER_FINITE_SUPPORT, TWFN_STANDARD_CHARACTER_                    *)
(*     FINITE_PRODUCT (the product formula); TWFN_FINITE_ADELE_COMPONENT,    *)
(*     _EQ, _SUB_COMPONENT; TWFN_FINITE_ADELE_FROM_FIBRES: a finite adele of *)
(*     m with given components in the completion fibres at the primes of k.  *)
(*                                                                           *)
(* Ingredients of the tree: iterate and cproduct (iterate.ml, Multivariate/  *)
(* complex_algebra.ml); measures and integrals (FLT/measurespace.ml,         *)
(* measureintegral.ml, haarmeasure.ml); finite adeles and their topology     *)
(* (FLT/adeles.ml, adeles_topology.ml); the standard character               *)
(* (FLT/adelicfourier.ml: ADELIC_ADDITIVE_CHARACTER_STANDARD,                *)
(* STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL); the idelic norm and the     *)
(* primes above a prime (FLT/adele_basechange.ml: CONTINUOUS_MAP_            *)
(* IDELIC_NORM, NUMBER_FIELD_PRIMES_ABOVE, NUMBER_FIELD_PRIME_IDEAL_         *)
(* CONTRACTION); the fibres (FLT/semilocal_ideles.ml).                       *)
(*                                                                           *)
(* ML helpers: twfn_spec_tac (an instance of a labelled assumption),         *)
(* twfn_at_prime (a theorem about a datum of weildatum.ml at the datum of    *)
(* the fibre at P), twfn_label_tac (labels for the conjuncts of the          *)
(* hypothesis).                                                              *)
(*                                                                           *)
(* The main theorems of FLT/thetaplaces.ml, thetabounds.ml,                  *)
(* weillattice.ml, weilfourier.ml, weilconst.ml and weilrep.ml are used, and *)
(* three lemmas: WLAT_BALL_IN_CARRIER of weillattice.ml,                     *)
(* WFOU_MEASURE_INTEGRAL_TRANSLATE of weilfourier.ml and                     *)
(* TINF_STANDARD_CHARACTER_INTEGRAL of thetainfinite.ml (which               *)
(* thetabounds.ml loads).                                                    *)
(* Loading: the eight needs lines below in this order (thetasum.ml, which    *)
(* thetabounds.ml needs, comes first); the file sets its numeral             *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetasum.ml comes       *)
(* first (100/fourier.ml in its chain loads only early).                     *)
(* ------------------------------------------------------------------------- *)

let thetaweylfinite_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilconst.ml";;
type_invention_error := false;;
needs "FLT/weilrep.ml";;
type_invention_error := false;;
needs "FLT/thetaplaces.ml";;
type_invention_error := false;;
needs "FLT/thetabounds.ml";;
type_invention_error := thetaweylfinite_saved_tie;;

let thetaweylfinite_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The instance at tms of the labelled assumption lbl (an implication after  *)
(* its quantifiers), its antecedent discharged from the assumptions: the     *)
(* goal becomes consequent ==> goal.                                         *)
(* ------------------------------------------------------------------------- *)

let twfn_spec_tac lbl tms : tactic =
  USE_THEN lbl (fun th -> MP_TAC(SPECL tms th)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* General lemmas, 1: products over a set on which only finitely many        *)
(* factors differ from 1 (iterate takes the product over the support).       *)
(* ------------------------------------------------------------------------- *)

let TWFN_CPRODUCT_FINITE_SUPPORT_SPLIT = prove
 (`!(s:K->bool) (f:K->complex) a.
        a IN s /\ FINITE {x | x IN s /\ ~(f x = Cx(&1))}
        ==> cproduct s f = f a * cproduct (s DELETE a) f`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CPRODUCT_DELETE_GEN THEN ASM_REWRITE_TAC[]);;

let TWFN_CPRODUCT_FINITE_SUPPORT_ZERO = prove
 (`!(s:K->bool) (f:K->complex) a.
        a IN s /\ FINITE {x | x IN s /\ ~(f x = Cx(&1))} /\ f a = Cx(&0)
        ==> cproduct s f = Cx(&0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_EQ_0_GEN] THEN
  EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[]);;

let TWFN_CPRODUCT_FINITE_SUPPORT_MUL = prove
 (`!(s:K->bool) (f:K->complex) g.
        FINITE {x | x IN s /\ ~(f x = Cx(&1))} /\
        FINITE {x | x IN s /\ ~(g x = Cx(&1))}
        ==> FINITE {x | x IN s /\ ~(f x * g x = Cx(&1))} /\
            cproduct s (\x. f x * g x) = cproduct s f * cproduct s g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?u. FINITE(u:K->bool) /\ u SUBSET s /\
        (!x. x IN s /\ ~(x IN u)
             ==> (f:K->complex) x = Cx(&1) /\ (g:K->complex) x = Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `{x:K | x IN s /\ ~((f:K->complex) x = Cx(&1))} UNION
                {x | x IN s /\ ~((g:K->complex) x = Cx(&1))}` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `u:K->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:K` THEN
    ASM_CASES_TAC `(x:K) IN u` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:K) IN s` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct s (\x. (f:K->complex) x * g x) = cproduct u (\x. f x * g x) /\
    cproduct s f = cproduct u f /\ cproduct s g = cproduct u g`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC CPRODUCT_SUPERSET THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    ASM_SIMP_TAC[CPRODUCT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas, 2: a bounded measurable function that vanishes off a set  *)
(* of finite measure is integrable; the integral of a continuous additive    *)
(* character over a coset of a compact subgroup, for a Haar measure of the   *)
(* additive group of a ring.                                                 *)
(* ------------------------------------------------------------------------- *)

let TWFN_MEASURE_INTEGRABLE_BOUNDED_SUPPORT = prove
 (`!(m:A measure_space) (f:A->complex) s b.
        measure_measurable m f /\ s IN measure_finite m /\
        (!x. x IN measure_carrier m /\ x IN s ==> norm(f x) <= b) /\
        (!x. x IN measure_carrier m /\ ~(x IN s) ==> f x = Cx(&0))
        ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x:A. (f:A->complex) x$i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN X_GEN_TAC `t:real` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `t:real`] o
      GEN_REWRITE_RULE I [MEASURE_MEASURABLE_COMPONENTWISE]) THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. abs((f:A->complex) x$i)`;
                 `\x:A. if x IN s then abs b else &0`]
        MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_REAL_ABS THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_INDICATOR_CONST];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POS] THEN
    COND_CASES_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((f:A->complex) x)` THEN
      REWRITE_TAC[COMPONENT_LE_NORM] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `b:real` THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT; REAL_ABS_NUM;
                   REAL_LE_REFL]]]);;

let TWFN_CHARACTER_COSET_INTEGRAL = prove
 (`!(r:A ring) top (m:A measure_space) (chi:A->complex) L a.
        haar_measure (ring_additive_group r) top m /\
        L subgroup_of ring_additive_group r /\ compact_in top L /\
        a IN ring_carrier r /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> chi(ring_add r x y) = chi x * chi y) /\
        (!x. x IN ring_carrier r ==> norm(chi x) = &1) /\
        continuous_map (top,euclidean) chi
        ==> measure_integrable m
              (\y. if y IN IMAGE (ring_add r a) L then chi y else Cx(&0)) /\
            measure_integral m
              (\y. if y IN IMAGE (ring_add r a) L then chi y else Cx(&0)) =
            chi a * (if !z. z IN L ==> chi z = Cx(&1)
                     then Cx(measure_value m L) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN
   `topspace top = ring_carrier (r:A ring) /\
    measure_carrier (m:A measure_space) = ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [topological_group]) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [left_invariant_measure]) THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN L ==> x IN ring_carrier r) /\ ring_0 r IN L /\
    (!x. x IN L ==> ring_neg r x IN L) /\
    (!x y. x IN L /\ y IN L ==> ring_add r x y IN L)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(L:A->bool) subgroup_of ring_additive_group r` THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b (h:A->complex).
        b IN ring_carrier r
        ==> (measure_integrable m (\x. h(ring_add r b x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(ring_add r b x)) =
            measure_integral m h`
  (LABEL_TAC "tr") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_additive_group (r:A ring)`; `m:A measure_space`;
                   `b:A`; `h:A->complex`]
           WFOU_MEASURE_INTEGRAL_TRANSLATE) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(L:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `g = \y:A. if y IN L then (chi:A->complex) y else Cx(&0)` THEN
  SUBGOAL_THEN `measure_integrable m (g:A->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC TWFN_MEASURE_INTEGRABLE_BOUNDED_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`L:A->bool`; `&1`] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE; DIMINDEX_2] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `t:real`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `L:A->bool`;
                     `\z:A. (chi:A->complex) z$i`]
             MEASURE_MEASURABLE_BOREL_CASES) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
          MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
          X_GEN_TAC `u:real` THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
          SUBGOAL_THEN
           `{z:A | z IN ring_carrier r /\ u < (chi:A->complex) z$i} =
            {z | z IN topspace top /\ chi z IN {w:complex | w$i > u}}`
          SUBST1_TAC THENL
           [ASM_REWRITE_TAC[IN_ELIM_THM; real_gt]; ALL_TAC] THEN
          MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
          EXISTS_TAC `euclidean:complex topology` THEN
          ASM_REWRITE_TAC[GSYM OPEN_IN; OPEN_HALFSPACE_COMPONENT_GT]];
        REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
        DISCH_THEN(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
        COND_CASES_TAC THEN
        ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VEC_COMPONENT]];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral m (g:A->complex) =
    if !z. z IN L ==> (chi:A->complex) z = Cx(&1)
    then Cx(measure_value m L) else Cx(&0)`
  ASSUME_TAC THENL
   [COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `(g:A->complex) = \x. if x IN L then Cx(&1) else vec 0`
      SUBST1_TAC THENL
       [EXPAND_TAC "g" THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_VEC_0];
        ASM_SIMP_TAC[MEASURE_INTEGRAL_INDICATOR_CONST; COMPLEX_CMUL;
                     COMPLEX_MUL_RID]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(z0:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_integral m (g:A->complex) =
      (chi:A->complex) z0 * measure_integral m g`
    MP_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC `~((chi:A->complex) z0 = Cx(&1))` THEN
      CONV_TAC COMPLEX_RING] THEN
    SUBGOAL_THEN
     `!x:A. x IN ring_carrier r
            ==> (g:A->complex)(ring_add r z0 x) = chi z0 * g x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_add r z0 x IN L <=> (x:A) IN L` SUBST1_TAC THENL
       [EQ_TAC THEN DISCH_TAC THENL
         [SUBGOAL_THEN
           `x:A = ring_add r (ring_neg r z0) (ring_add r z0 x)`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[RING_ADD_ASSOC; RING_NEG; RING_ADD_LNEG;
                         RING_ADD_LZERO];
            ASM_SIMP_TAC[]];
          ASM_SIMP_TAC[]];
        COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "tr" (MP_TAC o SPECL [`z0:A`; `g:A->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM(CONJUNCT2 th)]) THEN
    MP_TAC(ISPECL [`m:A measure_space`;
                   `\x:A. (g:A->complex)(ring_add r z0 x)`;
                   `\x:A. (chi:A->complex) z0 * g x`]
           MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL];
    ALL_TAC] THEN
  ABBREV_TAC
   `ff = \y:A. if y IN IMAGE (ring_add r a) L
               then (chi:A->complex) y else Cx(&0)` THEN
  SUBGOAL_THEN
   `(measure_integrable m (\x:A. (ff:A->complex)(ring_add r a x)) <=>
     measure_integrable m (\x. (chi:A->complex) a * g x)) /\
    measure_integral m (\x. ff(ring_add r a x)) =
    measure_integral m (\x. chi a * g x)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXPAND_TAC "ff" THEN EXPAND_TAC "g" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_add r a x IN IMAGE (ring_add r a) L <=> (x:A) IN L`
    SUBST1_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `x:A = z` (fun th -> ASM_REWRITE_TAC[th]) THEN
        MP_TAC(ISPECL [`r:A ring`; `a:A`; `x:A`; `z:A`]
          RING_ADD_LCANCEL) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_SMT_TAC[]];
        DISCH_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->complex`;
                 `(chi:A->complex) a`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "tr" (MP_TAC o SPECL [`a:A`; `ff:A->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas, small: carriers of a Haar measure of the additive group   *)
(* of a ring, composition of continuous maps without "o", a finite sum       *)
(* times a constant, the idelic norm of an adele is an adele.                *)
(* ------------------------------------------------------------------------- *)

let TWFN_HAAR_MEASURE_CARRIER = prove
 (`!(r:A ring) top m.
        haar_measure (ring_additive_group r) top m
        ==> measure_carrier m = ring_carrier r /\
            topspace top = ring_carrier r`,
  REWRITE_TAC[haar_measure; left_invariant_measure; topological_group;
              RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[]);;

let TWFN_CONTINUOUS_MAP_COMPOSE_LAMBDA = prove
 (`!top top' top'' (f:A->B) (g:B->C).
        continuous_map (top,top') f /\ continuous_map (top',top'') g
        ==> continuous_map (top,top'') (\x. g(f x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[o_DEF]);;

let TWFN_VSUM_COMPLEX_MUL3 = prove
 (`!(t:C->bool) (cf:C->complex) (g:C->complex) c.
        FINITE t
        ==> vsum t (\a. cf a * g a) * c = vsum t (\a. cf a * g a * c)`,
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM COMPLEX_MUL_ASSOC]);;

let TWFN_IDELIC_NORM_CARRIER = prove
 (`!(k:A ring) (m:A ring) x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        x IN ring_carrier(adele_ring m)
        ==> idelic_norm (k,m) I x IN ring_carrier(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    CONTINUOUS_MAP_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE o
    CONJUNCT1) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas, 3: the finite part of the standard character of a number  *)
(* field: z |-> standard_adelic_character k (0,z) on the finite adeles is    *)
(* additive, of absolute value 1 and continuous; at the adele with one       *)
(* nonzero component it is the standard local character; it is trivial on    *)
(* the integral finite adeles (TINF_STANDARD_CHARACTER_INTEGRAL of           *)
(* FLT/thetainfinite.ml); so it is the product over the primes               *)
(* of the standard local characters of the components.                       *)
(* ------------------------------------------------------------------------- *)

let TWFN_STANDARD_CHARACTER_FINITE_PART = prove
 (`!k:A ring.
        number_field k
        ==> (!z w. z IN ring_carrier(finite_adele_ring (ring_of_integers k)) /\
        w IN ring_carrier(finite_adele_ring (ring_of_integers k))
                   ==> standard_adelic_character k
                         (ring_0 (infinite_adele_ring k),ring_add
                             (finite_adele_ring (ring_of_integers k)) z w) =
                       standard_adelic_character k (ring_0 (infinite_adele_ring
                           k),z) *
                       standard_adelic_character k (ring_0 (infinite_adele_ring
                           k),w)) /\
            standard_adelic_character k (ring_0 (infinite_adele_ring
                k),ring_0(finite_adele_ring (ring_of_integers k))) = Cx(&1) /\
            (!z. z IN ring_carrier(finite_adele_ring (ring_of_integers k))
                 ==> norm(standard_adelic_character k (ring_0
                     (infinite_adele_ring k),z)) = &1) /\
            continuous_map (finite_adele_topology (ring_of_integers
                k),euclidean)
              (\z. standard_adelic_character k (ring_0 (infinite_adele_ring
                  k),z))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    MATCH_MP ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [adelic_additive_character]) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(finite_adele_ring (ring_of_integers (k:A ring))) ==>
   (ring_0 (infinite_adele_ring k),z) IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_0 (infinite_adele_ring (k:A ring)),ring_add (finite_adele_ring
         (ring_of_integers k)) z w) =
         ring_add (adele_ring k) (ring_0 (infinite_adele_ring k),z) (ring_0
         (infinite_adele_ring k),w)`
    SUBST1_TAC THENL
     [SIMP_TAC[adele_ring; PROD_RING; RING_ADD_LZERO; RING_0];
      ASM_SIMP_TAC[]];
    UNDISCH_TAC
     `standard_adelic_character (k:A ring) (ring_0(adele_ring k)) =
         Cx(&1)` THEN
    REWRITE_TAC[adele_ring; PROD_RING];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `(\z. standard_adelic_character (k:A ring) (ring_0 (infinite_adele_ring
         k),z)) =
      standard_adelic_character k o (\z. (ring_0 (infinite_adele_ring k),z))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                CONTINUOUS_MAP_ID] THEN
    DISJ2_TAC THEN
    REWRITE_TAC[REWRITE_RULE[topological_ring]
                 TOPOLOGICAL_RING_INFINITE_ADELE_RING; RING_0]]);;

let TWFN_FINITE_ADELE_SINGLE = prove
 (`!(k:A ring) P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ u IN ring_carrier(fraction_ring(adic_completion_ring
            (ring_of_integers k) P))
        ==> RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q =
            {ring_0 k})}
              (\Q. if Q = P then u else
                  ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                  k) Q)))
            IN ring_carrier(finite_adele_ring (ring_of_integers k)) /\
            standard_adelic_character k
              (ring_0 (infinite_adele_ring k),
               RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\ ~(Q =
                   {ring_0 k})}
                 (\Q. if Q = P then u else
                     ring_0(fraction_ring(adic_completion_ring
                     (ring_of_integers k) Q)))) =
            standard_local_character k P u`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RING_0];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `Q:A->bool` THEN
      ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC IN_SUBRING_0 THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]];
    REWRITE_TAC[standard_local_character; RING_OF_INTEGERS]]);;

let TWFN_FINITE_ADELE_COMPONENT = prove
 (`!(k:A ring) z P.
        z IN ring_carrier(finite_adele_ring (ring_of_integers k)) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> z P IN ring_carrier(fraction_ring(adic_completion_ring
            (ring_of_integers k) P))`,
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RING_OF_INTEGERS] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let TWFN_FINITE_ADELE_EQ = prove
 (`!(k:A ring) z w.
        z IN ring_carrier(finite_adele_ring (ring_of_integers k)) /\
        w IN ring_carrier(finite_adele_ring (ring_of_integers k)) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> z P =
            w P)
        ==> z = w`,
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; RING_OF_INTEGERS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k})}`; `\P. ring_carrier(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) P))`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let TWFN_FINITE_ADELE_SUB_COMPONENT = prove
 (`!(k:A ring) z w P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ring_sub (finite_adele_ring (ring_of_integers k)) z w P =
            ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k)
            P)) (z P) (w P) /\
            ring_add (finite_adele_ring (ring_of_integers k)) z w P =
                ring_add (fraction_ring(adic_completion_ring (ring_of_integers
                k) P)) (z P) (w P) /\
            ring_0 (finite_adele_ring (ring_of_integers k)) P =
                ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
                P))`,
  REWRITE_TAC[FINITE_ADELE_RING_SUB; FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM]);;

let TWFN_STANDARD_CHARACTER_FINITE_SUPPORT = prove
 (`!k:A ring.
        number_field k
        ==> !ps. FINITE ps
                ==> (!P. P IN ps ==> prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k}))
                    ==> !z. z IN ring_carrier(finite_adele_ring
                        (ring_of_integers k)) /\
                            (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                                {ring_0 k}) /\ ~(P IN ps)
                                 ==> z P =
                                     ring_0(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) P)))
                            ==> standard_adelic_character k (ring_0
                                (infinite_adele_ring k),z) =
                                cproduct ps
                                  (\P. standard_local_character k P (z P))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP TWFN_STANDARD_CHARACTER_FINITE_PART) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES] THEN
    X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        STRIP_TAC THEN
    SUBGOAL_THEN `z = ring_0(finite_adele_ring (ring_of_integers (k:A ring)))`
        SUBST1_TAC THENL
     [MATCH_MP_TAC TWFN_FINITE_ADELE_EQ THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[RING_0; TWFN_FINITE_ADELE_SUB_COMPONENT];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P0:A->bool`; `ps:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" (fun th ->
    MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ih")) THEN
  X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      STRIP_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  SUBGOAL_THEN `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P0 IN
      ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) P0))` ASSUME_TAC THENL
   [MATCH_MP_TAC TWFN_FINITE_ADELE_COMPONENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. e IN ring_carrier(finite_adele_ring (ring_of_integers k)) /\
        standard_adelic_character (k:A ring) (ring_0 (infinite_adele_ring
            k),e) =
        standard_local_character k P0
            ((z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P0) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> e P = if P = P0 then z P0 else
                 ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
                 P)))`
  (X_CHOOSE_THEN `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\ ~(Q =
         {ring_0 k})}
        (\Q. if Q = P0 then (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
            P0 else ring_0(fraction_ring(adic_completion_ring (ring_of_integers
            k) Q)))` THEN
    MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`;
        `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P0`]
      TWFN_FINITE_ADELE_SINGLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `standard_adelic_character (k:A ring) (ring_0 (infinite_adele_ring k),z) =
    standard_adelic_character k (ring_0 (infinite_adele_ring k),ring_sub
        (finite_adele_ring (ring_of_integers k)) z e) *
    standard_adelic_character k (ring_0 (infinite_adele_ring k),e)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `z = ring_add (finite_adele_ring (ring_of_integers (k:A
       ring))) (ring_sub (finite_adele_ring (ring_of_integers k)) z e) e`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th])
    THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r (ring_sub r x y) y = (x:B)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_MUL_SYM] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> ring_sub (finite_adele_ring (ring_of_integers k)) z e P =
            if P = P0 then ring_0(fraction_ring(adic_completion_ring
                (ring_of_integers k) P)) else
                (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TWFN_FINITE_ADELE_SUB_COMPONENT] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC RING_SUB_REFL THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_RZERO THEN
      MATCH_MP_TAC TWFN_FINITE_ADELE_COMPONENT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC `ring_sub (finite_adele_ring (ring_of_integers
      (k:A ring))) z e`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) /\ ~(P:A->bool = P0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ASM_SIMP_TAC[]]);;

let TWFN_STANDARD_CHARACTER_FINITE_PRODUCT = prove
 (`!(k:A ring) z.
        number_field k /\ z IN ring_carrier(finite_adele_ring (ring_of_integers
            k))
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\
                        ~(standard_local_character k P (z P) = Cx(&1))} /\
            standard_adelic_character k (ring_0 (infinite_adele_ring k),z) =
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})}
                     (\P. standard_local_character k P (z P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP TWFN_STANDARD_CHARACTER_FINITE_PART) THEN
  ABBREV_TAC `ps = {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) /\ ~((z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
      IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) P) {b
      | ring_regular (adic_completion_ring (ring_of_integers k) P) b})
      (ring_carrier(adic_completion_ring (ring_of_integers k) P)))}` THEN
  SUBGOAL_THEN `FINITE(ps:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    UNDISCH_TAC `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier(finite_adele_ring (ring_of_integers (k:A ring)))` THEN
    SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN ps)
        ==> standard_local_character (k:A ring) P
            ((z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) = Cx(&1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!P:A->bool. P IN ps ==>
  prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k})` ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ps:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
             (\P. standard_local_character (k:A ring) P
                 ((z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)) =
    cproduct ps (\P. standard_local_character k P (z P))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?zE. zE IN ring_carrier(finite_adele_ring (ring_of_integers (k:A ring))) /\
         (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
              ==> zE P = if P IN ps then
                  (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P else
                  ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                  k) P)))`
  (X_CHOOSE_THEN `zE:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `RESTRICTION {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
         {ring_0 k})}
        (\P. if P IN ps then (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
            P else ring_0(fraction_ring(adic_completion_ring (ring_of_integers
            k) P)))` THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[RESTRICTION; IN_ELIM_THM]] THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[RING_0] THEN
      MATCH_MP_TAC TWFN_FINITE_ADELE_COMPONENT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ps:(A->bool)->bool` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
      ASM_CASES_TAC `(P:A->bool) IN ps` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_0 THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `standard_adelic_character (k:A ring) (ring_0 (infinite_adele_ring k),z) =
    standard_adelic_character k (ring_0 (infinite_adele_ring k),ring_sub
        (finite_adele_ring (ring_of_integers k)) z zE) *
    standard_adelic_character k (ring_0 (infinite_adele_ring k),zE)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `z = ring_add (finite_adele_ring (ring_of_integers (k:A
       ring))) (ring_sub (finite_adele_ring (ring_of_integers k)) z zE) zE`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [th])
    THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r (ring_sub r x y) y = (x:B)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_SUB]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `standard_adelic_character (k:A ring) (ring_0 (infinite_adele_ring
       k),ring_sub (finite_adele_ring (ring_of_integers k)) z zE) =
    Cx(&1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TINF_STANDARD_CHARACTER_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[integral_finite_adeles; FINITE_ADELE_RING_SUB;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
                RING_OF_INTEGERS] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN
       `ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A
           ring)) P)) ((z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) (z
           P) = ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
           P))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUB_REFL THEN
        MATCH_MP_TAC TWFN_FINITE_ADELE_COMPONENT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_0 THEN
        REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]];
      SUBGOAL_THEN
       `ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A
           ring)) P)) ((z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
           (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
           P))) = z P`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUB_RZERO THEN
        MATCH_MP_TAC TWFN_FINITE_ADELE_COMPONENT THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `~((P:A->bool) IN ps)` THEN EXPAND_TAC "ps" THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]]];
    REWRITE_TAC[COMPLEX_MUL_LID]] THEN
  MP_TAC(SPEC `k:A ring` TWFN_STANDARD_CHARACTER_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ps:(A->bool)->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `zE:(A->bool)->(num->A->bool)#(num->A->bool)->bool`)
      THEN ASM_SIMP_TAC[] THEN
  DISCH_THEN(K ALL_TAC) THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas, 4: a finite adele of m from its components in the         *)
(* completion fibres at the primes of k (every nonzero prime of m lies in    *)
(* the fibre of exactly one nonzero prime of k, its contraction).            *)
(* ------------------------------------------------------------------------- *)

let TWFN_FINITE_ADELE_FROM_FIBRES = prove
 (`!(k:A ring) (m:A ring)
     (a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        a P IN ring_carrier(completion_fibre (k,m) I P)) /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(a P IN cartesian_product (prime_fibre (k,m) I P) (\Q. IMAGE
            (ring_fractionate (adic_completion_ring (ring_of_integers m) Q) {b
            | ring_regular (adic_completion_ring (ring_of_integers m) Q) b})
            (ring_carrier(adic_completion_ring (ring_of_integers m) Q))))}
        ==> ?e. e IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
                !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
                RESTRICTION (prime_fibre (k,m) I P) e = a P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "car")
     (LABEL_TAC "fin"))))) THEN
  ABBREV_TAC
   `c = \Q:A->bool. {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
   I x IN Q}` THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers (m:A ring)) Q /\ ~(Q = {ring_0 m})
        ==> prime_ideal (ring_of_integers (k:A ring)) ((c:(A->bool)->A->bool)
            Q) /\
            ~(c Q = {ring_0 k}) /\ Q IN prime_fibre (k,m) I (c Q)`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[CONJUNCT1 RING_OF_INTEGERS] (ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`; `Q:A->bool`]
     NUMBER_FIELD_PRIME_IDEAL_CONTRACTION)) THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
   Q IN prime_fibre (k,m:A ring) I P
          ==> prime_ideal (ring_of_integers m) Q /\ ~(Q = {ring_0 m}) /\
          (c:(A->bool)->A->bool) Q = P`
  (LABEL_TAC "c2") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(REWRITE_RULE[CONJUNCT1 RING_OF_INTEGERS] (ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
     NUMBER_FIELD_PRIMES_ABOVE)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:A->bool` o CONJUNCT2) THEN
    EXPAND_TAC "c" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION {Q | prime_ideal (ring_of_integers (m:A ring)) Q /\ ~(Q =
       {ring_0 m})}
      (\Q. (a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          ((c:(A->bool)->A->bool) Q) Q)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      twfn_spec_tac "c1" [`Q:A->bool`] THEN STRIP_TAC THEN
      twfn_spec_tac "car" [`(c:(A->bool)->A->bool) Q`] THEN
      REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                  IN_CARTESIAN_PRODUCT] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `UNIONS (IMAGE (\P. prime_fibre (k:A ring,m:A ring) I P)
                      {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                          {ring_0 k}) /\
                ~((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                               P IN cartesian_product (prime_fibre (k,m) I P)
                               (\Q. IMAGE (ring_fractionate
                               (adic_completion_ring (ring_of_integers m) Q) {b
                               | ring_regular (adic_completion_ring
                               (ring_of_integers m) Q) b})
                               (ring_carrier(adic_completion_ring
                               (ring_of_integers m) Q))))})` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
        X_GEN_TAC `Q:A->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN DISCH_TAC THEN
        twfn_spec_tac "c1" [`Q:A->bool`] THEN STRIP_TAC THEN
        EXISTS_TAC `(c:(A->bool)->A->bool) Q` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
        DISCH_THEN(MP_TAC o SPEC `Q:A->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[]]];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [twfn_spec_tac "car" [`P:A->bool`] THEN
      REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                  IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[];
      X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
      twfn_spec_tac "c2" [`P:A->bool`; `Q:A->bool`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* A theorem !k l h nv p0 psi mu xs. p about the datum (k,l,h,nv,p0,psi,mu)  *)
(* of FLT/weildatum.ml, at the datum theta_weil_local (k,m) P of the         *)
(* completion fibre at a prime P: !k m P xs. p'.                             *)
(* ------------------------------------------------------------------------- *)

let twfn_at_prime =
  let comps =
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
       `completion_fibre (k:A ring,m:A ring) I P`; `completion_fibre_hom (k:A
       ring,m:A ring) I P`; `adic_completion_abs (ring_of_integers (k:A ring))
       P`;
    `theta_weil_unif (k:A ring) P`; `standard_local_character (k:A ring) P`;
        `theta_weil_measure (k:A ring,m:A ring) P`] in
  fun th ->
    GENL [`k:A ring`; `m:A ring`; `P:A->bool`]
     (REWRITE_RULE[GSYM theta_weil_local] (ISPECL comps th));;

(* ------------------------------------------------------------------------- *)
(* The local theory: what is used of weil_datum, the polar form under the    *)
(* character, the Weyl operator on finite sums, cosets of a ball inside a    *)
(* larger ball.                                                              *)
(* ------------------------------------------------------------------------- *)

let TWFN_DATUM_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> field k /\ ring_homomorphism (k,l) h /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> psi(ring_add k x y) = psi x * psi y) /\
            (!x. x IN ring_carrier k ==> norm(psi x) = &1) /\
            haar_measure (ring_additive_group l) top mu`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let TWFN_COMPLEX_IDEMPOTENT = prove
 (`!c. c = c * c /\ norm c = &1 ==> c = Cx(&1)`,
  GEN_TAC THEN ASM_CASES_TAC `c = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_0; COMPLEX_MUL_LZERO; REAL_OF_NUM_EQ;
                    ARITH_EQ];
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN POP_ASSUM MP_TAC THEN
    CONV_TAC COMPLEX_FIELD]);;

let TWFN_MEASURE_INTEGRAL_ZERO = prove
 (`!m:A measure_space.
        measure_integrable m (\x. Cx(&0)) /\
        measure_integral m (\x. Cx(&0)) = Cx(&0)`,
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

let TWFN_POLAR_FACTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> psi(ring_0 k) = Cx(&1) /\
            (!x y. x IN ring_carrier l /\ y IN ring_carrier l
                   ==> weil_polar (k,l,h,nv,p0,psi,mu) x y IN ring_carrier k /\
                   weil_polar (k,l,h,nv,p0,psi,mu) x y =
                       weil_polar (k,l,h,nv,p0,psi,mu) y x) /\
            (!x. x IN ring_carrier l
                 ==> weil_polar (k,l,h,nv,p0,psi,mu) x (ring_0 l) = ring_0 k /\
                     weil_polar (k,l,h,nv,p0,psi,mu) (ring_0 l) x =
                         ring_0 k) /\
            (!x y z. x IN ring_carrier l /\ y IN ring_carrier l /\
            z IN ring_carrier l
                     ==> psi(weil_polar (k,l,h,nv,p0,psi,mu) x (ring_add l y
                         z)) =
                         psi(weil_polar (k,l,h,nv,p0,psi,mu) x y) *
                             psi(weil_polar (k,l,h,nv,p0,psi,mu) x z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TWFN_DATUM_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WEIL_POLAR_BILINEAR) THEN
  SUBGOAL_THEN `(psi:A->complex)(ring_0 k) = Cx(&1)` ASSUME_TAC THENL
   [MATCH_MP_TAC TWFN_COMPLEX_IDEMPOTENT THEN ASM_SIMP_TAC[RING_0] THEN
    SUBGOAL_THEN `ring_0 k = ring_add k (ring_0 k) (ring_0 (k:A ring))`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL [SIMP_TAC[RING_ADD_LZERO; RING_0]; ASM_SIMP_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier (l:B ring) /\ y IN ring_carrier l ==>
   weil_polar (k:A ring,l,h,nv,p0,psi,mu) x y IN ring_carrier k /\
   weil_polar (k,l,h,nv,p0,psi,mu) x y = weil_polar (k,l,h,nv,p0,psi,mu) y x`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier (l:B ring) ==>
  weil_polar (k:A ring,l,h,nv,p0,psi,mu) (ring_0 l) x = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu)
        (ring_0 l) x`; `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) (ring_0
        l) x`]
      RING_ADD_EQ_LEFT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_0]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `ring_add k (weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) (ring_0 l) x)
         (weil_polar (k,l,h,nv,p0,psi,mu) (ring_0 l) x) =
      weil_polar (k,l,h,nv,p0,psi,mu) (ring_add l (ring_0 l) (ring_0 l)) x`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_0]; SIMP_TAC[RING_ADD_LZERO; RING_0]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) x (ring_add l y z) =
       ring_add k (weil_polar (k,l,h,nv,p0,psi,mu) x y) (weil_polar
       (k,l,h,nv,p0,psi,mu) x z)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `weil_polar (k:A ring,l:B ring,h,nv,p0,psi,mu) (ring_add
       l y z) x` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_ADD]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_add k (weil_polar (k:A ring,l:B
        ring,h,nv,p0,psi,mu) y x) (weil_polar (k,l,h,nv,p0,psi,mu) z x)` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    BINOP_TAC THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let TWFN_SCHWARTZ_ZERO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu. weil_schwartz
     (k,l,h,nv,p0,psi,mu) (\x. Cx(&0)) /\
     weil_w (k,l,h,nv,p0,psi,mu) (\x. Cx(&0)) = (\x. Cx(&0))`,
  REWRITE_TAC[weil_schwartz; FUN_EQ_THM; weil_w; COMPLEX_MUL_LZERO;
              TWFN_MEASURE_INTEGRAL_ZERO; COMPLEX_MUL_RZERO; COND_ID]);;

let TWFN_WEYL_VSUM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (t:C->bool)
     (cf:C->complex) (g:C->B->complex).
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ FINITE t /\ (!a. a IN t ==>
        weil_schwartz (k,l,h,nv,p0,psi,mu) (g a))
        ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (\x. vsum t (\a. cf a * g a
            x)) /\
            weil_w (k,l,h,nv,p0,psi,mu) (\x. vsum t (\a. cf a * g a x)) =
            (\x. vsum t (\a. cf a * weil_w (k,l,h,nv,p0,psi,mu) (g a) x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`t:C->bool`,`t:C->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; TWFN_SCHWARTZ_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:C`; `t:C->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `(g:C->B->complex) b`;
    `\x:B. vsum t (\a:C. (cf:C->complex) a * (g:C->B->complex) a x)`]
   WEIL_SCHWARTZ_OPERATORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let TWFN_COSET_SPLIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top i j.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\ i <= j
        ==> ?t. FINITE t /\ t SUBSET ring_carrier l /\
                (\x. if x IN ring_carrier l /\
                ring_sub l x (ring_0 l) IN weil_ball (k,l,h,nv,p0,psi,mu) i
                    then Cx(&1) else Cx(&0)) =
                (\x. vsum t (\a. Cx(&1) * (\x. if x IN ring_carrier l /\
                ring_sub l x a IN weil_ball (k,l,h,nv,p0,psi,mu) j then Cx(&1)
                    else Cx(&0)) x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `i:int`; `j:int`] WEIL_INTEGRAL_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "uniq"))) o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WEIL_BALL_LATTICE) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `i:int` (CONJUNCT1 th)) THEN
    MP_TAC(SPECL [`i:int`; `j:int`] (CONJUNCT1(CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET] THEN
  DISCH_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LID] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier (l:B ring)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO] THEN
  ASM_CASES_TAC `(x:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i` THEN
      ASM_REWRITE_TAC[] THENL
   [twfn_spec_tac "uniq" [`x:B`] THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:B` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS
     `vsum t (\a:B. if a = a0 then Cx(&1) else vec 0)` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[VSUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `a:B = a0` THEN
    ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(ring_sub l x a IN weil_ball (k:A ring,l:B
        ring,h,nv,p0,psi,mu) j)`
     (fun th -> REWRITE_TAC[th]) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((x:B) IN weil_ball (k:A ring,l:B
        ring,h,nv,p0,psi,mu) i)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:B) IN weil_ball (k:A ring,l:B ring,h,nv,p0,psi,mu) i /\
    a IN ring_carrier l` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x:B = ring_add l (ring_sub l x a) a` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r (ring_sub r x y) y = (x:B)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The datum at a prime and the components of a finite adele of m.           *)
(* ------------------------------------------------------------------------- *)

let TWFN_LOCAL_DATUM = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> weil_datum (theta_weil_local (k,m) P) (additive_character_level
            (fraction_ring(adic_completion_ring (ring_of_integers k)
            P),adic_completion_abs (ring_of_integers k) P,theta_weil_unif k P)
            (standard_local_character k P)) (product_topology (prime_fibre
            (k,m) I P) (\Q. adic_completion_field_topology (ring_of_integers m)
            Q)) /\
            weil_selfdual (theta_weil_local (k,m) P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP THETA_WEIL_LOCAL_DATUM) THEN SIMP_TAC[]);;

let TWFN_BALL_CARRIER_AT = twfn_at_prime WLAT_BALL_IN_CARRIER;;

let TWFN_ADELE_COMPONENT = prove
 (`!(k:A ring) (m:A ring) P x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ x IN ring_carrier(adele_ring m)
        ==> semilocal_idele (k,m) I P x IN ring_carrier(completion_fibre (k,m)
            I P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
      o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;

let TWFN_FIBRE_COMPONENT = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (!y. y IN ring_carrier(finite_adele_ring (ring_of_integers m))
                 ==> (ring_0 (infinite_adele_ring m),y) IN
                     ring_carrier(adele_ring m) /\
                     semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring
                         m),y) IN ring_carrier(completion_fibre (k,m) I P)) /\
            (!y y'. y IN ring_carrier(finite_adele_ring (ring_of_integers
                m)) /\ y' IN ring_carrier(finite_adele_ring (ring_of_integers
                m))
                    ==> semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring
                        m),ring_add (finite_adele_ring (ring_of_integers m)) y
                        y') =
                        ring_add (completion_fibre (k,m) I P) (semilocal_idele
                            (k,m) I P (ring_0 (infinite_adele_ring m),y))
                            (semilocal_idele (k,m) I P (ring_0
                            (infinite_adele_ring m),y'))) /\
            semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring
                m),ring_0(finite_adele_ring (ring_of_integers m))) =
                ring_0(completion_fibre (k,m) I P) /\
            (!y. y IN ring_carrier(finite_adele_ring (ring_of_integers m))
                 ==> semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring
                     m),ring_neg (finite_adele_ring (ring_of_integers m)) y) =
                     ring_neg (completion_fibre (k,m) I P) (semilocal_idele
                         (k,m) I P (ring_0 (infinite_adele_ring m),y))) /\
            (!y y'. y IN ring_carrier(finite_adele_ring (ring_of_integers
                m)) /\ y' IN ring_carrier(finite_adele_ring (ring_of_integers
                m))
                    ==> semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring
                        m),ring_sub (finite_adele_ring (ring_of_integers m)) y
                        y') =
                        ring_sub (completion_fibre (k,m) I P) (semilocal_idele
                            (k,m) I P (ring_0 (infinite_adele_ring m),y))
                            (semilocal_idele (k,m) I P (ring_0
                            (infinite_adele_ring m),y')))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP THETA_WEIL_COMPONENTS_FINITE) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(finite_adele_ring (ring_of_integers (m:A ring))) ==>
   (ring_0 (infinite_adele_ring m),y) IN ring_carrier(adele_ring m)`
  ASSUME_TAC THENL
   [SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group(finite_adele_ring (ring_of_integers (m:A
         ring))),ring_additive_group(completion_fibre (k:A ring,m) I P))
     (\y. semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y))`
  MP_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `y':(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
        STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_0 (infinite_adele_ring (m:A ring)),ring_add (finite_adele_ring
         (ring_of_integers m)) y y') =
         ring_add (adele_ring m) (ring_0 (infinite_adele_ring m),y) (ring_0
         (infinite_adele_ring m),y')`
    SUBST1_TAC THENL
     [SIMP_TAC[adele_ring; PROD_RING; RING_ADD_LZERO; RING_0];
      ASM_SIMP_TAC[]];
    REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[RING_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The left side: the Weyl element acts on the family by the local Weyl      *)
(* operators (thetaplaces.ml for the components, weilrep.ml for the local    *)
(* pair (w,1)).                                                              *)
(* ------------------------------------------------------------------------- *)

let TWFN_WEYL_LOCAL = prove
 (`!(k:A ring) (m:A ring) P f.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ weil_schwartz (theta_weil_local (k,m) P) f
        ==> theta_weil_act_at (k,m) P (ring_mat2 (ring_0 (adele_ring k))
            (ring_1 (adele_ring k)) (ring_neg (adele_ring k) (ring_1
            (adele_ring k))) (ring_0 (adele_ring k)),ring_1(adele_ring m)) f =
            weil_w (theta_weil_local (k,m) P) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[theta_weil_act_at; RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TWFN_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SND(ring_neg (adele_ring (k:A ring)) (ring_1(adele_ring k))) P =
       ring_neg (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_neg (adele_ring (k:A ring)) (ring_1(adele_ring k)) =
         ring_sub (adele_ring k) (ring_0(adele_ring k)) (ring_1(adele_ring k))`
    SUBST1_TAC THENL
     [SIMP_TAC[RING_SUB_LZERO; RING_1];
      ASM_SIMP_TAC[RING_0; RING_1; RING_SUB_LZERO]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_homomorphism (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) P),completion_fibre (k,m:A ring) I P)
      (completion_fibre_hom (k,m) I P)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = ring_mat2 (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) P))) (ring_1(fraction_ring(adic_completion_ring
       (ring_of_integers k) P)))
                  (ring_neg (fraction_ring(adic_completion_ring
                      (ring_of_integers k) P))
                      (ring_1(fraction_ring(adic_completion_ring
                      (ring_of_integers k) P))))
                      (ring_0(fraction_ring(adic_completion_ring
                      (ring_of_integers k) P)))` THEN
  SUBGOAL_THEN
   `(w:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
       group_carrier(general_linear_group(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) P))) /\
    w IN group_carrier(special_linear_group(fraction_ring(adic_completion_ring
        (ring_of_integers k) P))) /\
    ring_matrix_det (fraction_ring(adic_completion_ring (ring_of_integers k)
        P)) w = ring_1(fraction_ring(adic_completion_ring (ring_of_integers k)
        P))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; IN_SPECIAL_LINEAR_GROUP_MAT2;
             RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_NEG;
             RING_MUL_LZERO; RING_MUL_LID; RING_SUB_LZERO; RING_NEG_NEG;
             RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       P),adic_completion_abs (ring_of_integers k) P,theta_weil_unif k P)
       (standard_local_character k P)`; `product_topology (prime_fibre (k:A
       ring,m:A ring) I P) (\Q. adic_completion_field_topology
       (ring_of_integers m) Q)`;
    `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `w:((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `w:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `ring_1(completion_fibre (k:A ring,m:A ring) I P)`;
        `ring_1(completion_fibre (k:A ring,m:A ring) I P)`]
   (twfn_at_prime WEIL_PAIR_MUL)) THEN
  ASM_SIMP_TAC[RING_UNIT_1; ALGEBRA_NORM_1] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       P),adic_completion_abs (ring_of_integers k) P,theta_weil_unif k P)
       (standard_local_character k P)`; `product_topology (prime_fibre (k:A
       ring,m:A ring) I P) (\Q. adic_completion_field_topology
       (ring_of_integers m) Q)`;
    `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `w:((num->A->bool)#(num->A->bool)->bool)^2^2`;
        `w:((num->A->bool)#(num->A->bool)->bool)^2^2`]
   (twfn_at_prime WEIL_REP_MUL)) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let TWFN_FAM_WEYL = prove
 (`!(k:A ring) (m:A ring) fam x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        weil_schwartz (theta_weil_local (k,m) P) (fam P))
        ==> theta_weil_fam_ev (k,m)
              (theta_weil_fam_act (k,m) (ring_mat2 (ring_0 (adele_ring k))
                  (ring_1 (adele_ring k)) (ring_neg (adele_ring k) (ring_1
                  (adele_ring k))) (ring_0 (adele_ring k)),ring_1(adele_ring
                  m)) fam) x =
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} (\P. weil_w (theta_weil_local (k,m) P) (fam P)
                (semilocal_idele (k,m) I P x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[theta_weil_fam_ev; theta_weil_fam_act] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN MATCH_MP_TAC TWFN_WEYL_LOCAL THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The indicator of the integers of the fibre: it is the coset indicator of  *)
(* 0 and the ball 0, and the Weyl operator fixes it at a good prime.         *)
(* ------------------------------------------------------------------------- *)

let TWFN_COSET_ZERO_IND = prove
 (`!(k:A ring) (m:A ring) P. (\x. if x IN ring_carrier(completion_fibre (k,m) I
     P) /\ ring_sub (completion_fibre (k,m) I P) x (ring_0(completion_fibre
     (k,m) I P)) IN weil_ball (theta_weil_local (k,m) P) (&0) then Cx(&1) else
     Cx(&0)) = theta_weil_ind (k,m) P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_ind; FUN_EQ_THM] THEN
  X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  ASM_CASES_TAC `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(completion_fibre (k:A ring,m:A ring) I P)` THENL
   [ASM_SIMP_TAC[RING_SUB_RZERO];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[TWFN_BALL_CARRIER_AT]]);;

let TWFN_WEYL_IND_GOOD = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ P IN theta_weil_good (k,m)
        ==> weil_w (theta_weil_local (k,m) P) (theta_weil_ind (k,m) P) =
            theta_weil_ind (k,m) P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TWFN_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `product_topology
      (prime_fibre (k:A ring,m:A ring) I P) (\Q. adic_completion_field_topology
      (ring_of_integers m) Q)`]
   (twfn_at_prime WEIL_UNRAMIFIED_CONSTANTS)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `&0:int`;
      `product_topology (prime_fibre (k:A ring,m:A ring) I P) (\Q.
      adic_completion_field_topology (ring_of_integers m) Q)`]
   (twfn_at_prime TWFN_POLAR_FACTS)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM TWFN_COSET_ZERO_IND] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `&0:int`; `product_topology
       (prime_fibre (k:A ring,m:A ring) I P) (\Q.
       adic_completion_field_topology (ring_of_integers m) Q)`;
    `ring_0(completion_fibre (k:A ring,m:A ring) I P)`; `&0:int`]
   (twfn_at_prime WEIL_COSET_TRANSFORM)) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TWFN_COSET_ZERO_IND] THEN
  REWRITE_TAC[theta_weil_ind; FUN_EQ_THM] THEN
  X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
      COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(completion_fibre (k:A ring,m:A ring) I P)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TWFN_BALL_CARRIER_AT]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Families: the two products have finite support, one factor can be split   *)
(* off, and they depend only on the values at the nonzero primes.            *)
(* ------------------------------------------------------------------------- *)

let TWFN_EV_SUPPORT = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(fam P = theta_weil_ind (k,m) P)} /\
        y IN ring_carrier(finite_adele_ring (ring_of_integers m))
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(fam P (semilocal_idele (k,m) I P (ring_0
            (infinite_adele_ring m),y)) = Cx(&1))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_COMPONENTS_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(ring_0 (infinite_adele_ring (m:A
      ring)),y:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` o
      CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; DISCH_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
   ~((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       P = theta_weil_ind (k,m:A ring) P)} UNION
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
    ~(semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN weil_ball
        (theta_weil_local (k,m) P) (&0))}` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC
    `(fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      P = theta_weil_ind (k:A ring,m:A ring) P` THEN
  ASM_REWRITE_TAC[theta_weil_ind] THEN
  ASM_CASES_TAC `semilocal_idele (k:A ring,m:A ring) I P (ring_0
      (infinite_adele_ring m),y) IN weil_ball (theta_weil_local (k,m) P)
      (&0)` THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let TWFN_TW_SUPPORT = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(fam P = theta_weil_ind (k,m) P)} /\
        x IN ring_carrier(adele_ring m)
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\
                        ~(weil_w (theta_weil_local (k,m) P) (fam P)
                            (semilocal_idele (k,m) I P x) = Cx(&1))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_COMPONENTS_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
      o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
   ~((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       P = theta_weil_ind (k,m:A ring) P)} UNION
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
    ~(semilocal_idele (k,m) I P x IN weil_ball (theta_weil_local (k,m) P)
        (&0))} UNION
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
    ~(P IN theta_weil_good (k,m))}` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[TWFN_WEYL_IND_GOOD] THEN
  ASM_REWRITE_TAC[theta_weil_ind]);;

let TWFN_EV_SPLIT = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     P0 y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(fam P = theta_weil_ind (k,m) P)} /\
        prime_ideal (ring_of_integers k) P0 /\ ~(P0 = {ring_0 k}) /\
        y IN ring_carrier(finite_adele_ring (ring_of_integers m))
        ==> theta_weil_fam_ev (k,m) fam (ring_0 (infinite_adele_ring m),y) =
            fam P0 (semilocal_idele (k,m) I P0 (ring_0 (infinite_adele_ring
                m),y)) *
            cproduct ({P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} DELETE P0) (\P. fam P (semilocal_idele (k,m) I P
                (ring_0 (infinite_adele_ring m),y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_weil_fam_ev] THEN
  MP_TAC(ISPECL
   [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k})}`; `\P.
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       P (semilocal_idele (k:A ring,m:A ring) I P (ring_0 (infinite_adele_ring
       m),y))`; `P0:A->bool`]
   TWFN_CPRODUCT_FINITE_SUPPORT_SPLIT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    TWFN_EV_SUPPORT) THEN
  ASM_REWRITE_TAC[]);;

let TWFN_TW_SPLIT = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     P0 x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(fam P = theta_weil_ind (k,m) P)} /\
        prime_ideal (ring_of_integers k) P0 /\ ~(P0 = {ring_0 k}) /\
        x IN ring_carrier(adele_ring m)
        ==> cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})} (\P. weil_w (theta_weil_local (k,m) P) (fam P)
            (semilocal_idele (k,m) I P x)) =
            weil_w (theta_weil_local (k,m) P0) (fam P0) (semilocal_idele (k,m)
                I P0 x) *
            cproduct ({P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} DELETE P0)
                     (\P. weil_w (theta_weil_local (k,m) P) (fam P)
                         (semilocal_idele (k,m) I P x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k})}`; `\P. weil_w (theta_weil_local (k:A ring,m:A ring) P)
    ((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       P) (semilocal_idele (k,m) I P x)`; `P0:A->bool`]
   TWFN_CPRODUCT_FINITE_SUPPORT_SPLIT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TWFN_TW_SUPPORT) THEN
  ASM_REWRITE_TAC[]);;

let TWFN_FAMILY_UPDATE = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     P0 g.
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(fam P = theta_weil_ind (k,m) P)}
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\
                        ~((if P = P0 then g else fam P) =
                            theta_weil_ind (k,m) P)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `(P0:A->bool) INSERT {P | prime_ideal (ring_of_integers (k:A ring)) P /\
   ~(P = {ring_0 k}) /\
   ~((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       P = theta_weil_ind (k,m:A ring) P)}` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; SUBSET; IN_INSERT; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN ASM_CASES_TAC `P:A->bool = P0` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The character y |-> psi(0,B(x,y)) on the finite adeles of m, B the polar  *)
(* form of the idelic norm: its component at P is the local polar form of    *)
(* the components, so it is the product of the local characters of the       *)
(* local polar forms; it is additive, of absolute value 1 and continuous.    *)
(* ------------------------------------------------------------------------- *)

let TWFN_POLAR_COMPONENT = prove
 (`!(k:A ring) (m:A ring) x w.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ x IN ring_carrier(adele_ring m) /\
        w IN ring_carrier(adele_ring m)
        ==> ring_sub (adele_ring k) (ring_sub (adele_ring k) (idelic_norm (k,m)
            I (ring_add (adele_ring m) x w)) (idelic_norm (k,m) I x))
            (idelic_norm (k,m) I w) IN ring_carrier(adele_ring k) /\
            SND(ring_sub (adele_ring k) (ring_sub (adele_ring k) (idelic_norm
                (k,m) I (ring_add (adele_ring m) x w)) (idelic_norm (k,m) I x))
                (idelic_norm (k,m) I w)) IN ring_carrier(finite_adele_ring
                (ring_of_integers k)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                ==> SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                    (idelic_norm (k,m) I (ring_add (adele_ring m) x w))
                    (idelic_norm (k,m) I x)) (idelic_norm (k,m) I w)) P =
                    weil_polar (theta_weil_local (k,m) P) (semilocal_idele
                        (k,m) I P x) (semilocal_idele (k,m) I P w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN ring_carrier(adele_ring m)
        ==> idelic_norm (k:A ring,m:A ring) I v IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TWFN_IDELIC_NORM_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add (adele_ring (m:A ring)) x w IN ring_carrier(adele_ring
      m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `idelic_norm (k:A ring,m:A ring) I (ring_add (adele_ring m) x w) IN
    ring_carrier(adele_ring k) /\
    idelic_norm (k:A ring,m:A ring) I x IN ring_carrier(adele_ring k) /\
    idelic_norm (k:A ring,m:A ring) I w IN ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [POP_ASSUM MP_TAC THEN
    SPEC_TAC(`ring_sub (adele_ring (k:A ring)) (ring_sub (adele_ring k)
        (idelic_norm (k,m:A ring) I (ring_add (adele_ring m) x w)) (idelic_norm
        (k,m) I x)) (idelic_norm (k,m) I
 w)`,`p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
  bool)`)
        THEN
    REWRITE_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  REWRITE_TAC[theta_weil_local; weil_polar]);;

let TWFN_CHI_PRODUCT = prove
 (`!(k:A ring) (m:A ring) x y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ x IN ring_carrier(adele_ring m) /\
        y IN ring_carrier(finite_adele_ring (ring_of_integers m))
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\
                        ~(standard_local_character k P (weil_polar
                            (theta_weil_local (k,m) P) (semilocal_idele (k,m) I
                            P x)
                                               (semilocal_idele (k,m) I P
                                                   (ring_0 (infinite_adele_ring
                                                   m),y))) = Cx(&1))} /\
            standard_adelic_character k (ring_0 (infinite_adele_ring
                k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
                (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y)))) =
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})}
              (\P. standard_local_character k P (weil_polar (theta_weil_local
                  (k,m) P) (semilocal_idele (k,m) I P x) (semilocal_idele (k,m)
                  I P (ring_0 (infinite_adele_ring m),y)))) /\
            norm(standard_adelic_character k (ring_0 (infinite_adele_ring
                k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
                (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y))))) =
                &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ring_0 (infinite_adele_ring (m:A
      ring)),y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(adele_ring m)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `(ring_0 (infinite_adele_ring (m:A
      ring)),y:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TWFN_POLAR_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm(standard_adelic_character (k:A ring) (ring_0
      (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring
      k) (idelic_norm (k,m:A ring) I (ring_add (adele_ring m) x (ring_0
      (infinite_adele_ring m),y))) (idelic_norm (k,m) I x)) (idelic_norm (k,m)
      I (ring_0 (infinite_adele_ring m),y))))) = &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` TWFN_STANDARD_CHARACTER_FINITE_PART) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `SND(ring_sub (adele_ring (k:A ring)) (ring_sub
      (adele_ring k) (idelic_norm (k,m:A ring) I (ring_add (adele_ring m) x
      (ring_0 (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
      (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y)))`]
    TWFN_STANDARD_CHARACTER_FINITE_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[]]);;

let TWFN_CHI_ADD = prove
 (`!(k:A ring) (m:A ring) x y y'.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ x IN ring_carrier(adele_ring m) /\
        y IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
        y' IN ring_carrier(finite_adele_ring (ring_of_integers m))
        ==> standard_adelic_character k (ring_0 (infinite_adele_ring
            k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
            (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
            (infinite_adele_ring m),ring_add (finite_adele_ring
            (ring_of_integers m)) y y'))) (idelic_norm (k,m) I x)) (idelic_norm
            (k,m) I (ring_0 (infinite_adele_ring m),ring_add (finite_adele_ring
            (ring_of_integers m)) y y')))) =
            standard_adelic_character k (ring_0 (infinite_adele_ring
            k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
            (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
            (infinite_adele_ring m),y))) (idelic_norm (k,m) I x)) (idelic_norm
            (k,m) I (ring_0 (infinite_adele_ring m),y)))) *
            standard_adelic_character k (ring_0 (infinite_adele_ring
            k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
            (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
            (infinite_adele_ring m),y'))) (idelic_norm (k,m) I x)) (idelic_norm
            (k,m) I (ring_0 (infinite_adele_ring m),y'))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    TWFN_CHI_PRODUCT) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `y':(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    TWFN_CHI_PRODUCT) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `ring_add (finite_adele_ring (ring_of_integers (m:A ring))) y y'`]
    TWFN_CHI_PRODUCT) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o CONJUNCT1)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})}`;
    `\P. standard_local_character (k:A ring) P (weil_polar (theta_weil_local
        (k,m:A ring) P) (semilocal_idele (k,m) I P x) (semilocal_idele (k,m) I
        P (ring_0 (infinite_adele_ring m),y)))`;
    `\P. standard_local_character (k:A ring) P (weil_polar (theta_weil_local
        (k,m:A ring) P) (semilocal_idele (k,m) I P x) (semilocal_idele (k,m) I
        P (ring_0 (infinite_adele_ring m),y')))`]
   TWFN_CPRODUCT_FINITE_SUPPORT_MUL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    TWFN_FIBRE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TWFN_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (twfn_at_prime TWFN_POLAR_FACTS)) THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[TWFN_ADELE_COMPONENT]);;

let TWFN_CHI_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ x IN ring_carrier(adele_ring m)
        ==> continuous_map (finite_adele_topology (ring_of_integers
            m),euclidean) (\y. standard_adelic_character k (ring_0
            (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub
            (adele_ring k) (idelic_norm (k,m) I (ring_add (adele_ring m) x
            (ring_0 (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
            (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y. standard_adelic_character k (ring_0 (infinite_adele_ring
       k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k) (idelic_norm
       (k,m:A ring) I (ring_add (adele_ring m) x (ring_0 (infinite_adele_ring
       m),y))) (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
       (infinite_adele_ring m),y))))) =
    standard_adelic_character (k:A ring) o
    (\y. (ring_0 (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub
        (adele_ring k) (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
        (infinite_adele_ring m),y))) (idelic_norm (k,m) I x)) (idelic_norm
        (k,m) I (ring_0 (infinite_adele_ring m),y)))))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(SPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
    ASM_REWRITE_TAC[adelic_additive_character] THEN SIMP_TAC[]] THEN
  REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    REWRITE_TAC[REWRITE_RULE[topological_ring]
                 TOPOLOGICAL_RING_INFINITE_ADELE_RING; RING_0];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_SND_OF THEN
  EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
  REWRITE_TAC[GSYM adele_topology] THEN
  SUBGOAL_THEN
   `continuous_map (adele_topology (m:A ring),adele_topology (k:A ring))
                   (idelic_norm (k,m) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
      CONTINUOUS_MAP_IDELIC_NORM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (finite_adele_topology (ring_of_integers m),adele_topology
       (m:A ring)) (\y. (ring_0 (infinite_adele_ring m),y))`
  ASSUME_TAC THENL
   [REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
                CONTINUOUS_MAP_ID] THEN
    DISJ2_TAC THEN
    REWRITE_TAC[REWRITE_RULE[topological_ring]
                 TOPOLOGICAL_RING_INFINITE_ADELE_RING; RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (finite_adele_topology (ring_of_integers m),adele_topology
       (m:A ring))
                   (\y. ring_add (adele_ring m) x (ring_0 (infinite_adele_ring
                       m),y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING; CONTINUOUS_MAP_CONST;
                 TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (finite_adele_topology (ring_of_integers m),adele_topology
       (k:A ring))
      (\y. idelic_norm (k,m:A ring) I (ring_0 (infinite_adele_ring m),y)) /\
    continuous_map (finite_adele_topology (ring_of_integers m),adele_topology
        (k:A ring))
      (\y. idelic_norm (k,m:A ring) I (ring_add (adele_ring m) x (ring_0
          (infinite_adele_ring m),y))) /\
    continuous_map (finite_adele_topology (ring_of_integers m),adele_topology
        (k:A ring))
      (\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool. idelic_norm (k,m:A
          ring) I x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`finite_adele_topology (ring_of_integers (m:A ring))`; `adele_topology
           (m:A ring)`; `adele_topology (k:A ring)`;
        `\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool. (ring_0
            (infinite_adele_ring (m:A ring)),y)`; `idelic_norm (k:A ring,m:A
            ring) I`]
       TWFN_CONTINUOUS_MAP_COMPOSE_LAMBDA) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`finite_adele_topology (ring_of_integers (m:A ring))`; `adele_topology
           (m:A ring)`; `adele_topology (k:A ring)`;
        `\y:(A->bool)->(num->A->bool)#(num->A->bool)->bool. ring_add
            (adele_ring (m:A ring)) x (ring_0 (infinite_adele_ring m),y)`;
        `idelic_norm (k:A ring,m:A ring) I`]
       TWFN_CONTINUOUS_MAP_COMPOSE_LAMBDA) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
      ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; TWFN_IDELIC_NORM_CARRIER]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_ADELE_RING]);;

(* ------------------------------------------------------------------------- *)
(* Linearity in one component: if the function of the family at one prime    *)
(* P0 is a finite linear combination of functions g a of the local space,    *)
(* and the identity "the Weyl side = c * the integral" holds (with           *)
(* integrability) for the families with g a at P0, then it holds for the     *)
(* family.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TWFN_LINEAR_STEP = prove
 (`!(k:A ring) (m:A ring) nu c
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     P0 (t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool) cf
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
            m))) (finite_adele_topology (ring_of_integers m)) nu /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            weil_schwartz (theta_weil_local (k,m) P) (fam P)) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(fam P = theta_weil_ind (k,m) P)} /\
            prime_ideal (ring_of_integers k) P0 /\ ~(P0 = {ring_0 k}) /\
            FINITE t /\
        (!a. a IN t ==> weil_schwartz (theta_weil_local (k,m) P0) (g a)) /\
        fam P0 = (\x. vsum t (\a. cf a * g a x))
        ==> (!a fam'. a IN t /\
                      (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                          {ring_0 k})
                           ==> fam' P = if P = P0 then g a else fam P)
                      ==> (!x. x IN ring_carrier(adele_ring m) ==>
                      measure_integrable nu (\y. theta_weil_fam_ev (k,m) fam'
                          (ring_0 (infinite_adele_ring m),y) *
                          standard_adelic_character k (ring_0
                          (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                          (ring_sub (adele_ring k) (idelic_norm (k,m) I
                          (ring_add (adele_ring m) x (ring_0
                          (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                          (idelic_norm (k,m) I (ring_0 (infinite_adele_ring
                          m),y))))) /\ cproduct {P | prime_ideal
                          (ring_of_integers k) P /\ ~(P =
                          {ring_0 k})} (\P. weil_w (theta_weil_local (k,m) P)
                          (fam' P) (semilocal_idele (k,m) I P x)) =
                          c * measure_integral nu (\y. theta_weil_fam_ev (k,m)
                          fam' (ring_0 (infinite_adele_ring m),y) *
                          standard_adelic_character k (ring_0
                          (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                          (ring_sub (adele_ring k) (idelic_norm (k,m) I
                          (ring_add (adele_ring m) x (ring_0
                          (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                          (idelic_norm (k,m) I (ring_0 (infinite_adele_ring
                          m),y)))))))
            ==> (!x. x IN ring_carrier(adele_ring m) ==>
            measure_integrable nu (\y. theta_weil_fam_ev (k,m) fam (ring_0
                (infinite_adele_ring m),y) * standard_adelic_character k
                (ring_0 (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                (ring_sub (adele_ring k) (idelic_norm (k,m) I (ring_add
                (adele_ring m) x (ring_0 (infinite_adele_ring m),y)))
                (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
                (infinite_adele_ring m),y))))) /\
                cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} (\P. weil_w (theta_weil_local (k,m) P) (fam P)
                (semilocal_idele (k,m) I P x)) =
                c * measure_integral nu (\y. theta_weil_fam_ev (k,m) fam
                (ring_0 (infinite_adele_ring m),y) * standard_adelic_character
                k (ring_0 (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                (ring_sub (adele_ring k) (idelic_norm (k,m) I (ring_add
                (adele_ring m) x (ring_0 (infinite_adele_ring m),y)))
                (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
                (infinite_adele_ring m),y))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TWFN_HAAR_MEASURE_CARRIER) THEN
  SUBGOAL_THEN
   `!a x. a IN t /\ x IN ring_carrier(adele_ring (m:A ring))
          ==> measure_integrable nu
                (\y. theta_weil_fam_ev (k:A ring,m) (\P. if P =
                    P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
                    a
                              else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                                  P) (ring_0 (infinite_adele_ring m),y) *
                     standard_adelic_character k (ring_0 (infinite_adele_ring
                         k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring
                         k) (idelic_norm (k,m) I (ring_add (adele_ring m) x
                         (ring_0 (infinite_adele_ring m),y))) (idelic_norm
                         (k,m) I x)) (idelic_norm (k,m) I (ring_0
                         (infinite_adele_ring m),y))))) /\
              cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                  {ring_0 k})}
                (\P. weil_w (theta_weil_local (k,m) P) (if P =
                    P0 then g a else fam P)
                            (semilocal_idele (k,m) I P x)) =
              c * measure_integral nu
                    (\y. theta_weil_fam_ev (k,m) (\P. if P =
                        P0 then g a else fam P) (ring_0 (infinite_adele_ring
                        m),y) *
                         standard_adelic_character k (ring_0
                             (infinite_adele_ring k),SND(ring_sub (adele_ring
                             k) (ring_sub (adele_ring k) (idelic_norm (k,m) I
                             (ring_add (adele_ring m) x (ring_0
                             (infinite_adele_ring m),y))) (idelic_norm (k,m) I
                             x)) (idelic_norm (k,m) I (ring_0
                             (infinite_adele_ring m),y)))))`
  (LABEL_TAC "q") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "hyp" (MP_TAC o SPECL
     [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `\P. if P = P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
          a
           else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
               P`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`)
        THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a y. y IN ring_carrier(finite_adele_ring (ring_of_integers (m:A ring)))
          ==> theta_weil_fam_ev (k:A ring,m) (\P. if P =
              P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
              a
                       else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                           P) (ring_0 (infinite_adele_ring m),y) =
              g a (semilocal_idele (k,m) I P0 (ring_0 (infinite_adele_ring
                  m),y)) *
              cproduct ({P | prime_ideal (ring_of_integers k) P /\ ~(P =
                  {ring_0 k})} DELETE P0) (\P. fam P (semilocal_idele (k,m) I P
                  (ring_0 (infinite_adele_ring m),y)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `\P. if P = P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
          a
           else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
               P`;
      `P0:A->bool`; `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
          TWFN_EV_SPLIT) THEN
    ASM_SIMP_TAC[TWFN_FAMILY_UPDATE] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. x IN ring_carrier(adele_ring (m:A ring))
          ==> cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 k})}
                (\P. weil_w (theta_weil_local (k,m) P)
                       (if P = P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
                           a
                        else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                            P)
                       (semilocal_idele (k,m) I P x)) =
              weil_w (theta_weil_local (k,m) P0) (g a) (semilocal_idele (k,m) I
                  P0 x) *
              cproduct ({P | prime_ideal (ring_of_integers k) P /\ ~(P =
                  {ring_0 k})} DELETE P0)
                       (\P. weil_w (theta_weil_local (k,m) P) (fam P)
                           (semilocal_idele (k,m) I P x))`
  (LABEL_TAC "tw") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `\P. if P = P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
          a
           else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
               P`;
      `P0:A->bool`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
          TWFN_TW_SPLIT) THEN
    ASM_SIMP_TAC[TWFN_FAMILY_UPDATE] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_w (theta_weil_local (k:A ring,m:A ring) P0)
      (\x. vsum t (\a. cf a *
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
          a x)) =
    (\x. vsum t (\a. cf a * weil_w (theta_weil_local (k,m) P0) (g a) x))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P0:A->bool`] TWFN_LOCAL_DATUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `P0:A->bool`; `additive_character_level
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         P0),adic_completion_abs (ring_of_integers k) P0,theta_weil_unif k P0)
         (standard_local_character k P0)`; `product_topology (prime_fibre (k:A
         ring,m:A ring) I P0) (\Q. adic_completion_field_topology
         (ring_of_integers m) Q)`;
      `t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
          `cf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
 `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex`]
     (twfn_at_prime TWFN_WEYL_VSUM)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC
   `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
      THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN t
        ==> measure_integrable nu
              (\y. cf a *
                   theta_weil_fam_ev (k:A ring,m:A ring) (\P. if P =
                       P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
                       a
                            else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                                P) (ring_0 (infinite_adele_ring m),y) *
                   standard_adelic_character k (ring_0 (infinite_adele_ring
                       k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                       (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
                       (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                       (idelic_norm (k,m) I (ring_0 (infinite_adele_ring
                       m),y))))) /\
            measure_integral nu
              (\y. cf a *
                   theta_weil_fam_ev (k,m) (\P. if P =
                       P0 then g a else fam P) (ring_0 (infinite_adele_ring
                       m),y) *
                   standard_adelic_character k (ring_0 (infinite_adele_ring
                       k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                       (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
                       (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                       (idelic_norm (k,m) I (ring_0 (infinite_adele_ring
                       m),y))))) =
            cf a *
            measure_integral nu
              (\y. theta_weil_fam_ev (k,m) (\P. if P =
                  P0 then g a else fam P) (ring_0 (infinite_adele_ring m),y) *
                   standard_adelic_character k (ring_0 (infinite_adele_ring
                       k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                       (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
                       (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                       (idelic_norm (k,m) I (ring_0 (infinite_adele_ring
                       m),y)))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
       DISCH_TAC THEN
    MP_TAC(ISPECL
     [`nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
      `\y. theta_weil_fam_ev (k:A ring,m:A ring) (\P. if P =
          P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
          a
                    else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        P) (ring_0 (infinite_adele_ring m),y) *
           standard_adelic_character k (ring_0 (infinite_adele_ring
               k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
               (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
               (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
               (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y))))`;
      `(cf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a`]
          MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    twfn_spec_tac "q" [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
        THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `\a y. (cf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a *
           theta_weil_fam_ev (k:A ring,m:A ring) (\P. if P =
               P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
               a
                    else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                        P) (ring_0 (infinite_adele_ring m),y) *
           standard_adelic_character k (ring_0 (infinite_adele_ring
               k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
               (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
               (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
               (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y))))`;
    `t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`]
        MEASURE_INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `\y. theta_weil_fam_ev (k:A ring,m:A ring) fam (ring_0 (infinite_adele_ring
        m),y) * standard_adelic_character k (ring_0 (infinite_adele_ring
        k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k) (idelic_norm
        (k,m) I (ring_add (adele_ring m) x (ring_0 (infinite_adele_ring m),y)))
        (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
        (infinite_adele_ring m),y))))`;
    `\y. vsum t
          (\a. (cf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a
              *
               theta_weil_fam_ev (k:A ring,m:A ring) (\P. if P =
                   P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
                   a
                        else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                            P) (ring_0 (infinite_adele_ring m),y) *
               standard_adelic_character k (ring_0 (infinite_adele_ring
                   k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                   (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
                   (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                   (idelic_norm (k,m) I (ring_0 (infinite_adele_ring
                   m),y)))))`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC
       `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
         `P0:A->bool`; `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     TWFN_EV_SPLIT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
         `cf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `\a.
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
          a (semilocal_idele (k:A ring,m:A ring) I P0 (ring_0
          (infinite_adele_ring m),y))`;
      `cproduct ({P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
          {ring_0 k})} DELETE P0) (\P.
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
          P (semilocal_idele (k,m:A ring) I P (ring_0 (infinite_adele_ring
          m),y))) *
       standard_adelic_character k (ring_0 (infinite_adele_ring k),SND(ring_sub
           (adele_ring k) (ring_sub (adele_ring k) (idelic_norm (k,m) I
           (ring_add (adele_ring m) x (ring_0 (infinite_adele_ring m),y)))
           (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
           (infinite_adele_ring m),y))))`] TWFN_VSUM_COMPLEX_MUL3) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
       `P0:A->bool`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TWFN_TW_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
       `cf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\a. weil_w (theta_weil_local (k:A ring,m:A ring) P0)
 ((g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
        a) (semilocal_idele (k,m) I P0 x)`;
    `cproduct ({P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
        {ring_0 k})} DELETE P0)
              (\P. weil_w (theta_weil_local (k,m:A ring) P)
    ((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                  P) (semilocal_idele (k,m) I P x))`]
   TWFN_VSUM_COMPLEX_MUL3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!a. a IN t
        ==> cf a *
            weil_w (theta_weil_local (k:A ring,m:A ring) P0)
 ((g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
                a) (semilocal_idele (k,m) I P0 x) *
            cproduct ({P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} DELETE P0)
                     (\P. weil_w (theta_weil_local (k,m) P)
    ((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                         P) (semilocal_idele (k,m) I P x)) =
            c * cf a *
            measure_integral nu
              (\y. theta_weil_fam_ev (k,m) (\P. if P =
                  P0 then g a else fam P) (ring_0 (infinite_adele_ring m),y) *
                   standard_adelic_character k (ring_0 (infinite_adele_ring
                       k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                       (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
                       (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                       (idelic_norm (k,m) I (ring_0 (infinite_adele_ring
                       m),y)))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
       DISCH_TAC THEN
    twfn_spec_tac "tw" [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
        THEN
    DISCH_THEN(fun th ->
      twfn_spec_tac "q" [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
          THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum t
     (\a. c * (cf:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a
         *
          measure_integral nu
            (\y. theta_weil_fam_ev (k:A ring,m:A ring) (\P. if P =
                P0 then
 (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->((A->bool)->(num->A->
  bool)#(num->A->bool)->bool)->complex)
                a
                          else
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
                              P) (ring_0 (infinite_adele_ring m),y) *
                 standard_adelic_character k (ring_0 (infinite_adele_ring
                     k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
                     (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
                     (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
                     (idelic_norm (k,m) I (ring_0 (infinite_adele_ring
                     m),y))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Local facts at a prime in the form used below.                            *)
(* ------------------------------------------------------------------------- *)

let twfn_label_tac ls : tactic =
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    if length cs <> length ls then failwith "twfn_label_tac"
    else MAP_EVERY (fun (l,c) -> LABEL_TAC l c) (zip ls cs));;

let TWFN_BALL_SUBGROUP = prove
 (`!(k:A ring) (m:A ring) P j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_0(completion_fibre (k,m) I P) IN weil_ball (theta_weil_local
            (k,m) P) j /\
            (!u. u IN weil_ball (theta_weil_local (k,m) P) j
                 ==> ring_neg (completion_fibre (k,m) I P) u IN weil_ball
                     (theta_weil_local (k,m) P) j) /\
            (!u v. u IN weil_ball (theta_weil_local (k,m) P) j /\
            v IN weil_ball (theta_weil_local (k,m) P) j
                   ==> ring_add (completion_fibre (k,m) I P) u v IN weil_ball
                       (theta_weil_local (k,m) P) j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP TWFN_LOCAL_DATUM) THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:int` o CONJUNCT1 o
    MATCH_MP (twfn_at_prime WEIL_BALL_LATTICE)) THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN SIMP_TAC[]);;

let TWFN_DUAL_AT = twfn_at_prime(prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu s y.
        y IN weil_dual (k,l,h,nv,p0,psi,mu) s <=>
        y IN ring_carrier l /\ !x. x IN s ==>
        psi(weil_polar (k,l,h,nv,p0,psi,mu) x y) = Cx(&1)`,
  REWRITE_TAC[weil_dual; IN_ELIM_THM]));;

let TWFN_POLAR_AT = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (!u v. u IN ring_carrier(completion_fibre (k,m) I P) /\
        v IN ring_carrier(completion_fibre (k,m) I P)
                   ==> weil_polar (theta_weil_local (k,m) P) u v =
                       weil_polar (theta_weil_local (k,m) P) v u) /\
            (!u. u IN ring_carrier(completion_fibre (k,m) I P)
                 ==> standard_local_character k P (weil_polar (theta_weil_local
                     (k,m) P) u (ring_0(completion_fibre (k,m) I P))) =
                     Cx(&1) /\
                     standard_local_character k P (weil_polar (theta_weil_local
                         (k,m) P) (ring_0(completion_fibre (k,m) I P)) u) =
                     Cx(&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP TWFN_LOCAL_DATUM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (twfn_at_prime TWFN_POLAR_FACTS)) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    CONJ_TAC THENL
     [MESON_TAC[el 1 cs];
      ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 2 cs) THEN ASM_SIMP_TAC[]]));;

let TWFN_GAMMA_MEASURE_NONZERO = prove
 (`!(k:A ring) (m:A ring) P j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ~(weil_gamma (theta_weil_local (k,m) P) *
              Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
                  (theta_weil_local (k,m) P) j)) = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TWFN_LOCAL_DATUM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       P),adic_completion_abs (ring_of_integers k) P,theta_weil_unif k P)
       (standard_local_character k P)`; `product_topology (prime_fibre (k:A
       ring,m:A ring) I P) (\Q. adic_completion_field_topology
       (ring_of_integers m) Q)`]
   (twfn_at_prime WEIL_GAMMA_ETA)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (twfn_at_prime WEIL_BALL_LATTICE)) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MP_TAC(SPEC `j:int` (el 9 cs)) THEN MP_TAC(el 10 cs)) THEN
  DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM; CX_INJ] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> t = `Cx(&0)`)) (concl th))) THEN
    REWRITE_TAC[COMPLEX_NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_ZPOW_LT THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = "weil_datum"))
        (concl th))) THEN
  REWRITE_TAC[theta_weil_local; weil_datum] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Families of coset indicators: fam P is the indicator of the coset a P +   *)
(* ball (j P) at every nonzero prime P, with a P = 0 and j P = 0 at almost   *)
(* all P. The value of the family at a finite adele y is the indicator of    *)
(* the set C of the y with component in a P + ball (j P) for all P; C is     *)
(* open and compact, and it is a coset e + L of the subgroup L of the y      *)
(* with all components in the balls.                                         *)
(* ------------------------------------------------------------------------- *)

let TWFN_COSET_FAMILY_SPACE = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     a j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        a P IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
            (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
            ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
            &0)} ==> (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) ==> weil_schwartz (theta_weil_local (k,m) P) (fam
            P)) /\ FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(fam P = theta_weil_ind (k,m) P)}`,
  REPEAT GEN_TAC THEN twfn_label_tac ["nk";"nm";"hom";"deg";"cos";"fin"] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    twfn_spec_tac "cos" [`P:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TWFN_LOCAL_DATUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (twfn_at_prime WEIL_SCHWARTZ_INDICATOR)) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
           ~((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
               ring_0(completion_fibre (k,m:A ring) I P) /\
             (j:(A->bool)->int) P = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    twfn_spec_tac "cos" [`P:A->bool`] THEN
    ASM_REWRITE_TAC[TWFN_COSET_ZERO_IND] THEN SIMP_TAC[]]);;

let TWFN_COSET_FAMILY_EV = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     a j y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        a P IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
            (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
            ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
            &0)} /\ y IN ring_carrier(finite_adele_ring (ring_of_integers m))
        ==> theta_weil_fam_ev (k,m) fam (ring_0 (infinite_adele_ring m),y) =
            if y IN {y | y IN ring_carrier(finite_adele_ring (ring_of_integers
            m)) /\ !P. prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) ==> ring_sub (completion_fibre (k,m) I P)
            (semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y)) (a
            P) IN weil_ball (theta_weil_local (k,m) P) (j P)} then Cx(&1) else
            Cx(&0)`,
  REPEAT GEN_TAC THEN
  twfn_label_tac ["nk";"nm";"hom";"deg";"cos";"fin";"y"] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                    `j:(A->bool)->int`]
    TWFN_COSET_FAMILY_SPACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    TWFN_EV_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==>
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
            P (semilocal_idele (k,m:A ring) I P (ring_0 (infinite_adele_ring
            m),y)) =
            if ring_sub (completion_fibre (k,m) I P) (semilocal_idele (k,m) I P
                (ring_0 (infinite_adele_ring m),y)) (a P) IN
               weil_ball (theta_weil_local (k,m) P) (j P)
            then Cx(&1) else Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    twfn_spec_tac "cos" [`P:A->bool`] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[TWFN_FIBRE_COMPONENT];
    ALL_TAC] THEN
  REWRITE_TAC[theta_weil_fam_ev; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ_1 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC TWFN_CPRODUCT_FINITE_SUPPORT_ZERO THEN
    EXISTS_TAC `P0:A->bool` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ASM_SIMP_TAC[]]);;

let TWFN_COSET_FAMILY_OPEN_COMPACT = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     a j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        a P IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
            (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
            ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
            &0)}
        ==> open_in (finite_adele_topology (ring_of_integers m)) ({y | y IN
            ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            ring_sub (completion_fibre (k,m) I P) (semilocal_idele (k,m) I P
            (ring_0 (infinite_adele_ring m),y)) (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P)}) /\
            compact_in (finite_adele_topology (ring_of_integers m)) ({y | y IN
            ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            ring_sub (completion_fibre (k,m) I P) (semilocal_idele (k,m) I P
            (ring_0 (infinite_adele_ring m),y)) (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P)})`,
  REPEAT GEN_TAC THEN
  twfn_label_tac ["nk";"nm";"hom";"deg";"cos";"fin"] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                    `j:(A->bool)->int`]
    TWFN_COSET_FAMILY_SPACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace(finite_adele_topology (ring_of_integers (m:A ring))) =
      ring_carrier(finite_adele_ring (ring_of_integers m))` ASSUME_TAC THENL
   [MATCH_MP_TAC TOPSPACE_FINITE_ADELE_TOPOLOGY THEN
    MATCH_MP_TAC DEDEKIND_RING_OF_INTEGERS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `\v:A->real. (Cx(&0),&1,&1)`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   THETA_WEIL_FAM_SCHWARTZ_BRUHAT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [schwartz_bruhat] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `{Cx(&1)}` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `{Cx(&0)}` (CONJUNCT1 th)) THEN
    MP_TAC(CONJUNCT2 th)) THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(finite_adele_ring (ring_of_integers (m:A ring))) /\
   ~(theta_weil_fam_ev (k:A ring,m) fam (ring_0 (infinite_adele_ring m),x) =
       Cx(&0))} = {y | y IN ring_carrier(finite_adele_ring (ring_of_integers
       m)) /\ !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
       ring_sub (completion_fibre (k,m) I P) (semilocal_idele (k,m) I P (ring_0
       (infinite_adele_ring m),y)) (a P) IN weil_ball (theta_weil_local (k,m)
       P) (j P)} /\
    {x | x IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
    theta_weil_fam_ev (k,m) fam (ring_0 (infinite_adele_ring m),x) IN
        {Cx(&0)}} =
    ring_carrier(finite_adele_ring (ring_of_integers m)) DIFF {y | y IN
        ring_carrier(finite_adele_ring (ring_of_integers m)) /\
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        ring_sub (completion_fibre (k,m) I P) (semilocal_idele (k,m) I P
        (ring_0 (infinite_adele_ring m),y)) (a P) IN weil_ball
        (theta_weil_local (k,m) P) (j P)} /\
    {x | x IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
    theta_weil_fam_ev (k,m) fam (ring_0 (infinite_adele_ring m),x) IN
        {Cx(&1)}} = {y | y IN ring_carrier(finite_adele_ring (ring_of_integers
        m)) /\ !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        ring_sub (completion_fibre (k,m) I P) (semilocal_idele (k,m) I P
        (ring_0 (infinite_adele_ring m),y)) (a P) IN weil_ball
        (theta_weil_local (k,m) P) (j P)}`
  (REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THENL
   [REPEAT CONJ_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN
    REWRITE_TAC[IN_DIFF; IN_SING] THEN
    ASM_CASES_TAC `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier(finite_adele_ring (ring_of_integers (m:A ring)))` THEN
    ASM_REWRITE_TAC[] THEN
    (MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                 `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                       `j:(A->bool)->int`;
                       `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
       TWFN_COSET_FAMILY_EV) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
     COND_CASES_TAC THEN REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] ORELSE
     ASM_REWRITE_TAC[IN_ELIM_THM]);
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `finite_adele_topology (ring_of_integers (m:A ring)) closure_of {y
      | y IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
      !P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) ==>
      ring_sub (completion_fibre (k,m) I P) (semilocal_idele (k,m) I P (ring_0
      (infinite_adele_ring m),y)) (a P) IN weil_ball (theta_weil_local (k,m) P)
      (j P)}` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CLOSURE_OF_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ASM_REWRITE_TAC[closed_in] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]]);;

let TWFN_BALL_FAMILY_SUBGROUP = prove
 (`!(k:A ring) (m:A ring) j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 ==>
        {y | y IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
            weil_ball (theta_weil_local (k,m) P) (j P)} subgroup_of
            ring_additive_group(finite_adele_ring (ring_of_integers m))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM;
              RING_0] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TWFN_FIBRE_COMPONENT; TWFN_BALL_SUBGROUP];
    X_GEN_TAC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TWFN_FIBRE_COMPONENT; TWFN_BALL_SUBGROUP];
    MAP_EVERY X_GEN_TAC [`y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TWFN_FIBRE_COMPONENT; TWFN_BALL_SUBGROUP]]);;

let TWFN_BALL_INTS = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) ==> ring_0(completion_fibre (k,m) I P) IN
            cartesian_product (prime_fibre (k,m) I P) (\Q. IMAGE
            (ring_fractionate (adic_completion_ring (ring_of_integers m) Q) {b
            | ring_regular (adic_completion_ring (ring_of_integers m) Q) b})
            (ring_carrier(adic_completion_ring (ring_of_integers m) Q)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP THETA_WEIL_LOCAL_DATUM) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(el 7 (CONJUNCTS th))]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP TWFN_BALL_SUBGROUP th]));;

let TWFN_COSET_FAMILY_TRANSLATE = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     a j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        a P IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
            (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
            ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
            &0)}
        ==> ?e. e IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
                (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                    {ring_0 k}) ==> semilocal_idele (k,m) I P (ring_0
                    (infinite_adele_ring m),e) = a P) /\
                {y | y IN ring_carrier(finite_adele_ring (ring_of_integers
                    m)) /\ !P. prime_ideal (ring_of_integers k) P /\ ~(P =
                    {ring_0 k}) ==> ring_sub (completion_fibre (k,m) I P)
                    (semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring
                    m),y)) (a P) IN weil_ball (theta_weil_local (k,m) P) (j
                    P)} = IMAGE (ring_add (finite_adele_ring (ring_of_integers
                    m)) e) ({y | y IN ring_carrier(finite_adele_ring
                    (ring_of_integers m)) /\
                    !P. prime_ideal (ring_of_integers k) P /\ ~(P =
                    {ring_0 k}) ==> semilocal_idele (k,m) I P (ring_0
                    (infinite_adele_ring m),y) IN weil_ball (theta_weil_local
                    (k,m) P) (j P)})`,
  REPEAT GEN_TAC THEN
  twfn_label_tac ["nk";"nm";"hom";"deg";"cos";"fin"] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) ==>
   (a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
       ring_carrier(completion_fibre (k,m:A ring) I P)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN twfn_spec_tac "cos" [`P:A->bool`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`;
      `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    TWFN_FINITE_ADELE_FROM_FIBRES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
           ~((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
               ring_0(completion_fibre (k,m:A ring) I P) /\
             (j:(A->bool)->int) P = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC TWFN_BALL_INTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  SUBGOAL_THEN `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) ==> semilocal_idele (k,m:A ring) I P (ring_0
      (infinite_adele_ring m),e) =
      (a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[semilocal_idele]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
      X_GEN_TAC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  REWRITE_TAC[IN_IMAGE] THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `ring_sub (finite_adele_ring (ring_of_integers
       (m:A ring))) y e` THEN
    ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE
       `ring_add r e (ring_sub r y e) = (y:B)`) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[TWFN_FIBRE_COMPONENT]];
    DISCH_THEN(X_CHOOSE_THEN `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TWFN_FIBRE_COMPONENT] THEN
    SUBGOAL_THEN
     `ring_sub (completion_fibre (k:A ring,m:A ring) I P) (ring_add
         (completion_fibre (k,m) I P)
         ((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
                                   (semilocal_idele (k,m) I P (ring_0
                                       (infinite_adele_ring m),z))) (a P) =
                                       semilocal_idele (k,m) I P (ring_0
                                       (infinite_adele_ring m),z)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_add r a z) a = (z:B)`) THEN
      ASM_SIMP_TAC[TWFN_FIBRE_COMPONENT];
      ASM_SIMP_TAC[]]]);;

let TWFN_BALL_FAMILY_TOPOLOGY = prove
 (`!(k:A ring) (m:A ring) j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(j P = &0)}
        ==> open_in (finite_adele_topology (ring_of_integers m)) ({y | y IN
            ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
            weil_ball (theta_weil_local (k,m) P) (j P)}) /\
            compact_in (finite_adele_topology (ring_of_integers m)) ({y | y IN
            ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
            weil_ball (theta_weil_local (k,m) P) (j P)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `\P. (\x. if x IN ring_carrier(completion_fibre
       (k:A ring,m:A ring) I P) /\ ring_sub (completion_fibre (k,m) I P) x
       (ring_0(completion_fibre (k,m) I P)) IN weil_ball (theta_weil_local
       (k,m) P) (j P) then Cx(&1) else Cx(&0))`;
    `\P. ring_0(completion_fibre (k:A ring,m:A ring) I P)`; `j:(A->bool)->int`]
   TWFN_COSET_FAMILY_OPEN_COMPACT) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  SUBGOAL_THEN `{y | y IN ring_carrier(finite_adele_ring (ring_of_integers (m:A
      ring))) /\ !P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) ==> ring_sub (completion_fibre (k,m) I P) (semilocal_idele
      (k,m) I P (ring_0 (infinite_adele_ring m),y)) (ring_0(completion_fibre
      (k,m) I P)) IN weil_ball (theta_weil_local (k,m) P) (j P)} =
      {y | y IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
      !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
      semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN weil_ball
      (theta_weil_local (k,m) P) (j P)}` SUBST1_TAC THENL
   [ALL_TAC; SIMP_TAC[]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  ASM_CASES_TAC `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(finite_adele_ring (ring_of_integers (m:A ring)))` THEN
      ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN
  ASM_SIMP_TAC[TWFN_FIBRE_COMPONENT; RING_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The character y |-> psi(0,B(x,y)) is trivial on L exactly when every      *)
(* component of x is in the dual of the ball at its prime.                   *)
(* ------------------------------------------------------------------------- *)

let TWFN_CHARACTER_TRIVIAL_DUAL = prove
 (`!(k:A ring) (m:A ring) j x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ x IN ring_carrier(adele_ring m)
        ==> ((!z. z IN {y | y IN ring_carrier(finite_adele_ring
            (ring_of_integers m)) /\ !P. prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k}) ==> semilocal_idele (k,m) I P (ring_0
            (infinite_adele_ring m),y) IN weil_ball (theta_weil_local (k,m) P)
            (j P)} ==> standard_adelic_character k (ring_0 (infinite_adele_ring
            k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k)
            (idelic_norm (k,m) I (ring_add (adele_ring m) x (ring_0
            (infinite_adele_ring m),z))) (idelic_norm (k,m) I x)) (idelic_norm
            (k,m) I (ring_0 (infinite_adele_ring m),z)))) = Cx(&1)) <=>
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            semilocal_idele (k,m) I P x IN weil_dual (theta_weil_local (k,m) P)
            (weil_ball (theta_weil_local (k,m) P) (j P))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "triv") THEN
    X_GEN_TAC `P0:A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[TWFN_DUAL_AT] THEN ASM_SIMP_TAC[TWFN_ADELE_COMPONENT] THEN
    X_GEN_TAC `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        DISCH_TAC THEN
    SUBGOAL_THEN `(u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier(completion_fibre (k:A ring,m:A ring) I P0)`
        ASSUME_TAC THENL
     [ASM_SMT_TAC[TWFN_BALL_CARRIER_AT]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `\P. if P = P0 then (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          else ring_0(completion_fibre (k:A ring,m:A ring) I P)`]
     TWFN_FINITE_ADELE_FROM_FIBRES) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[RING_0];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P0:A->bool}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
        X_GEN_TAC `P:A->bool` THEN
        ASM_CASES_TAC `P:A->bool = P0` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
        STRIP_TAC THEN MATCH_MP_TAC TWFN_BALL_INTS THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
        STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
          ==> semilocal_idele (k,m:A ring) I P (ring_0 (infinite_adele_ring
              m),y) = if P = P0 then
              (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) else
              ring_0(completion_fibre (k,m) I P)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[semilocal_idele]; ALL_TAC] THEN
    REMOVE_THEN "triv" (MP_TAC o SPEC
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[TWFN_BALL_SUBGROUP];
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      TWFN_CHI_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL
     [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})}`;
      `\P. standard_local_character (k:A ring) P (weil_polar (theta_weil_local
          (k,m:A ring) P) (semilocal_idele (k,m) I P x) (semilocal_idele (k,m)
          I P (ring_0 (infinite_adele_ring m),y)))`;
      `P0:A->bool`] TWFN_CPRODUCT_FINITE_SUPPORT_SPLIT) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `cproduct ({P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
         {ring_0 k})} DELETE P0)
        (\P. standard_local_character k P (weil_polar (theta_weil_local (k,m:A
            ring) P) (semilocal_idele (k,m) I P x) (semilocal_idele (k,m) I P
            (ring_0 (infinite_adele_ring m),y)))) =
      Cx(&1)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `P:A->bool` THEN
      REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[TWFN_POLAR_AT; TWFN_ADELE_COMPONENT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P0:A->bool`] TWFN_POLAR_AT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[TWFN_ADELE_COMPONENT];
    DISCH_THEN(LABEL_TAC "dual") THEN
    X_GEN_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
        `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      TWFN_CHI_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    twfn_spec_tac "dual" [`P:A->bool`] THEN REWRITE_TAC[TWFN_DUAL_AT] THEN
    DISCH_THEN(MP_TAC o SPEC `semilocal_idele (k:A ring,m:A ring) I P (ring_0
        (infinite_adele_ring m),z)` o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TWFN_POLAR_AT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[TWFN_ADELE_COMPONENT; TWFN_FIBRE_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* The two sides for a family of coset indicators: the integral is the       *)
(* integral of the character over the coset e + L; the Weyl side is the      *)
(* product of the local transforms of weilfourier.ml (WEIL_COSET_TRANSFORM). *)
(* ------------------------------------------------------------------------- *)

let TWFN_COSET_FAMILY_INTEGRAL = prove
 (`!(k:A ring) (m:A ring) nu
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     a j x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
            m))) (finite_adele_topology (ring_of_integers m)) nu /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            a P IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
            (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
            ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
            &0)} /\ x IN ring_carrier(adele_ring m)
        ==> measure_integrable nu (\y. theta_weil_fam_ev (k,m) fam (ring_0
            (infinite_adele_ring m),y) * standard_adelic_character k (ring_0
            (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub
            (adele_ring k) (idelic_norm (k,m) I (ring_add (adele_ring m) x
            (ring_0 (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
            (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y))))) /\
            measure_integral nu (\y. theta_weil_fam_ev (k,m) fam (ring_0
                (infinite_adele_ring m),y) * standard_adelic_character k
                (ring_0 (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                (ring_sub (adele_ring k) (idelic_norm (k,m) I (ring_add
                (adele_ring m) x (ring_0 (infinite_adele_ring m),y)))
                (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
                (infinite_adele_ring m),y))))) =
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} (\P. standard_local_character k P (weil_polar
                (theta_weil_local (k,m) P) (semilocal_idele (k,m) I P x) (a
                P))) *
            (if (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k}) ==> semilocal_idele (k,m) I P x IN weil_dual
                (theta_weil_local (k,m) P) (weil_ball (theta_weil_local (k,m)
                P) (j P))) then Cx(measure_value nu ({y | y IN
                ring_carrier(finite_adele_ring (ring_of_integers m)) /\
                !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
                semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
                weil_ball (theta_weil_local (k,m) P) (j P)})) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  twfn_label_tac ["nk";"nm";"hom";"deg";"haar";"cos";"fin";"x"] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                    `j:(A->bool)->int`]
    TWFN_COSET_FAMILY_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `j:(A->bool)->int`]
    TWFN_BALL_FAMILY_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `j:(A->bool)->int`]
    TWFN_BALL_FAMILY_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
           ~((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
               ring_0(completion_fibre (k,m:A ring) I P) /\
             (j:(A->bool)->int) P = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TWFN_HAAR_MEASURE_CARRIER) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring (ring_of_integers (m:A ring))`; `finite_adele_topology
       (ring_of_integers (m:A ring))`;
       `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`; `\y.
       standard_adelic_character (k:A ring) (ring_0 (infinite_adele_ring
       k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring k) (idelic_norm
       (k,m:A ring) I (ring_add (adele_ring m) x (ring_0 (infinite_adele_ring
       m),y))) (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
       (infinite_adele_ring m),y))))`;
    `{y | y IN ring_carrier(finite_adele_ring (ring_of_integers (m:A ring))) /\
    !P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) ==>
    semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN weil_ball
        (theta_weil_local (k,m) P) (j P)}`;
        `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        TWFN_CHARACTER_COSET_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC TWFN_CHI_ADD THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `m:A ring`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
          `x':(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        TWFN_CHI_PRODUCT) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC TWFN_CHI_CONTINUOUS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `j:(A->bool)->int`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TWFN_CHARACTER_TRIVIAL_DUAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `standard_adelic_character (k:A ring) (ring_0
      (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub (adele_ring
      k) (idelic_norm (k,m:A ring) I (ring_add (adele_ring m) x (ring_0
      (infinite_adele_ring m),e))) (idelic_norm (k,m) I x)) (idelic_norm (k,m)
      I (ring_0 (infinite_adele_ring m),e)))) =
      cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
      {ring_0 k})} (\P. standard_local_character k P (weil_polar
      (theta_weil_local (k,m) P) (semilocal_idele (k,m) I P x) (a P)))`
      SUBST1_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
       `e:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      TWFN_CHI_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(p' <=> p) /\ (i':complex) = i ==> p /\ i = v ==> p' /\ i' = v`) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                    `j:(A->bool)->int`;
                    `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    TWFN_COSET_FAMILY_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO]);;

let TWFN_COSET_FAMILY_WEYL = prove
 (`!(k:A ring) (m:A ring)
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     a j x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        a P IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
            (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
            ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
            &0)} /\ x IN ring_carrier(adele_ring m)
        ==> ~(cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
            Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
            (theta_weil_local (k,m) P) (j P)))) = Cx(&0)) /\
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} (\P. weil_w (theta_weil_local (k,m) P) (fam P)
                (semilocal_idele (k,m) I P x)) =
            (if (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k}) ==> semilocal_idele (k,m) I P x IN weil_dual
                (theta_weil_local (k,m) P) (weil_ball (theta_weil_local (k,m)
                P) (j P))) then cproduct {P | prime_ideal (ring_of_integers k)
                P /\ ~(P = {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m)
                P) * Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
                (theta_weil_local (k,m) P) (j P)))) else Cx(&0)) * cproduct {P
                | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} (\P. standard_local_character k P (weil_polar
                (theta_weil_local (k,m) P) (semilocal_idele (k,m) I P x) (a
                P)))`,
  REPEAT GEN_TAC THEN
  twfn_label_tac ["nk";"nm";"hom";"deg";"cos";"fin";"x"] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                    `j:(A->bool)->int`]
    TWFN_COSET_FAMILY_SPACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k}) /\
                ~(weil_gamma (theta_weil_local (k,m:A ring) P) *
                  Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
                      (theta_weil_local (k,m) P) (j P))) =
                  Cx(&1))}`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
     ~(P IN theta_weil_good (k,m))} UNION
      {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
               ring_0(completion_fibre (k,m:A ring) I P) /\
             (j:(A->bool)->int) P = &0)}` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TWFN_LOCAL_DATUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `product_topology
        (prime_fibre (k:A ring,m:A ring) I P) (\Q.
        adic_completion_field_topology (ring_of_integers m) Q)`]
     (twfn_at_prime WEIL_UNRAMIFIED_CONSTANTS)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o CONJUNCT1)) THEN
    REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k}) /\
                ~(standard_local_character k P (weil_polar (theta_weil_local
                    (k,m:A ring) P) (semilocal_idele (k,m) I P x)
                 ((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                                 P)) = Cx(&1))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
           ~((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
               ring_0(completion_fibre (k,m:A ring) I P) /\
             (j:(A->bool)->int) P = &0)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TWFN_POLAR_AT; TWFN_ADELE_COMPONENT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\P. weil_gamma (theta_weil_local (k:A ring,m:A ring) P) *
           Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
               (theta_weil_local (k,m) P) (j P)))`;
      `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
            ~(weil_gamma (theta_weil_local (k,m:A ring) P) *
              Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
                  (theta_weil_local (k,m) P) (j P))) =
              Cx(&1))}`;
      `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
          {ring_0 k})}`] CPRODUCT_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[TWFN_GAMMA_MEASURE_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> weil_w (theta_weil_local (k,m:A ring) P)
    ((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
            P) (semilocal_idele (k,m) I P x) =
            if semilocal_idele (k,m) I P x IN weil_dual (theta_weil_local (k,m)
                P) (weil_ball (theta_weil_local (k,m) P) (j P))
            then (weil_gamma (theta_weil_local (k,m) P) *
                  Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
                      (theta_weil_local (k,m) P) (j P)))) *
                 standard_local_character k P (weil_polar (theta_weil_local
                     (k,m) P) (semilocal_idele (k,m) I P x) (a P))
            else Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    twfn_spec_tac "cos" [`P:A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TWFN_LOCAL_DATUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `P:A->bool`; `additive_character_level
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
         P),adic_completion_abs (ring_of_integers k) P,theta_weil_unif k P)
         (standard_local_character k P)`; `product_topology (prime_fibre (k:A
         ring,m:A ring) I P) (\Q. adic_completion_field_topology
         (ring_of_integers m) Q)`;
      `(a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
          `(j:(A->bool)->int) P`]
     (twfn_at_prime WEIL_COSET_TRANSFORM)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k})} (\P. weil_w (theta_weil_local (k,m:A ring) P) (fam P)
       (semilocal_idele (k,m) I P x)) =
    cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
      (\P. if semilocal_idele (k,m) I P x IN weil_dual (theta_weil_local (k,m)
          P) (weil_ball (theta_weil_local (k,m) P) (j P))
           then (weil_gamma (theta_weil_local (k,m) P) *
                 Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
                     (theta_weil_local (k,m) P) (j P)))) *
                standard_local_character k P (weil_polar (theta_weil_local
                    (k,m) P) (semilocal_idele (k,m) I P x)
                 ((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                               P))
           else Cx(&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})}`;
      `\P. weil_gamma (theta_weil_local (k:A ring,m:A ring) P) *
           Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
               (theta_weil_local (k,m) P) (j P)))`;
      `\P. standard_local_character (k:A ring) P (weil_polar (theta_weil_local
          (k,m:A ring) P) (semilocal_idele (k,m) I P x)
                 ((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                          P))`]
     TWFN_CPRODUCT_FINITE_SUPPORT_MUL) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC TWFN_CPRODUCT_FINITE_SUPPORT_ZERO THEN
    EXISTS_TAC `P0:A->bool` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      TWFN_TW_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) P` THEN
        ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `P:A->bool = {ring_0 k}` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[]]);;

let TWFN_COSET_FAMILY = prove
 (`!(k:A ring) (m:A ring) nu
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     a j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
            m))) (finite_adele_topology (ring_of_integers m)) nu /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            a P IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
            (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
            ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
            &0)}
        ==> &0 < measure_value nu ({y | y IN ring_carrier(finite_adele_ring
            (ring_of_integers m)) /\ !P. prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k}) ==> semilocal_idele (k,m) I P (ring_0
            (infinite_adele_ring m),y) IN weil_ball (theta_weil_local (k,m) P)
            (j P)}) /\
            ~(cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
                Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
                (theta_weil_local (k,m) P) (j P)))) = Cx(&0)) /\
            (!x. x IN ring_carrier(adele_ring m) ==>
            measure_integrable nu (\y. theta_weil_fam_ev (k,m) fam (ring_0
                (infinite_adele_ring m),y) * standard_adelic_character k
                (ring_0 (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                (ring_sub (adele_ring k) (idelic_norm (k,m) I (ring_add
                (adele_ring m) x (ring_0 (infinite_adele_ring m),y)))
                (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
                (infinite_adele_ring m),y))))) /\
                cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} (\P. weil_w (theta_weil_local (k,m) P) (fam P)
                (semilocal_idele (k,m) I P x)) =
                (cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
                Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
                (theta_weil_local (k,m) P) (j P)))) / Cx(measure_value nu ({y |
                y IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
                !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
                semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
                weil_ball (theta_weil_local (k,m) P) (j P)}))) *
                measure_integral nu (\y. theta_weil_fam_ev (k,m) fam (ring_0
                (infinite_adele_ring m),y) * standard_adelic_character k
                (ring_0 (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                (ring_sub (adele_ring k) (idelic_norm (k,m) I (ring_add
                (adele_ring m) x (ring_0 (infinite_adele_ring m),y)))
                (idelic_norm (k,m) I x)) (idelic_norm (k,m) I (ring_0
                (infinite_adele_ring m),y))))))`,
  REPEAT GEN_TAC THEN
  twfn_label_tac ["nk";"nm";"hom";"deg";"haar";"cos";"fin"] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`; `j:(A->bool)->int`]
      TWFN_BALL_FAMILY_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `j:(A->bool)->int`]
      TWFN_BALL_FAMILY_TOPOLOGY) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
           {ring_0 k}) /\
             ~((a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                 P = ring_0(completion_fibre (k,m:A ring) I P) /\
             (j:(A->bool)->int) P = &0)}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`ring_additive_group(finite_adele_ring (ring_of_integers (m:A ring)))`;
         `finite_adele_topology (ring_of_integers (m:A ring))`;
         `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
      `{y | y IN ring_carrier(finite_adele_ring (ring_of_integers (m:A
          ring))) /\ !P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
          {ring_0 k}) ==> semilocal_idele (k,m) I P (ring_0
          (infinite_adele_ring m),y) IN weil_ball (theta_weil_local (k,m) P) (j
          P)}`] HAAR_MEASURE_OPEN_POS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `ring_0(finite_adele_ring (ring_of_integers (m:A ring)))` THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
      SIMP_TAC[RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[measure_null] THEN
    SUBGOAL_THEN `{y | y IN ring_carrier(finite_adele_ring (ring_of_integers
        (m:A ring))) /\ !P. prime_ideal (ring_of_integers (k:A ring)) P /\
        ~(P = {ring_0 k}) ==> semilocal_idele (k,m) I P (ring_0
        (infinite_adele_ring m),y) IN weil_ball (theta_weil_local (k,m) P) (j
        P)} IN measure_finite
        (nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space)`
    ASSUME_TAC THENL
     [USE_THEN "haar" (MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
      REWRITE_TAC[radon_measure] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
        [`nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
        `{y | y IN ring_carrier(finite_adele_ring (ring_of_integers (m:A
        ring))) /\ !P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
        {ring_0 k}) ==> semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring
        m),y) IN weil_ball (theta_weil_local (k,m) P) (j P)}`]
      MEASURE_VALUE_POS) THEN
    SPEC_TAC(`measure_value nu ({y | y IN ring_carrier(finite_adele_ring
        (ring_of_integers (m:A ring))) /\
        !P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
        {ring_0 k}) ==> semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring
        m),y) IN weil_ball (theta_weil_local (k,m) P) (j P)})`,`r:real`) THEN
        REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                 `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                      `j:(A->bool)->int`; `ring_0(adele_ring (m:A ring))`]
      TWFN_COSET_FAMILY_WEYL) THEN
    ASM_REWRITE_TAC[RING_0] THEN SIMP_TAC[];
    DISCH_TAC] THEN
  X_GEN_TAC
   `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
      THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
      `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                 `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                    `j:(A->bool)->int`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
                    TWFN_COSET_FAMILY_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                    `j:(A->bool)->int`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TWFN_COSET_FAMILY_WEYL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(n = Cx(&0)) ==> g * x = g / n * x * n`) THEN
  REWRITE_TAC[CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]);;

let TWFN_COSET_FAMILY_ORIGIN = prove
 (`!(k:A ring) (m:A ring) nu
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     a j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
            m))) (finite_adele_topology (ring_of_integers m)) nu /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            a P IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
            (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
            ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
            (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
            FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k}) /\ ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
            &0)}
        ==> measure_integral nu (\y. theta_weil_fam_ev (k,m) fam (ring_0
            (infinite_adele_ring m),y) * standard_adelic_character k (ring_0
            (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub
            (adele_ring k) (idelic_norm (k,m) I (ring_add (adele_ring m)
            (ring_0(adele_ring m)) (ring_0 (infinite_adele_ring m),y)))
            (idelic_norm (k,m) I (ring_0(adele_ring m)))) (idelic_norm (k,m) I
            (ring_0 (infinite_adele_ring m),y))))) =
            Cx(measure_value nu ({y | y IN ring_carrier(finite_adele_ring
                (ring_of_integers m)) /\
                !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
                semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
                weil_ball (theta_weil_local (k,m) P) (j P)}))`,
  REPEAT GEN_TAC THEN
  twfn_label_tac ["nk";"nm";"hom";"deg";"haar";"cos";"fin"] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
      `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
                 `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                    `j:(A->bool)->int`;
                `ring_0(adele_ring (m:A ring))`]
                    TWFN_COSET_FAMILY_INTEGRAL) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) ==>
   semilocal_idele (k,m:A ring) I P (ring_0(adele_ring m)) =
       ring_0(completion_fibre (k,m) I P)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[adele_ring; PROD_RING] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      TWFN_FIBRE_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
  ~(P = {ring_0 k})} (\P. standard_local_character k P (weil_polar
      (theta_weil_local (k,m:A ring) P) (semilocal_idele (k,m) I P
      (ring_0(adele_ring m))) (a P))) = Cx(&1)` SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    twfn_spec_tac "cos" [`P:A->bool`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[TWFN_POLAR_AT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) ==> semilocal_idele (k,m:A ring) I P (ring_0(adele_ring m))
      IN weil_dual (theta_weil_local (k,m) P) (weil_ball (theta_weil_local
      (k,m) P) (j P)))` (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TWFN_DUAL_AT; RING_0] THEN
    X_GEN_TAC `u:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        DISCH_TAC THEN
    SUBGOAL_THEN `(u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier(completion_fibre (k:A ring,m:A ring) I P)`
        ASSUME_TAC THENL
     [ASM_SMT_TAC[TWFN_BALL_CARRIER_AT]; ASM_SIMP_TAC[TWFN_POLAR_AT]];
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The constant: for a family of coset indicators with the balls j the two   *)
(* sides are proportional with the constant G(j) / nu(L(j)), G(j) the        *)
(* product of the gamma_P mu_P(ball (j P)). It does not depend on j: if j    *)
(* and j' differ at one prime P0 with j P0 <= j' P0, the indicator of the    *)
(* ball j P0 is the sum of the indicators of the cosets of the ball j' P0    *)
(* in it, so by linearity the identity holds for the indicators of the       *)
(* balls j with the constant of j' as well; at x = 0 the integral is         *)
(* nu(L(j)), which is not 0.                                                 *)
(* ------------------------------------------------------------------------- *)

let TWFN_CONSTANT_EQ = prove
 (`!(k:A ring) (m:A ring) nu j j'.
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> j P =
            j' P) ==> cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
            Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
            (theta_weil_local (k,m) P) (j P)))) / Cx(measure_value nu ({y | y
            IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
            weil_ball (theta_weil_local (k,m) P) (j P)})) =
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
            Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
            (theta_weil_local (k,m) P) (j' P)))) / Cx(measure_value nu ({y | y
            IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
            weil_ball (theta_weil_local (k,m) P) (j' P)}))`,
  REPEAT STRIP_TAC THEN BINOP_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    AP_TERM_TAC THEN EQ_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_SIMP_TAC[]]);;

let TWFN_CONSTANT_STEP = prove
 (`!(k:A ring) (m:A ring) nu j j' P0.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
            m))) (finite_adele_topology (ring_of_integers m)) nu /\
            prime_ideal (ring_of_integers k) P0 /\ ~(P0 = {ring_0 k}) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P =
            P0) ==> j' P = j P) /\
        j P0 <= j' P0 /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(j P = &0)} /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(j' P = &0)}
        ==> cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
            Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
            (theta_weil_local (k,m) P) (j P)))) / Cx(measure_value nu ({y | y
            IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
            weil_ball (theta_weil_local (k,m) P) (j P)})) =
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
            Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
            (theta_weil_local (k,m) P) (j' P)))) / Cx(measure_value nu ({y | y
            IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
            weil_ball (theta_weil_local (k,m) P) (j' P)}))`,
  REPEAT GEN_TAC THEN
  twfn_label_tac
   ["nk";"nm";"hom";"deg";"haar";"p0";"p0'";"jj";"le";"fj";"fj'"] THEN
  ABBREV_TAC
      `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex
      = \P. (\x. if x IN ring_carrier(completion_fibre (k:A ring,m:A ring) I
      P) /\ ring_sub (completion_fibre (k,m) I P) x (ring_0(completion_fibre
      (k,m) I P)) IN weil_ball (theta_weil_local (k,m) P) (j P) then Cx(&1)
      else Cx(&0))` THEN
  SUBGOAL_THEN `(!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) ==> (ring_0(completion_fibre (k,m:A ring) I P)) IN
      ring_carrier(completion_fibre (k,m) I P) /\ fam P =
      (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
      ring_sub (completion_fibre (k,m) I P) x (ring_0(completion_fibre (k,m) I
      P)) IN weil_ball (theta_weil_local (k,m) P) (j P) then Cx(&1) else
      Cx(&0))) /\ FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P =
      {ring_0 k}) /\ ~((ring_0(completion_fibre (k,m) I P)) =
      ring_0(completion_fibre (k,m) I P) /\ j P = &0)}` MP_TAC THENL
   [EXPAND_TAC "fam" THEN REWRITE_TAC[RING_0] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cosh")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
       `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\P. ring_0(completion_fibre (k:A ring,m:A ring) I P)`; `j:(A->bool)->int`]
        TWFN_COSET_FAMILY) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
       `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\P. ring_0(completion_fibre (k:A ring,m:A ring) I P)`; `j:(A->bool)->int`]
   TWFN_COSET_FAMILY_ORIGIN) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `\P. ring_0(completion_fibre (k:A ring,m:A ring) I P)`; `j:(A->bool)->int`]
   TWFN_COSET_FAMILY_SPACE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qj"))) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P0:A->bool`] TWFN_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P0:A->bool`; `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       P0),adic_completion_abs (ring_of_integers k) P0,theta_weil_unif k P0)
       (standard_local_character k P0)`; `product_topology (prime_fibre (k:A
       ring,m:A ring) I P0) (\Q. adic_completion_field_topology
       (ring_of_integers m) Q)`;
    `(j:(A->bool)->int) P0`; `(j':(A->bool)->int) P0`]
   (twfn_at_prime TWFN_COSET_SPLIT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET])) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
       `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
       `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m:A ring) P) *
       Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
       (theta_weil_local (k,m) P) (j' P)))) / Cx(measure_value nu ({y | y IN
       ring_carrier(finite_adele_ring (ring_of_integers m)) /\
       !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
       semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
       weil_ball (theta_weil_local (k,m) P) (j' P)}))`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `P0:A->bool`;
        `t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `\b:(A->bool)->(num->A->bool)#(num->A->bool)->bool. Cx(&1)`; `\b. (\x. if x
        IN ring_carrier(completion_fibre (k:A ring,m:A ring) I P0) /\
        ring_sub (completion_fibre (k,m) I P0) x b IN weil_ball
        (theta_weil_local (k,m) P0) (j' P0) then Cx(&1) else Cx(&0))`]
        TWFN_LINEAR_STEP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
         DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP
       (twfn_at_prime WEIL_SCHWARTZ_INDICATOR)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
      EXPAND_TAC "fam" THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
   `fam':(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
       THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
         `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
   `fam':(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `\P. if P = P0 then (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
          else ring_0(completion_fibre (k:A ring,m:A ring) I P)`;
      `j':(A->bool)->int`] TWFN_COSET_FAMILY) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[RING_0] THEN EXPAND_TAC "fam" THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `(P0:A->bool) INSERT
        {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
            {ring_0 k}) /\ ~((j':(A->bool)->int) P = &0)}` THEN
      ASM_REWRITE_TAC[FINITE_INSERT; SUBSET; IN_INSERT; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN ASM_CASES_TAC `P:A->bool = P0` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_0(adele_ring (m:A ring))`) THEN
  REMOVE_THEN "qj" (MP_TAC o SPEC `ring_0(adele_ring (m:A ring))`) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!n a b. ~(n = Cx(&0)) /\ a * n = b * n ==> a = b`) THEN
  EXISTS_TAC `Cx(measure_value nu ({y | y IN ring_carrier(finite_adele_ring
      (ring_of_integers (m:A ring))) /\
      !P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) ==>
      semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN weil_ball
      (theta_weil_local (k,m) P) (j P)}))` THEN
  ASM_REWRITE_TAC[CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]);;

let TWFN_CONSTANT = prove
 (`!(k:A ring) (m:A ring) nu.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
            m))) (finite_adele_topology (ring_of_integers m)) nu
        ==> !ps. FINITE ps
                ==> (!P. P IN ps ==> prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k}))
                    ==> !j. (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                        {ring_0 k}) /\ ~(P IN ps) ==> j P = &0)
                            ==> cproduct {P | prime_ideal (ring_of_integers k)
                                P /\ ~(P = {ring_0 k})} (\P. weil_gamma
                                (theta_weil_local (k,m) P) * Cx(measure_value
                                (theta_weil_measure (k,m) P) (weil_ball
                                (theta_weil_local (k,m) P) (j P)))) /
                                Cx(measure_value nu ({y | y IN
                                ring_carrier(finite_adele_ring
                                (ring_of_integers m)) /\
                                !P. prime_ideal (ring_of_integers k) P /\ ~(P =
                                {ring_0 k}) ==>
                                semilocal_idele (k,m) I P (ring_0
                                (infinite_adele_ring m),y) IN weil_ball
                                (theta_weil_local (k,m) P) (j P)})) =
                                cproduct {P | prime_ideal (ring_of_integers k)
                                P /\ ~(P = {ring_0 k})} (\P. weil_gamma
                                (theta_weil_local (k,m) P) * Cx(measure_value
                                (theta_weil_measure (k,m) P) (weil_ball
                                (theta_weil_local (k,m) P) ((&0:int))))) /
                                Cx(measure_value nu ({y | y IN
                                ring_carrier(finite_adele_ring
                                (ring_of_integers m)) /\
                                !P. prime_ideal (ring_of_integers k) P /\ ~(P =
                                {ring_0 k}) ==>
                                semilocal_idele (k,m) I P (ring_0
                                (infinite_adele_ring m),y) IN weil_ball
                                (theta_weil_local (k,m) P) ((&0:int))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TWFN_CONSTANT_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P0:A->bool`; `ps:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN
  REMOVE_THEN "ih" (fun th ->
    MP_TAC th THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ih")) THEN
  X_GEN_TAC `j:(A->bool)->int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m:A ring) P) *
       Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
       (theta_weil_local (k,m) P) ((if P =
       P0 then &0 else (j:(A->bool)->int) P))))) / Cx(measure_value nu ({y | y
       IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
       !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
       semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
       weil_ball (theta_weil_local (k,m) P) ((if P =
       P0 then &0 else (j:(A->bool)->int) P))})) =
    cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
        {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
        Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
        (theta_weil_local (k,m) P) ((&0:int))))) / Cx(measure_value nu ({y | y
        IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
        weil_ball (theta_weil_local (k,m) P) ((&0:int))}))`
  (SUBST1_TAC o SYM) THENL
   [REMOVE_THEN "ih" MATCH_MP_TAC THEN X_GEN_TAC `P:A->bool` THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
       {ring_0 k}) /\ ~((j:(A->bool)->int) P = &0)} /\
    FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~((if P = P0 then &0 else (j:(A->bool)->int) P) = &0)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(P0:A->bool) INSERT ps` THEN
    ASM_REWRITE_TAC[FINITE_INSERT; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `(P:A->bool) IN P0 INSERT ps` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
    (COND_CASES_TAC THEN REWRITE_TAC[] ORELSE ALL_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_TAC(SPECL [`(j:(A->bool)->int) P0`; `&0:int`] INT_LE_TOTAL)
  THENL
   [MATCH_MP_TAC TWFN_CONSTANT_STEP THEN EXISTS_TAC `P0:A->bool` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC TWFN_CONSTANT_STEP THEN EXISTS_TAC `P0:A->bool` THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The reduction: a family whose functions are coset indicators at all       *)
(* nonzero primes; then induction on a finite set of primes outside which   *)
(* the functions are coset indicators, with WEIL_SCHWARTZ_SPAN at one prime  *)
(* of the set and the linearity in that component.                           *)
(* ------------------------------------------------------------------------- *)

let TWFN_COSET_TYPE = prove
 (`!(k:A ring) (m:A ring) nu
    (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
            m))) (finite_adele_topology (ring_of_integers m)) nu /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> ?a j. a IN ring_carrier(completion_fibre (k,m) I P) /\ fam P =
                 (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
                 ring_sub (completion_fibre (k,m) I P) x a IN weil_ball
                 (theta_weil_local (k,m) P) j then Cx(&1) else Cx(&0))) /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(fam P = theta_weil_ind (k,m) P)}
        ==> (!x. x IN ring_carrier(adele_ring m) ==>
        measure_integrable nu (\y. theta_weil_fam_ev (k,m) fam (ring_0
            (infinite_adele_ring m),y) * standard_adelic_character k (ring_0
            (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub
            (adele_ring k) (idelic_norm (k,m) I (ring_add (adele_ring m) x
            (ring_0 (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
            (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y))))) /\
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})} (\P. weil_w (theta_weil_local (k,m) P) (fam P)
            (semilocal_idele (k,m) I P x)) =
            (cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
            Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
            (theta_weil_local (k,m) P) ((&0:int))))) / Cx(measure_value nu ({y
            | y IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
            weil_ball (theta_weil_local (k,m) P) ((&0:int))}))) *
            measure_integral nu (\y. theta_weil_fam_ev (k,m) fam (ring_0
            (infinite_adele_ring m),y) * standard_adelic_character k (ring_0
            (infinite_adele_ring k),SND(ring_sub (adele_ring k) (ring_sub
            (adele_ring k) (idelic_norm (k,m) I (ring_add (adele_ring m) x
            (ring_0 (infinite_adele_ring m),y))) (idelic_norm (k,m) I x))
            (idelic_norm (k,m) I (ring_0 (infinite_adele_ring m),y))))))`,
  REPEAT GEN_TAC THEN
  twfn_label_tac ["nk";"nm";"hom";"deg";"haar";"ex";"fin"] THEN
  USE_THEN "ex" (MP_TAC o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN
      `a0:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`
   (X_CHOOSE_THEN `j0:(A->bool)->int` (LABEL_TAC "sk"))) THEN
  ABBREV_TAC
   `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool =
    \P. if
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        P = theta_weil_ind (k:A ring,m:A ring) P then ring_0(completion_fibre
        (k,m) I P) else a0 P` THEN
  ABBREV_TAC
   `j:(A->bool)->int =
    \P. if
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        P = theta_weil_ind (k:A ring,m:A ring) P then &0 else j0 P` THEN
  SUBGOAL_THEN `(!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) ==> a P IN ring_carrier(completion_fibre (k,m:A ring) I P) /\
      fam P = (\x. if x IN ring_carrier(completion_fibre (k,m) I P) /\
      ring_sub (completion_fibre (k,m) I P) x (a P) IN weil_ball
      (theta_weil_local (k,m) P) (j P) then Cx(&1) else Cx(&0))) /\
      FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
      ~(a P = ring_0(completion_fibre (k,m) I P) /\ j P =
      &0)}` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      EXPAND_TAC "a" THEN EXPAND_TAC "j" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[RING_0; TWFN_COSET_ZERO_IND];
        REWRITE_TAC[] THEN twfn_spec_tac "sk" [`P:A->bool`] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
          {ring_0 k}) /\
   ~((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
          P = theta_weil_ind (k,m:A ring) P)}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
      EXPAND_TAC "a" THEN EXPAND_TAC "j" THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC
    `(fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
          P = theta_weil_ind (k:A ring,m:A ring) P` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`;
       `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `a:(A->bool)->(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `j:(A->bool)->int`] TWFN_COSET_FAMILY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
  ~(P = {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m:A ring) P) *
      Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
      (theta_weil_local (k,m) P) (j P)))) / Cx(measure_value nu ({y | y IN
      ring_carrier(finite_adele_ring (ring_of_integers m)) /\
      !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
      semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN weil_ball
      (theta_weil_local (k,m) P) (j P)})) =
      cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
      {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m) P) *
      Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
      (theta_weil_local (k,m) P) ((&0:int))))) / Cx(measure_value nu ({y | y IN
      ring_carrier(finite_adele_ring (ring_of_integers m)) /\
      !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
      semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN weil_ball
      (theta_weil_local (k,m) P) ((&0:int))}))`
   (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
      `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`]
    TWFN_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
   ~((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       P = theta_weil_ind (k,m:A ring) P)}`) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[IN_ELIM_THM]; DISCH_THEN MATCH_MP_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  EXPAND_TAC "j" THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC
    `(fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
      P = theta_weil_ind (k:A ring,m:A ring) P` THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let TWFN_REDUCTION = prove
 (`!(k:A ring) (m:A ring) nu.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers
            m))) (finite_adele_topology (ring_of_integers m)) nu
        ==> !ps. FINITE ps
                ==>
     !fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex.
                        (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                            {ring_0 k}) ==>
                            weil_schwartz (theta_weil_local (k,m) P) (fam
                            P)) /\ FINITE {P | prime_ideal (ring_of_integers k)
                            P /\ ~(P = {ring_0 k}) /\ ~(fam P =
                            theta_weil_ind (k,m) P)} /\
                        (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                            {ring_0 k}) /\ ~(P IN ps)
                             ==> ?a j. a IN ring_carrier(completion_fibre (k,m)
                                 I P) /\
                                       fam P = (\x. if x IN
                                           ring_carrier(completion_fibre (k,m)
                                           I P) /\ ring_sub (completion_fibre
                                           (k,m) I P) x a IN weil_ball
                                           (theta_weil_local (k,m) P) j then
                                           Cx(&1) else Cx(&0)))
                        ==> (!x. x IN ring_carrier(adele_ring m) ==>
                        measure_integrable nu (\y. theta_weil_fam_ev (k,m) fam
                            (ring_0 (infinite_adele_ring m),y) *
                            standard_adelic_character k (ring_0
                            (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                            (ring_sub (adele_ring k) (idelic_norm (k,m) I
                            (ring_add (adele_ring m) x (ring_0
                            (infinite_adele_ring m),y))) (idelic_norm (k,m) I
                            x)) (idelic_norm (k,m) I (ring_0
                            (infinite_adele_ring m),y))))) /\
                            cproduct {P | prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k})} (\P. weil_w (theta_weil_local
                            (k,m) P) (fam P) (semilocal_idele (k,m) I P x)) =
                            (cproduct {P | prime_ideal (ring_of_integers k)
                            P /\ ~(P = {ring_0 k})} (\P. weil_gamma
                            (theta_weil_local (k,m) P) * Cx(measure_value
                            (theta_weil_measure (k,m) P) (weil_ball
                            (theta_weil_local (k,m) P) ((&0:int))))) /
                            Cx(measure_value nu ({y | y IN
                            ring_carrier(finite_adele_ring (ring_of_integers
                            m)) /\ !P. prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k}) ==>
                            semilocal_idele (k,m) I P (ring_0
                            (infinite_adele_ring m),y) IN weil_ball
                            (theta_weil_local (k,m) P) ((&0:int))}))) *
                            measure_integral nu (\y. theta_weil_fam_ev (k,m)
                            fam (ring_0 (infinite_adele_ring m),y) *
                            standard_adelic_character k (ring_0
                            (infinite_adele_ring k),SND(ring_sub (adele_ring k)
                            (ring_sub (adele_ring k) (idelic_norm (k,m) I
                            (ring_add (adele_ring m) x (ring_0
                            (infinite_adele_ring m),y))) (idelic_norm (k,m) I
                            x)) (idelic_norm (k,m) I (ring_0
                            (infinite_adele_ring m),y))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN X_GEN_TAC
     `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
       THEN STRIP_TAC THEN
    MATCH_MP_TAC TWFN_COSET_TYPE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P0:A->bool`; `ps:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC
     `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
      THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "out"))) THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) P0 /\ ~(P0 =
      {ring_0 k})` THENL
   [ALL_TAC;
    REMOVE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "out" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT] THEN
    ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P0:A->bool`] TWFN_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P0:A->bool`; `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       P0),adic_completion_abs (ring_of_integers k) P0,theta_weil_unif k P0)
       (standard_local_character k P0)`; `product_topology (prime_fibre (k:A
       ring,m:A ring) I P0) (\Q. adic_completion_field_topology
       (ring_of_integers m) Q)`;
    `(fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        P0`] (twfn_at_prime WEIL_SCHWARTZ_SPAN)) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `jj:int` (X_CHOOSE_THEN
      `t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`
   (fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(REWRITE_RULE[SUBSET] (CONJUNCT1(CONJUNCT2 th))) THEN
      LABEL_TAC "span"
       (CONV_RULE(LAND_CONV ETA_CONV)
         (GEN_REWRITE_RULE I [GSYM FUN_EQ_THM]
           (CONJUNCT2(CONJUNCT2 th))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
       `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
    `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
        {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m:A ring) P) *
        Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
        (theta_weil_local (k,m) P) ((&0:int))))) / Cx(measure_value nu ({y | y
        IN ring_carrier(finite_adele_ring (ring_of_integers m)) /\
        !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
        semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN
        weil_ball (theta_weil_local (k,m) P) ((&0:int))}))`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `P0:A->bool`;
        `t:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->bool`;
    `\b.
     (fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
        P0 b`; `\b. (\x. if x IN ring_carrier(completion_fibre (k:A ring,m:A
        ring) I P0) /\ ring_sub (completion_fibre (k,m) I P0) x b IN weil_ball
        (theta_weil_local (k,m) P0) jj then Cx(&1) else Cx(&0))`]
        TWFN_LINEAR_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!b. b IN t ==> weil_schwartz (theta_weil_local (k:A ring,m:A ring) P0)
       ((\x. if x IN ring_carrier(completion_fibre (k,m) I P0) /\
       ring_sub (completion_fibre (k,m) I P0) x b IN weil_ball
       (theta_weil_local (k,m) P0) jj then Cx(&1) else Cx(&0)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
       DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
     (twfn_at_prime WEIL_SCHWARTZ_INDICATOR)) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN TRY(USE_THEN "span" ACCEPT_TAC);
    DISCH_THEN MATCH_MP_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
   `fam':(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
      THEN STRIP_TAC THEN
  REMOVE_THEN "ih" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
         `P0:A->bool`;
      `(\x. if x IN ring_carrier(completion_fibre (k:A ring,m:A ring) I P0) /\
      ring_sub (completion_fibre (k,m) I P0) x b IN weil_ball (theta_weil_local
          (k,m) P0) jj then Cx(&1) else Cx(&0))`] TWFN_FAMILY_UPDATE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THENL
     [MAP_EVERY EXISTS_TAC [`b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
         `jj:int`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      REMOVE_THEN "out" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]]]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_FAM_WEYL_TRANSFORM = prove
 (`!(k:A ring) (m:A ring) nu.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
   extension_degree (k,m) I = 2 /\
   haar_measure (ring_additive_group (finite_adele_ring (ring_of_integers m)))
                (finite_adele_topology (ring_of_integers m)) nu
   ==> ?c. ~(c = Cx(&0)) /\
           !par fam x.
              (par,fam) IN theta_weil_space (k,m) /\
              x IN ring_carrier (adele_ring m)
              ==> measure_integrable nu
                    (\y. theta_weil_fam_ev (k,m) fam
                           (ring_0 (infinite_adele_ring m),y) *
                         standard_adelic_character k
                           (ring_0 (infinite_adele_ring k),
                            SND(ring_sub (adele_ring k)
                                 (ring_sub (adele_ring k)
                                   (idelic_norm (k,m) I
                                     (ring_add (adele_ring m) x
                                       (ring_0 (infinite_adele_ring m),y)))
                                   (idelic_norm (k,m) I x))
                                 (idelic_norm (k,m) I
                                   (ring_0 (infinite_adele_ring m),y))))) /\
                  theta_weil_fam_ev (k,m)
                    (theta_weil_fam_act (k,m)
                      (ring_mat2 (ring_0 (adele_ring k))
                                 (ring_1 (adele_ring k))
                                 (ring_neg (adele_ring k)
                                           (ring_1 (adele_ring k)))
                                 (ring_0 (adele_ring k)),
                       ring_1 (adele_ring m)) fam) x =
                  c * measure_integral nu
                        (\y. theta_weil_fam_ev (k,m) fam
                               (ring_0 (infinite_adele_ring m),y) *
                             standard_adelic_character k
                               (ring_0 (infinite_adele_ring k),
                                SND(ring_sub (adele_ring k)
                                     (ring_sub (adele_ring k)
                                       (idelic_norm (k,m) I
                                         (ring_add (adele_ring m) x
                                           (ring_0 (infinite_adele_ring m),
                                            y)))
                                       (idelic_norm (k,m) I x))
                                     (idelic_norm (k,m) I
                                       (ring_0 (infinite_adele_ring m),
                                        y)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
  ~(P = {ring_0 k})} (\P. weil_gamma (theta_weil_local (k,m:A ring) P) *
      Cx(measure_value (theta_weil_measure (k,m) P) (weil_ball
      (theta_weil_local (k,m) P) ((&0:int))))) / Cx(measure_value nu ({y | y IN
      ring_carrier(finite_adele_ring (ring_of_integers m)) /\
      !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
      semilocal_idele (k,m) I P (ring_0 (infinite_adele_ring m),y) IN weil_ball
      (theta_weil_local (k,m) P) ((&0:int))}))` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
         `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`;
      `\P. (\x. if x IN ring_carrier(completion_fibre (k:A ring,m:A ring) I
          P) /\ ring_sub (completion_fibre (k,m) I P) x
          (ring_0(completion_fibre (k,m) I P)) IN weil_ball (theta_weil_local
          (k,m) P) (&0) then Cx(&1) else Cx(&0))`; `\P. ring_0(completion_fibre
          (k:A ring,m:A ring) I P)`;
      `\P:A->bool. &0:int`] TWFN_COSET_FAMILY) THEN
    ASM_REWRITE_TAC[RING_0] THEN ANTS_TAC THENL
     [REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    ASM_REWRITE_TAC[COMPLEX_DIV_EQ_0; CX_INJ] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`par:(A->real)->complex#real#real`;
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       THEN
  REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TWFN_FAM_WEYL] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
      `nu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)measure_space`]
    TWFN_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
   ~((fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
       P = theta_weil_ind (k,m:A ring) P)}`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `fam:(A->bool)->((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`)
      THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_0(completion_fibre (k:A ring,m:A ring) I P)`;
        `&0:int`] THEN
    REWRITE_TAC[RING_0; TWFN_COSET_ZERO_IND] THEN ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o SPEC
  `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`)
        THEN ASM_REWRITE_TAC[]]);;

the_interface := thetaweylfinite_saved_interface;;
