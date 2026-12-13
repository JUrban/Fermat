(* ========================================================================= *)
(* The two idele integrals of the Euler factorization of the Rankin-Selberg  *)
(* integral (Langlands-Tunnell; the second half of the analytic block of     *)
(* RS_ZETA_EULER).                                                           *)
(*                                                                           *)
(*   RS_ZETA_TORUS_INTEGRALS   at the prepared position (a bad set sb with   *)
(*     the primes of the different, unitary parameters outside sb, members   *)
(*     f1, f2 and the cut-off y1 of f1 modulo d3, levels containing the      *)
(*     principal congruence subgroups of d3 and d) there is rho > 0 such     *)
(*     that for 1 < x <= 2: if the products A(u) B(t) are integrable over    *)
(*     ideles x ideles for the pairs (y1,y1), (f2,f2), (y1,f2), then the     *)
(*     diagonal integrals over the infinite ideles are finite, the partial   *)
(*     Euler product of the factors cbd_rs_factor exists, and the integral   *)
(*     of A(u) B(t) for (y1,f2) is rho times the two integrals over the      *)
(*     infinite ideles times the Euler product.                              *)
(*                                                                           *)
(* Route. (1) Sections: a product f(x) g(y) that is integrable for a product *)
(* measure with f not 0 on a nonempty open set has g integrable (Fubini and  *)
(* a Haar measure is positive on open sets); so the factors of the diagonal  *)
(* pairs are integrable, and the factor in u of the mixed pair is a unitary  *)
(* character times a diagonal one. (2) The congruence units: the unit ideles *)
(* with finite part 1 modulo d are an open subgroup of finite index n(d) of  *)
(* the unit ideles (compactness of the integral finite unit ideles), and a   *)
(* function of the infinite part has n(d) times the integral over them as    *)
(* its integral for the s-part measure of the empty set. (3) On these units  *)
(* the Whittaker functions depend on the infinite part only (invariance      *)
(* under the principal congruence subgroup; the cut-off formula), which      *)
(* gives the diagonal integrals at every x (the base point is reached        *)
(* through the open subgroup, not through an almost everywhere statement).   *)
(* (4), (5) Both factors are a function of the sb-part times a product over  *)
(* the primes outside sb of functions of the valuation (a general lemma on   *)
(* multiplicative functions of the ideles;                                   *)
(* RS_WHITTAKER_IDELE_FACTORIZATION), so S_PART_MEASURE_INTEGRAL_MUL_FAMILY_ *)
(* PRODUCT applies: a geometric series in u, RS_LOCAL_SERIES in t; the       *)
(* partial products are bounded by powers of the Euler product of the        *)
(* Dedekind zeta function. (6) Fubini; the factor 1 - b1 cnj b2 N^(-2x)      *)
(* cancels; rho = 1 / (n(d) n(d3)).                                          *)
(*                                                                           *)
(* RS_WHITTAKER_CENTRE, _INVARIANT, _CONTINUOUS                              *)
(* (FLT/cbd_rs_whittaker.ml), RS_WHITTAKER_IDELE_FACTORIZATION               *)
(* (FLT/cbd_rs_unramified.ml), RS_LOCAL_SERIES                               *)
(* (FLT/cbd_rs_localseries.ml),                                              *)
(* S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT (FLT/cbd_rs_euler.ml) and      *)
(* FAMILY_PRODUCTS_MUL, FAMILY_PRODUCTS_EQ (Multivariate/family_sums.ml) are *)
(* theorems of these files. The file uses HECKE_RECURRENCE_NORM_BOUND        *)
(* (Multivariate/euler_factors.ml); RS_PAIR_CHARACTER                        *)
(* (FLT/cbd_rs_eisenstein.ml). Numeral priorities are pinned for the text    *)
(* and the interface is restored at the end; type_invention_error is on for  *)
(* the text.                                                                 *)
(*                                                                           *)
(* PART 1 (up to INTEGRAL_FINITE_ADELE_CONGRUENCE_LOCAL_GLOBAL) holds the    *)
(* general lemmas, in library form and without prefix; PART 2 the proof,     *)
(* with the prefix RSZT_ (one more general lemma is there: S_PART_MEASURE_   *)
(* EMPTY_INTEGRAL_CONGRUENCE, after the lemmas on the congruence unit ideles *)
(* that it uses).                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 130 of 131 theorems of this file are kept.    *)

let cbd_rs_torusintegrals_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
(* S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT and the lemma                  *)
(* CBDRSP_S_PART_MEASURE_INTEGRAL_PART (FAMILY_PRODUCTS_MUL,                 *)
(* FAMILY_PRODUCTS_EQ are in Multivariate/family_sums.ml, above).            *)
type_invention_error := false;;
needs "FLT/cbd_rs_euler.ml";;
(* RS_WHITTAKER_CENTRE, _INVARIANT, _CONTINUOUS,                             *)
(* RS_WHITTAKER_IDELE_FACTORIZATION, RS_LOCAL_SERIES.                        *)
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_unramified.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_localseries.ml";;
(* HECKE_RECURRENCE_NORM_BOUND.                                              *)
type_invention_error := false;;
needs "Multivariate/euler_factors.ml";;
(* RS_PAIR_CHARACTER (rsea).                                                 *)
type_invention_error := false;;
needs "FLT/cbd_rs_eisenstein.ml";;
type_invention_error := true;;

let cbd_rs_torusintegrals_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Instantiation of universally quantified variables of a theorem by their   *)
(* names (the other variables keep their names and stay free).               *)

let rszt_inst (l:(string*term) list) (th:thm) =
  let th1 = SPEC_ALL th in
  let fvs = frees(concl th1) in
  let prs = map (fun (n,t) ->
    try t,find (fun v -> fst(dest_var v) = n) fvs
    with Failure _ -> failwith("rszt_inst: no variable "^n)) l in
  let tyin = itlist (fun (t,v) i -> type_match (type_of v) (type_of t) i)
                    prs [] in
  let th2 = INST_TYPE tyin th1 in
  INST (map (fun (t,v) -> t,inst tyin v) prs) th2;;

(* ========================================================================= *)
(* PART 1. General lemmas (measure spaces, Haar measure, finite adeles,      *)
(* ideles, 2 x 2 matrices, Euler products), in standard form.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A nonzero complex multiple is integrable iff the function is.             *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_COMPLEX_LMUL_EQ = prove
 (`!(m:A measure_space) (f:A->complex) a.
        ~(a = Cx(&0))
        ==> (measure_integrable m (\x. a * f x) <=> measure_integrable m f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. a * (f:A->complex) x`;
                   `inv(a:complex)`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    UNDISCH_TAC `~(a = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* A real function is integrable iff it is integrable as a complex function. *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_CX_IFF = prove
 (`!(m:A measure_space) (r:A->real).
        measure_integrable m (\x. Cx(r x)) <=> measure_real_integrable m r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF;
              GSYM IM_DEF; RE_CX; IM_CX; ETA_AX;
              MEASURE_REAL_INTEGRAL_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* A property that holds almost everywhere for a Haar measure holds at some  *)
(* point of every nonempty open set.                                         *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_AE_OPEN_EXISTS = prove
 (`!(G:A group) top (m:A measure_space) (p:A->bool) u.
        haar_measure G top m /\ measure_ae m p /\
        open_in top u /\ ~(u = {})
        ==> ?x. x IN u /\ p x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~measure_null (m:A measure_space) u` ASSUME_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
    MAP_EVERY EXISTS_TAC [`G:A group`; `top:A topology`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_IN_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `measure_ae (m:A measure_space) p` THEN
  REWRITE_TAC[measure_ae] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `(u:A->bool) SUBSET n` THENL
   [ASM_MESON_TAC[MEASURE_NULL_SUBSET]; ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Sections of an integrable product f(x) h(y): if the first measure is a    *)
(* Haar measure and f is not 0 on a nonempty open set, then h is integrable; *)
(* the same with the roles exchanged; the integral is the product.           *)
(* ------------------------------------------------------------------------- *)

let PROD_MEASURE_INTEGRABLE_MUL_IMP_RIGHT = prove
 (`!(G:A group) top (m1:A measure_space) (m2:B measure_space)
    (f:A->complex) (h:B->complex) u.
        haar_measure G top m1 /\ open_in top u /\ ~(u = {}) /\
        (!x. x IN u ==> ~(f x = Cx(&0))) /\
        measure_integrable (prod_measure m1 m2) (\(x,y). f x * h y)
        ==> measure_integrable m2 h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\(x:A,y:B). (f:A->complex) x * (h:B->complex) y`]
        PROD_FUBINI_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m1:A measure_space`;
                 `\x:A. measure_integrable (m2:B measure_space)
                          (\y. (f:A->complex) x * (h:B->complex) y)`;
                 `u:A->bool`] HAAR_MEASURE_AE_OPEN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `h:B->complex`;
                 `(f:A->complex) x0`] MEASURE_INTEGRABLE_COMPLEX_LMUL_EQ) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[]);;

let PROD_MEASURE_INTEGRABLE_MUL_IMP_LEFT = prove
 (`!(G:B group) top (m1:A measure_space) (m2:B measure_space)
    (f:A->complex) (h:B->complex) v.
        haar_measure G top m2 /\ open_in top v /\ ~(v = {}) /\
        (!y. y IN v ==> ~(h y = Cx(&0))) /\
        measure_integrable (prod_measure m1 m2) (\(x,y). f x * h y)
        ==> measure_integrable m1 f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\(x:A,y:B). (f:A->complex) x * (h:B->complex) y`]
        PROD_FUBINI_VECTOR_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`G:B group`; `top:B topology`; `m2:B measure_space`;
                 `\y:B. measure_integrable (m1:A measure_space)
                          (\x. (f:A->complex) x * (h:B->complex) y)`;
                 `v:B->bool`] HAAR_MEASURE_AE_OPEN_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `f:A->complex`;
                 `(h:B->complex) y0`] MEASURE_INTEGRABLE_COMPLEX_LMUL_EQ) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `(\x:A. (h:B->complex) y0 * (f:A->complex) x) = (\x. f x * h y0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ASM_REWRITE_TAC[]]);;

let PROD_MEASURE_INTEGRAL_COMPLEX_MUL = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->complex) (h:B->complex).
        measure_integrable (prod_measure m1 m2) (\(x,y). f x * h y)
        ==> measure_integral (prod_measure m1 m2) (\(x,y). f x * h y) =
            measure_integral m1 f * measure_integral m2 h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                 `\(x:A,y:B). (f:A->complex) x * (h:B->complex) y`]
        PROD_FUBINI_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  SUBGOAL_THEN
   `(\x:A. (f:A->complex) x * measure_integral m2 (h:B->complex)) =
    (\x. measure_integral m2 h * f x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a left translate a c of a measurable set c, for a       *)
(* function that is invariant under the translation on c.                    *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_INDICATOR = prove
 (`!(G:A group) (m:A measure_space) (c:A->bool) (f:A->complex) a.
        left_invariant_measure G m /\ c IN measure_sets m /\
        c SUBSET group_carrier G /\ a IN group_carrier G /\
        (!x. x IN c ==> f(group_mul G a x) = f x)
        ==> {x | x IN group_carrier G /\
                 group_mul G (group_inv G a) x IN c} IN measure_sets m /\
            (measure_integrable m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G a) x IN c
                    then f x else Cx(&0)) <=>
             measure_integrable m (\x. if x IN c then f x else Cx(&0))) /\
            measure_integral m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G a) x IN c
                    then f x else Cx(&0)) =
            measure_integral m (\x. if x IN c then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = {x:A | x IN group_carrier G /\
               group_mul G (group_inv G a) x IN c}` THEN
  SUBGOAL_THEN `(e:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [SUBGOAL_THEN `e = left_coset G (a:A) c` SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN group_carrier G` THEN
      ASM_SIMP_TAC[IN_LEFT_COSET] THEN
      MP_TAC(ISPECL [`G:A group`; `c:A->bool`; `a:A`] LEFT_COSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `c:A->bool`]
        LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G /\ group_mul G (group_inv G a) x IN c <=>
          x IN e`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "e" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`; `f:A->complex`]
    MEASURE_INTEGRAL_RESTRICT) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `c:A->bool`; `f:A->complex`]
    MEASURE_INTEGRAL_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `e:A->bool`;
                 `c:A->bool`; `f:A->complex`]
    LEFT_INVARIANT_RESTRICT_INTEGRAL_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXPAND_TAC "e" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a set u that is the disjoint union of n left translates *)
(* r i c (i < n) of a measurable set c, for a function that is invariant     *)
(* under these translations on c: n times the integral over c.               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_FINITE_TRANSLATES = prove
 (`!(G:A group) (m:A measure_space) (c:A->bool) (u:A->bool) (f:A->complex)
    (r:num->A) n.
        left_invariant_measure G m /\ c IN measure_sets m /\
        c SUBSET u /\ u SUBSET group_carrier G /\
        (!i. i < n ==> r i IN group_carrier G) /\
        (!x. x IN u
             ==> ?i. i < n /\ group_mul G (group_inv G (r i)) x IN c) /\
        (!x i j. x IN group_carrier G /\ i < n /\ j < n /\
                 group_mul G (group_inv G (r i)) x IN c /\
                 group_mul G (group_inv G (r j)) x IN c
                 ==> i = j) /\
        (!x i. x IN group_carrier G /\ i < n /\
               group_mul G (group_inv G (r i)) x IN c
               ==> x IN u) /\
        (!x i. x IN c /\ i < n ==> f(group_mul G (r i) x) = f x)
        ==> (measure_integrable m (\x. if x IN u then f x else Cx(&0)) <=>
             measure_integrable m (\x. if x IN c then f x else Cx(&0))) /\
            measure_integral m (\x. if x IN u then f x else Cx(&0)) =
            Cx(&n) *
            measure_integral m (\x. if x IN c then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ex")
       (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 (LABEL_TAC "in")
         (LABEL_TAC "inv"))))))))) THEN
  SUBGOAL_THEN `(c:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < n
        ==> (measure_integrable m
               (\x:A. if x IN group_carrier G /\
                         group_mul G (group_inv G (r i)) x IN c
                      then (f:A->complex) x else Cx(&0)) <=>
             measure_integrable m (\x. if x IN c then f x else Cx(&0))) /\
            measure_integral m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G (r i)) x IN c
                    then f x else Cx(&0)) =
            measure_integral m (\x. if x IN c then f x else Cx(&0))`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `c:A->bool`;
                   `f:A->complex`; `(r:num->A) i`]
      LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_INDICATOR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier m
          ==> (if x IN u then (f:A->complex) x else Cx(&0)) =
              vsum {i:num | i < n}
                   (\i. if x IN group_carrier G /\
                           group_mul G (group_inv G (r i)) x IN c
                        then f x else Cx(&0))`
  (LABEL_TAC "dec") THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    ASM_CASES_TAC `(x:A) IN u` THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "ex" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `vsum {i:num | i < n}
             (\i. if i = i0 then (f:A->complex) x else vec 0)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        ASM_CASES_TAC `i:num = i0` THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "un" (MP_TAC o SPECL [`x:A`; `i:num`; `i0:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "in" (MP_TAC o SPECL [`x:A`; `i:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < n
        ==> measure_integrable m (\x:A. if x IN c then (f:A->complex) x
                                        else Cx(&0))
            ==> measure_integrable m
                 (\x. if x IN group_carrier G /\
                         group_mul G (group_inv G (r i)) x IN c
                      then f x else Cx(&0))`
  (LABEL_TAC "tri") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`;
    `\x:A. vsum {i:num | i < n}
             (\i. if x IN group_carrier G /\
                     group_mul G (group_inv G (r i)) x IN c
                  then (f:A->complex) x else Cx(&0))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN USE_THEN "dec" ACCEPT_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\(i:num) (x:A). if x IN group_carrier G /\
                        group_mul G (group_inv G (r i)) x IN c
                     then (f:A->complex) x else Cx(&0)`;
    `{i:num | i < n}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `measure_integrable m (\x:A. if x IN c then (f:A->complex) x
                                else Cx(&0))`
  THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "tri" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `vsum {i:num | i < n}
           (\i. measure_integral m
                 (\x:A. if x IN c then (f:A->complex) x else Cx(&0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "tr" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      SIMP_TAC[VSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
               COMPLEX_CMUL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~measure_integrable m
      (\x:A. vsum {i:num | i < n}
               (\i. if x IN group_carrier G /\
                       group_mul G (group_inv G (r i)) x IN c
                    then (f:A->complex) x else Cx(&0)))`
  ASSUME_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `~measure_integrable m (\x:A. if x IN c then (f:A->complex) x
                                 else Cx(&0))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`;
    `\x:A. vsum {i:num | i < n}
             (\i. if x IN group_carrier G /\
                     group_mul G (group_inv G (r i)) x IN c
                  then (f:A->complex) x else Cx(&0))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN USE_THEN "dec" ACCEPT_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `c:A->bool`;
                 `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`]
    MEASURE_INTEGRABLE_RESTRICT_MEASURE_OF_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`restrict_measure (m:A measure_space) c`;
    `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`;
    `f:A->complex`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN u` (fun th -> REWRITE_TAC[th]) THEN
    ASM SET_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `c:A->bool`; `f:A->complex`]
    MEASURE_INTEGRAL_RESTRICT) THEN
  ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite adeles: 1 + y has valuation 0 at a prime where y has positive      *)
(* valuation; so has 1 + d z for integral z where d has positive valuation.  *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_VALUATION_ONE_ADD = prove
 (`!(r:A ring) P (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        y IN ring_carrier(finite_adele_ring r) /\
        &0 < finite_adele_valuation r P y
        ==> finite_adele_valuation r P
              (ring_add (finite_adele_ring r)
                 (ring_1(finite_adele_ring r)) y) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  SUBGOAL_THEN
   `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    ring_carrier(fraction_ring(adic_completion_ring r P))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELICGL2_FINITE_ADELE_EVAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `&0 < finite_adele_valuation r P
           (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  REWRITE_TAC[finite_adele_valuation] THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring (r:A ring) P)
       {a | ring_regular (adic_completion_ring r P) a}`;
    `ideal_generated (adic_completion_ring (r:A ring) P)
       (IMAGE (adic_completion_ring_map r P) P)`;
    `ring_1(fraction_ring(adic_completion_ring (r:A ring) P))`;
    `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`]
    DEDEKIND_VALUATION_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; DEDEKIND_VALUATION_1]);;

let FINITE_ADELE_VALUATION_ONE_ADD_MUL = prove
 (`!(r:A ring) P d (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_unit (finite_adele_ring r) d /\
        &0 < finite_adele_valuation r P d /\
        z IN integral_finite_adeles r
        ==> finite_adele_valuation r P
              (ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
                 (ring_mul (finite_adele_ring r) d z)) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_CASES_TAC
   `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
    ring_0(fraction_ring(adic_completion_ring r P))`
  THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `finite_adele_valuation r P (ring_1(finite_adele_ring (r:A ring)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_VALUATION_EQ_COMPONENT THEN
      ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL] THEN
      SUBGOAL_THEN
       `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
        ring_carrier(fraction_ring(adic_completion_ring r P))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC ADELICGL2_FINITE_ADELE_EVAL THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1]];
      ASM_SIMP_TAC[FINITE_ADELE_VALUATION_1]];
    MATCH_MP_TAC FINITE_ADELE_VALUATION_ONE_ADD THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[FINITE_IDELE_COMPONENT_NONZERO] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `P:A->bool`;
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_INTEGRAL_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `&0 < finite_adele_valuation r P
             (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Congruences modulo d in a commutative ring: products and inverses of      *)
(* elements that are 1 modulo d.                                             *)
(* ------------------------------------------------------------------------- *)

let RING_CONGRUENCE_ONE_MUL = prove
 (`!r (d:A) z1 z2 x y.
        d IN ring_carrier r /\ z1 IN ring_carrier r /\
        z2 IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\
        x = ring_add r (ring_1 r) (ring_mul r d z1) /\
        y = ring_add r (ring_1 r) (ring_mul r d z2)
        ==> ring_mul r x y =
            ring_add r (ring_1 r)
              (ring_mul r d
                 (ring_add r (ring_add r z1 z2)
                    (ring_mul r d (ring_mul r z1 z2))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_CONGRUENCE_ONE_INV = prove
 (`!r (d:A) z x v.
        d IN ring_carrier r /\ z IN ring_carrier r /\
        x IN ring_carrier r /\ v IN ring_carrier r /\
        x = ring_add r (ring_1 r) (ring_mul r d z) /\
        ring_mul r x v = ring_1 r
        ==> v = ring_add r (ring_1 r)
                  (ring_mul r d (ring_neg r (ring_mul r z v)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The units of the ring of integral finite adeles.                          *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_INTEGRAL_FINITE_ADELES_ALT = prove
 (`!(r:A ring) x.
        ring_unit (subring_generated (finite_adele_ring (r:A ring))
            (integral_finite_adeles (r:A ring))) x <=>
        x IN (integral_finite_adeles (r:A ring)) /\ ring_unit
            (finite_adele_ring (r:A ring)) x /\ ring_inv (finite_adele_ring
            (r:A ring)) x IN (integral_finite_adeles (r:A ring))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RING_UNIT_SUBRING_GENERATED THEN
  REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]);;

(* ------------------------------------------------------------------------- *)
(* The units of the integral finite adeles that are 1 modulo an integral     *)
(* finite adele d form a subgroup of the finite ideles.                      *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_FINITE_UNIT_CONGRUENCE_SUBGROUP = prove
 (`!(r:A ring) d.
        d IN integral_finite_adeles r
        ==> {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
            (subring_generated (finite_adele_ring (r:A ring))
            (integral_finite_adeles (r:A ring))) w /\ ?z. z IN
            (integral_finite_adeles (r:A ring)) /\ w = ring_add
            (finite_adele_ring (r:A ring)) (ring_1 (finite_adele_ring (r:A
            ring))) (ring_mul (finite_adele_ring (r:A ring)) (d) z)}
            subgroup_of unit_group (finite_adele_ring (r:A ring))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
  GEN_REWRITE_TAC LAND_CONV [subring_of] THEN REWRITE_TAC[SUBSET] THEN
  STRIP_TAC THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM;
              RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_1; RING_INV_1]; ALL_TAC] THEN
    EXISTS_TAC `ring_0 (finite_adele_ring (r:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (X_CHOOSE_THEN `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_INV; RING_INV_INV]; ALL_TAC] THEN
    EXISTS_TAC `ring_neg (finite_adele_ring (r:A ring)) (ring_mul
        (finite_adele_ring (r:A ring)) z (ring_inv (finite_adele_ring (r:A
        ring)) x))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_CONGRUENCE_ONE_INV THEN
    EXISTS_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_SIMP_TAC[RING_MUL_RINV; RING_INV];
    MAP_EVERY X_GEN_TAC [`x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `z1:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (X_CHOOSE_THEN `z2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL; RING_INV_MUL]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_add (finite_adele_ring (r:A ring)) (ring_add (finite_adele_ring (r:A
         ring)) z1 z2)
        (ring_mul (finite_adele_ring (r:A ring)) d (ring_mul (finite_adele_ring
            (r:A ring)) z1 z2))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC RING_CONGRUENCE_ONE_MUL THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two more congruence identities, and the congruence units are open in the  *)
(* finite ideles: they are the integral units w with d^-1 (w - 1) integral.  *)
(* ------------------------------------------------------------------------- *)

let RING_CONGRUENCE_ONE_QUOTIENT = prove
 (`!r (d:A) e z w.
        d IN ring_carrier r /\ e IN ring_carrier r /\
        z IN ring_carrier r /\ w IN ring_carrier r /\
        ring_mul r e d = ring_1 r /\
        w = ring_add r (ring_1 r) (ring_mul r d z)
        ==> ring_mul r e (ring_sub r w (ring_1 r)) = z`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let RING_CONGRUENCE_ONE_RECOVER = prove
 (`!r (d:A) e w.
        d IN ring_carrier r /\ e IN ring_carrier r /\
        w IN ring_carrier r /\ ring_mul r d e = ring_1 r
        ==> w = ring_add r (ring_1 r)
                  (ring_mul r d (ring_mul r e (ring_sub r w (ring_1 r))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let OPEN_IN_INTEGRAL_FINITE_UNIT_CONGRUENCE = prove
 (`!(r:A ring) d.
        dedekind_domain r /\ ring_unit (finite_adele_ring (r:A ring)) d
        ==> open_in (finite_idele_topology r)
            {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
            (subring_generated (finite_adele_ring (r:A ring))
            (integral_finite_adeles (r:A ring))) w /\ ?z. z IN
            (integral_finite_adeles (r:A ring)) /\ w = ring_add
            (finite_adele_ring (r:A ring)) (ring_1 (finite_adele_ring (r:A
            ring))) (ring_mul (finite_adele_ring (r:A ring)) (d) z)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
  GEN_REWRITE_TAC LAND_CONV [subring_of] THEN REWRITE_TAC[SUBSET] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
       (finite_adele_ring (r:A ring)) /\
    ring_inv (finite_adele_ring (r:A ring)) d IN ring_carrier
        (finite_adele_ring (r:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
       (subring_generated (finite_adele_ring (r:A ring))
       (integral_finite_adeles (r:A ring))) w /\ ?z. z IN
       (integral_finite_adeles (r:A ring)) /\ w = ring_add (finite_adele_ring
       (r:A ring)) (ring_1 (finite_adele_ring (r:A ring))) (ring_mul
       (finite_adele_ring (r:A ring)) (d) z)} =
    {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
        (subring_generated (finite_adele_ring (r:A ring))
        (integral_finite_adeles (r:A ring))) w} INTER
    {w | w IN topspace(finite_idele_topology r) /\
         ring_mul (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring
             (r:A ring)) d)
           (ring_sub (finite_adele_ring (r:A ring)) w (ring_1
               (finite_adele_ring (r:A ring)))) IN (integral_finite_adeles (r:A
               ring))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `w:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_CASES_TAC `ring_unit (subring_generated (finite_adele_ring (r:A ring))
        (integral_finite_adeles (r:A ring)))
        (w:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(w:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
         (integral_finite_adeles (r:A ring)) /\ ring_unit (finite_adele_ring
         (r:A ring)) w /\
      w IN ring_carrier (finite_adele_ring (r:A ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT;
                    RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN
         `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
      SUBGOAL_THEN
       `ring_mul (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring
           (r:A ring)) d)
          (ring_sub (finite_adele_ring (r:A ring)) w (ring_1 (finite_adele_ring
              (r:A ring)))) = z`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_CONGRUENCE_ONE_QUOTIENT THEN
        EXISTS_TAC `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
            ASM_SIMP_TAC[RING_MUL_LINV];
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN
      EXISTS_TAC
       `ring_mul (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring
           (r:A ring)) d)
          (ring_sub (finite_adele_ring (r:A ring)) w (ring_1 (finite_adele_ring
              (r:A ring))))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_CONGRUENCE_ONE_RECOVER THEN
      ASM_SIMP_TAC[RING_MUL_RINV]];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_INTER THEN
  ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_IDELES] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `finite_adele_topology (r:A ring)` THEN
  ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY];
    MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                 CONTINUOUS_MAP_FINITE_IDELE_INCLUSION] THEN
    REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The congruence units have finite index in the integral finite unit        *)
(* ideles (an open subgroup of a compact group): representatives w i, i < n, *)
(* of the cosets, each finite idele lying in at most one coset.              *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_QUOTIENT_CANCEL = prove
 (`!r (a:A) b v vi.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        v IN ring_carrier r /\ vi IN ring_carrier r /\
        ring_mul r v vi = ring_1 r
        ==> ring_mul r (ring_mul r a v) (ring_mul r b vi) = ring_mul r a b`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let INTEGRAL_FINITE_UNIT_CONGRUENCE_COSETS = prove
 (`!(r:A ring) d.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        ring_unit (finite_adele_ring (r:A ring)) d /\ d IN
            (integral_finite_adeles (r:A ring))
        ==> ?n (w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool).
              0 < n /\
              (!i. i < n ==> w i IN {w:(A->bool)->(num->A->bool)#(num->A->
                  bool)->bool | ring_unit (subring_generated (finite_adele_ring
                  (r:A ring)) (integral_finite_adeles (r:A ring))) w}) /\
              (!v. v IN {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
                  ring_unit (subring_generated (finite_adele_ring (r:A ring))
                  (integral_finite_adeles (r:A ring))) w}
                   ==> ?i. i < n /\
                           ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                            (finite_adele_ring (r:A ring)) (w i)) v IN
                           {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
                            ring_unit (subring_generated (finite_adele_ring
                            (r:A ring)) (integral_finite_adeles (r:A ring))) w
                            /\ ?z. z IN (integral_finite_adeles (r:A ring)) /\
                            w = ring_add (finite_adele_ring (r:A ring)) (ring_1
                            (finite_adele_ring (r:A ring))) (ring_mul
                            (finite_adele_ring (r:A ring)) (d) z)}) /\
              (!i j. i < n /\ j < n /\
                     ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                         (finite_adele_ring (r:A ring)) (w i)) (w j) IN
                     {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
                         ring_unit (subring_generated (finite_adele_ring (r:A
                         ring)) (integral_finite_adeles (r:A ring))) w /\ ?z. z
                         IN (integral_finite_adeles (r:A ring)) /\ w = ring_add
                         (finite_adele_ring (r:A ring)) (ring_1
                         (finite_adele_ring (r:A ring))) (ring_mul
                         (finite_adele_ring (r:A ring)) (d) z)}
                     ==> i = j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
      (subring_generated (finite_adele_ring (r:A ring)) (integral_finite_adeles
      (r:A ring))) w} subgroup_of unit_group (finite_adele_ring (r:A ring))`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `{}:(A->bool)->bool`]
      FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
    ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN `{w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
      (subring_generated (finite_adele_ring (r:A ring)) (integral_finite_adeles
      (r:A ring))) w /\ ?z. z IN (integral_finite_adeles (r:A ring)) /\ w =
      ring_add (finite_adele_ring (r:A ring)) (ring_1 (finite_adele_ring (r:A
      ring))) (ring_mul (finite_adele_ring (r:A ring)) (d) z)} subgroup_of
      unit_group (finite_adele_ring (r:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_FINITE_UNIT_CONGRUENCE_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
      (subring_generated (finite_adele_ring (r:A ring)) (integral_finite_adeles
      (r:A ring))) w /\ ?z. z IN (integral_finite_adeles (r:A ring)) /\ w =
      ring_add (finite_adele_ring (r:A ring)) (ring_1 (finite_adele_ring (r:A
      ring))) (ring_mul (finite_adele_ring (r:A ring)) (d) z)} SUBSET
      {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
      (subring_generated (finite_adele_ring (r:A ring)) (integral_finite_adeles
      (r:A ring))) w}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
      (subring_generated (finite_adele_ring (r:A ring)) (integral_finite_adeles
      (r:A ring))) w /\ ?z. z IN (integral_finite_adeles (r:A ring)) /\ w =
      ring_add (finite_adele_ring (r:A ring)) (ring_1 (finite_adele_ring (r:A
      ring))) (ring_mul (finite_adele_ring (r:A ring)) (d) z)} subgroup_of
      (subgroup_generated (unit_group (finite_adele_ring (r:A ring)))
      {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
      (subring_generated (finite_adele_ring (r:A ring)) (integral_finite_adeles
      (r:A ring))) w})` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {left_coset (subgroup_generated (unit_group (finite_adele_ring (r:A
       ring))) {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
       (subring_generated (finite_adele_ring (r:A ring))
       (integral_finite_adeles (r:A ring))) w}) x
       {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
       (subring_generated (finite_adele_ring (r:A ring))
       (integral_finite_adeles (r:A ring))) w /\ ?z. z IN
       (integral_finite_adeles (r:A ring)) /\ w = ring_add (finite_adele_ring
       (r:A ring)) (ring_1 (finite_adele_ring (r:A ring))) (ring_mul
       (finite_adele_ring (r:A ring)) (d) z)} |x| x IN group_carrier
       (subgroup_generated (unit_group (finite_adele_ring (r:A ring)))
       {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
       (subring_generated (finite_adele_ring (r:A ring))
       (integral_finite_adeles (r:A ring))) w})}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPACT_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `(subtopology (finite_idele_topology (r:A ring))
        {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
        (subring_generated (finite_adele_ring (r:A ring))
        (integral_finite_adeles (r:A ring))) w})` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_SUBGROUP THEN
      ASM_SIMP_TAC[TOPOLOGICAL_GROUP_FINITE_IDELES];
      MATCH_MP_TAC COMPACT_SPACE_SUBTOPOLOGY THEN
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_IDELES THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN EXISTS_TAC
          `{w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
          (subring_generated (finite_adele_ring (r:A ring))
          (integral_finite_adeles (r:A ring))) w /\ ?z. z IN
          (integral_finite_adeles (r:A ring)) /\ w = ring_add
          (finite_adele_ring (r:A ring)) (ring_1 (finite_adele_ring (r:A
          ring))) (ring_mul (finite_adele_ring (r:A ring)) (d) z)}` THEN
      ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_UNIT_CONGRUENCE] THEN
      UNDISCH_TAC `{w:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
          ring_unit (subring_generated (finite_adele_ring (r:A ring))
          (integral_finite_adeles (r:A ring))) w /\ ?z. z IN
          (integral_finite_adeles (r:A ring)) /\ w = ring_add
          (finite_adele_ring (r:A ring)) (ring_1 (finite_adele_ring (r:A
          ring))) (ring_mul (finite_adele_ring (r:A ring)) (d) z)} SUBSET
          {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
          (subring_generated (finite_adele_ring (r:A ring))
          (integral_finite_adeles (r:A ring))) w}` THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(subgroup_generated (unit_group (finite_adele_ring (r:A
      ring))) {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
      (subring_generated (finite_adele_ring (r:A ring)) (integral_finite_adeles
      (r:A ring))) w})`; `{w:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
      ring_unit (subring_generated (finite_adele_ring (r:A ring))
      (integral_finite_adeles (r:A ring))) w /\ ?z. z IN
      (integral_finite_adeles (r:A ring)) /\ w = ring_add (finite_adele_ring
      (r:A ring)) (ring_1 (finite_adele_ring (r:A ring))) (ring_mul
      (finite_adele_ring (r:A ring)) (d) z)}`] LEFT_COSET_REPRESENTATIVES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP] THEN
  W(fun (asl,gl) ->
      let c = find_term (fun t -> is_comb t && is_const(rator t) &&
                                  fst(dest_const(rator t)) = "CARD") gl in
      DISCH_THEN(X_CHOOSE_THEN
          `w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool`
          STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [c;
          `w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool`]) THEN
  ASM_REWRITE_TAC[]);;

let INTEGRAL_FINITE_UNIT_CONGRUENCE_REPRESENTATIVES = prove
 (`!(r:A ring) d.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        ring_unit (finite_adele_ring (r:A ring)) d /\ d IN
            (integral_finite_adeles (r:A ring))
        ==> ?n (w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool).
              0 < n /\
              (!i. i < n ==> ring_unit (subring_generated (finite_adele_ring
                  (r:A ring)) (integral_finite_adeles (r:A ring))) (w i)) /\
              (!v. ring_unit (subring_generated (finite_adele_ring (r:A ring))
                  (integral_finite_adeles (r:A ring))) v
                   ==> ?i. i < n /\
                           ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                            (finite_adele_ring (r:A ring)) (w i)) v IN
                           {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
                            ring_unit (subring_generated (finite_adele_ring
                            (r:A ring)) (integral_finite_adeles (r:A ring))) w
                            /\ ?z. z IN (integral_finite_adeles (r:A ring)) /\
                            w = ring_add (finite_adele_ring (r:A ring)) (ring_1
                            (finite_adele_ring (r:A ring))) (ring_mul
                            (finite_adele_ring (r:A ring)) (d) z)}) /\
              (!v i j. ring_unit (finite_adele_ring (r:A ring)) v /\ i < n /\ j
                  < n /\
                       ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                           (finite_adele_ring (r:A ring)) (w i)) v IN
                       {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
                           ring_unit (subring_generated (finite_adele_ring (r:A
                           ring)) (integral_finite_adeles (r:A ring))) w /\ ?z.
                           z IN (integral_finite_adeles (r:A ring)) /\ w =
                           ring_add (finite_adele_ring (r:A ring)) (ring_1
                           (finite_adele_ring (r:A ring))) (ring_mul
                           (finite_adele_ring (r:A ring)) (d) z)} /\
                       ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                           (finite_adele_ring (r:A ring)) (w j)) v IN
                       {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool |
                           ring_unit (subring_generated (finite_adele_ring (r:A
                           ring)) (integral_finite_adeles (r:A ring))) w /\ ?z.
                           z IN (integral_finite_adeles (r:A ring)) /\ w =
                           ring_add (finite_adele_ring (r:A ring)) (ring_1
                           (finite_adele_ring (r:A ring))) (ring_mul
                           (finite_adele_ring (r:A ring)) (d) z)}
                       ==> i = j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_FINITE_UNIT_CONGRUENCE_COSETS) THEN
  SUBGOAL_THEN `!x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x IN
      {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
      (subring_generated (finite_adele_ring (r:A ring)) (integral_finite_adeles
      (r:A ring))) w} <=> ring_unit (subring_generated (finite_adele_ring (r:A
      ring)) (integral_finite_adeles (r:A ring))) x`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring (r:A ring))
       ((w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool) i) /\ ring_unit
       (finite_adele_ring (r:A ring)) (w j)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_unit (subring_generated (finite_adele_ring (r:A ring))
         (integral_finite_adeles (r:A ring)))
         ((w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool) i) /\
         ring_unit (subring_generated (finite_adele_ring (r:A ring))
         (integral_finite_adeles (r:A ring))) (w j)`
    MP_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring (r:A
       ring)) ((w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool) i)) (w
       j) =
    ring_mul (finite_adele_ring (r:A ring)) (ring_mul (finite_adele_ring (r:A
        ring)) (ring_inv (finite_adele_ring (r:A ring)) (w i)) v)
      (ring_inv (finite_adele_ring (r:A ring)) (ring_mul (finite_adele_ring
          (r:A ring)) (ring_inv (finite_adele_ring (r:A ring)) (w j)) v))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_INV_MUL; RING_INV; RING_UNIT_IN_CARRIER;
                 RING_INV_INV] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_UNIT_QUOTIENT_CANCEL THEN
    ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_RINV];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_FINITE_UNIT_CONGRUENCE_SUBGROUP o
    last o CONJUNCTS) THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ginv") (LABEL_TAC "gmul")))) THEN
  USE_THEN "gmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ginv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Ideles: the unit ideles outside the empty set. (The integral for the      *)
(* s-part measure of a complex function is                                   *)
(* CBDRSP_S_PART_MEASURE_INTEGRAL_PART of FLT/cbd_rs_euler.ml.)              *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_EMPTY = prove
 (`!(k:A ring) u.
        number_field k
        ==> (u IN unit_ideles_outside k {} <=>
             ring_unit (adele_ring k) u /\ ring_unit (subring_generated
                 (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) (SND u))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_EMPTY; DEDEKIND_RING_OF_INTEGERS;
               IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Four small general lemmas (ideles, finite adeles, 2 x 2 matrices,         *)
(* measure spaces).                                                          *)
(* ------------------------------------------------------------------------- *)

(* The part of an idele at the empty set of primes.                          *)

let IDELE_PART_AT_EMPTY = prove
 (`!(k:A ring) (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)).
        idele_part_at k {} x = (FST
            x,(ring_1(finite_adele_ring(ring_of_integers k))))`,
  REWRITE_TAC[idele_part_at; FINITE_ADELE_RING; NOT_IN_EMPTY]);;

(* A finite adele with nonnegative valuations is integral.                   *)

let INTEGRAL_FINITE_ADELES_NONNEG_VALUATION = prove
 (`!(r:A ring) (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ x IN ring_carrier (finite_adele_ring (r:A ring))
            /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> x P = ring_0 (fraction_ring(adic_completion_ring (r:A ring)
                 P)) \/ &0 <= finite_adele_valuation r P x)
        ==> x IN (integral_finite_adeles (r:A ring))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
      `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_VALUATION_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The inverse of a diagonal 2 x 2 matrix.                                   *)

let RING_MATRIX_INV_MAT2_DIAGONAL = prove
 (`!(r:A ring) a b.
        ring_unit r a /\ ring_unit r b
        ==> ring_matrix_inv r (ring_mat2 a (ring_0 r) (ring_0 r) b) =
            ring_mat2 (ring_inv r a) (ring_0 r) (ring_0 r) (ring_inv r b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier r /\ b IN ring_carrier r /\
    ring_inv r a IN ring_carrier r /\ ring_inv r b IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_mul r (ring_inv r a) (ring_inv r b)) b =
    ring_inv r (a:A) /\
    ring_mul r (ring_mul r (ring_inv r a) (ring_inv r b)) a =
    ring_inv r (b:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID];
      SUBGOAL_THEN
       `ring_mul r (ring_inv r a) (ring_inv r b) =
        ring_mul r (ring_inv r b) (ring_inv r (a:A))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV; RING_MUL_RID]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_SUB_RZERO; RING_NEG_0; RING_MUL; RING_INV_MUL]);;

(* An integrable function cut off to a measurable set.                       *)

let MEASURE_INTEGRABLE_ON_MEASURABLE_SET = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->complex).
        e IN measure_sets m /\ measure_integrable m f
        ==> measure_integrable m (\x. if x IN e then f x else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `e:A->bool`; `f:A->complex`]
    MEASURE_INTEGRAL_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_RESTRICT_MEASURE_OF_INTEGRABLE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* t |-> diag(t,1) is continuous from the ideles of a number field to        *)
(* GL2 of its adeles.                                                        *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_IDELE_DIAGONAL_GL2 = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (idele_topology k,
              general_linear_topology (adele_ring k) (adele_topology k))
             (\t. (ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
                 (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                 (num->A->bool)#(num->A->bool)->bool))^2^2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (idele_topology (k:A ring),adele_topology k)
       (\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (idele_topology (k:A ring),adele_topology k)
      (\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool). ring_inv (adele_ring k) x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool). ring_inv (adele_ring (k:A ring)) x) =
      (\x. x) o group_inv (unit_group(adele_ring k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_GROUP_IDELES) THEN
    SIMP_TAC[topological_group];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). c IN ring_carrier(adele_ring (k:A ring))
              ==> continuous_map (idele_topology k,adele_topology k)
                    (\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool). c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(i:num) (j:num).
        continuous_map (idele_topology (k:A ring),adele_topology k)
          (\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool). (ring_mat2 (ring_inv (adele_ring k) x)
                        (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                            bool)->(num->A->bool)#(num->A->bool)->
                            bool))^2^2)$i$j)
        ==> continuous_map (idele_topology k,adele_topology k)
              (\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                  bool)->bool). (ring_matrix_inv (adele_ring k) (ring_mat2 (x)
                  (ring_0(adele_ring k)) (ring_0(adele_ring k))
                  (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool))^2^2))$i$j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool). (ring_mat2 (ring_inv (adele_ring (k:A ring)) x)
                   (ring_0(adele_ring k)) (ring_0(adele_ring k))
                   (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                       (num->A->bool)#(num->A->bool)->bool))^2^2)$i$j` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
                 RING_MATRIX_INV_MAT2_DIAG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY;
               IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_UNIT_IN_CARRIER; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_2] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC] THEN
  MP_TAC(ARITH_RULE
   `1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
    ==> (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_0; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* A unit idele outside s is its s-part times a unit idele outside s with    *)
(* trivial s-part; dividing an idele by a uniformizer idele lowers one       *)
(* valuation by 1.                                                           *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_SPLIT = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ u IN unit_ideles_outside k s
        ==> ?w. w IN unit_ideles_outside k s /\
                idele_part_at k s w = ring_1(adele_ring k) /\
                ring_mul (adele_ring k) w (idele_part_at k s u) = u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool)) IN unit_ideles_outside (k:A ring) s` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `p = idele_part_at (k:A ring) s
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
      (p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN MATCH_MP_TAC IDELE_PART_AT_UNIT THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN s)
        ==> SND(p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)) q =
            ring_1(fraction_ring(adic_completion_ring
              (ring_of_integers k) q))`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    REWRITE_TAC[idele_part_at; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS]
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)) IN unit_ideles_outside (k:A ring) s` ASSUME_TAC THENL
   [MATCH_MP_TAC UNIT_IDELES_OUTSIDE_TRIVIAL_OFF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_part_at (k:A ring) s
      (p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) = p` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_PART_AT_EQ_SELF THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`]
    UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of; CONJUNCT2 UNIT_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (ring_mul (adele_ring k)
       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) ((ring_inv (adele_ring k) (p)))) /\
    (ring_mul (adele_ring k)
        (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) ((ring_inv (adele_ring k) (p)))) IN unit_ideles_outside k s /\
    ring_mul (adele_ring k) (ring_mul (adele_ring k)
        (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)) ((ring_inv (adele_ring k) (p)))) p = u`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                   RING_MUL_LINV; RING_MUL_RID]];
    ALL_TAC] THEN
  EXISTS_TAC `(ring_mul (adele_ring (k:A ring))
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) ((ring_inv (adele_ring k) (p))))` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`adele_ring (k:A ring)`;
      `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] THEN
  ASM_SIMP_TAC[RING_1; RING_UNIT_IN_CARRIER; IDELE_PART_AT_UNIT;
               RING_UNIT_IMP_REGULAR; RING_MUL_LID] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
                 `(ring_mul (adele_ring (k:A ring))
                     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)) ((ring_inv (adele_ring k) (p))))`;
                     `p:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)`]
    IDELE_PART_AT_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let IDELE_UNIFORMIZER_DIV = prove
 (`!(k:A ring) P (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)).
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ ring_unit (adele_ring k) u
        ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) ((ring_inv
            (adele_ring k) ((uniformizer_idele k P)))) (u)) /\
            (ring_mul (adele_ring k) ((uniformizer_idele k P)) ((ring_mul
                (adele_ring k) ((ring_inv (adele_ring k) ((uniformizer_idele k
                P)))) (u)))) = u /\
            (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                 ==> finite_adele_valuation (ring_of_integers k) Q
                     (SND((ring_mul (adele_ring k) ((ring_inv (adele_ring k)
                     ((uniformizer_idele k P)))) (u)))) =
                     finite_adele_valuation (ring_of_integers k) Q (SND(u)) -
                         (if Q = P then &1 else &0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL_RINV_CANCEL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`; `(uniformizer_idele (k:A ring) P)`; `Q:A->bool`]
    IDELE_FINITE_VALUATION_MUL_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(ring_inv (adele_ring (k:A ring))
      ((uniformizer_idele k P)))`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`; `Q:A->bool`]
    IDELE_FINITE_VALUATION_MUL_INV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_INV]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(if (Q:A->bool) = P then &1 else &0):int`,`c:int`) THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A multiplicative function chi of the ideles that is 1 on the unit ideles  *)
(* outside s with trivial s-part is, at an idele u with nonnegative          *)
(* valuations outside s, chi of the s-part of u times the product over the   *)
(* primes P outside s of chi(uniformizer at P)^(v_P(u)).                     *)
(* First the case of a unit idele outside s, then one more prime (induction  *)
(* on its valuation), then finitely many primes.                             *)
(* ------------------------------------------------------------------------- *)

let IDELE_MULTIPLICATIVE_FACTORIZATION_BASE = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex) u.
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\
        (!w. w IN unit_ideles_outside k s /\
             idele_part_at k s w = ring_1(adele_ring k)
             ==> chi w = Cx(&1)) /\
        u IN unit_ideles_outside k s
        ==> chi u = chi(idele_part_at k s u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mult")
   (CONJUNCTS_THEN2 (LABEL_TAC "triv") ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    IDELE_PART_AT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "wu")))) THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
       (w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) /\
    ring_unit (adele_ring k) (idele_part_at k s
        (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
         A->bool)->bool)) IN unit_ideles_outside (k:A ring) s` THEN
      SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
      MATCH_MP_TAC IDELE_PART_AT_UNIT THEN
      UNDISCH_TAC `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool)) IN unit_ideles_outside (k:A ring) s` THEN
      SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]];
    ALL_TAC] THEN
  USE_THEN "wu" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  SUBGOAL_THEN
   `(chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex) (ring_mul (adele_ring (k:A ring)) w (idele_part_at k s
       u)) =
    chi w * chi(idele_part_at k s u)`
  SUBST1_TAC THENL
   [USE_THEN "mult" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)->complex) w = Cx(&1)` SUBST1_TAC THENL
   [USE_THEN "triv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

let IDELE_MULTIPLICATIVE_FACTORIZATION_STEP = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex) t P0.
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\ FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\
        prime_ideal (ring_of_integers k) P0 /\ ~(P0 = {ring_0 k}) /\ ~(P0 IN s)
            /\ ~(P0 IN t) /\
        (!u. ring_unit (adele_ring k) (u) /\ (!P. prime_ideal (ring_of_integers
            k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s) ==> &0 <=
            finite_adele_valuation (ring_of_integers k) P (SND(u))) /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            s) /\ ~(P IN (t)) ==> finite_adele_valuation (ring_of_integers k) P
            (SND(u)) = &0) ==> chi (u) = chi(idele_part_at k s (u)) * cproduct
            (t) (\P. chi(uniformizer_idele k P) pow
            num_of_int(finite_adele_valuation (ring_of_integers k) P
            (SND(u)))))
        ==> !n u. (ring_unit (adele_ring k) (u) /\ (!P. prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s) ==> &0 <=
            finite_adele_valuation (ring_of_integers k) P (SND(u))) /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            s) /\ ~(P IN (P0 INSERT t)) ==> finite_adele_valuation
            (ring_of_integers k) P (SND(u)) = &0)) /\ finite_adele_valuation
            (ring_of_integers k) P0 (SND(u)) = &n
                  ==> chi (u) = chi(idele_part_at k s (u)) * cproduct (P0
                      INSERT t) (\P. chi(uniformizer_idele k P) pow
                      num_of_int(finite_adele_valuation (ring_of_integers k) P
                      (SND(u))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mult")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tp")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`] UNIFORMIZER_IDELE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool).
        cproduct (P0 INSERT t)
          (\P. (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
              A->bool)->bool)->complex)(uniformizer_idele (k:A ring) P) pow
               num_of_int(finite_adele_valuation (ring_of_integers k) P
                   (SND(u)))) =
        chi(uniformizer_idele k P0) pow num_of_int(finite_adele_valuation
            (ring_of_integers k) P0 (SND(u))) *
        cproduct t
          (\P. chi(uniformizer_idele k P) pow num_of_int(finite_adele_valuation
              (ring_of_integers k) P (SND(u))))`
  (LABEL_TAC "ins") THENL
   [GEN_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP (CONJUNCT2 CPRODUCT_CLAUSES) th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)` THEN STRIP_TAC THEN
    USE_THEN "ins" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM; complex_pow; COMPLEX_MUL_LID] THEN
    USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(P:A->bool) = P0` THENL
     [ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ihn") THEN
  X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nn")
     (LABEL_TAC "zo"))) (LABEL_TAC "un")) THEN
  MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    IDELE_UNIFORMIZER_DIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool) = (ring_mul (adele_ring (k:A ring)) ((ring_inv (adele_ring
      k) ((uniformizer_idele k P0)))) (u))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "uv")
   (LABEL_TAC "vv"))) THEN
  SUBGOAL_THEN `finite_adele_valuation (ring_of_integers (k:A ring)) P0
      (SND(v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) = &n` (LABEL_TAC "vn") THENL
   [USE_THEN "vv" (MP_TAC o SPEC `P0:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "un" SUBST1_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\ ~(P
       = P0) ==> finite_adele_valuation (ring_of_integers k) P
       (SND(v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))) = finite_adele_valuation (ring_of_integers k) P
       (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)))`
  (LABEL_TAC "vo") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "vv" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO];
    ALL_TAC] THEN
  REMOVE_THEN "ihn" (MP_TAC o SPEC
      `v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `P:A->bool` THENL
     [STRIP_TAC THEN ASM_CASES_TAC `(P:A->bool) = P0` THENL
       [ASM_REWRITE_TAC[INT_POS];
        USE_THEN "vo" (MP_TAC o SPEC `P:A->bool`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN STRIP_TAC THEN
      USE_THEN "vo" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "zo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_INSERT]];
    ALL_TAC] THEN
  USE_THEN "ins" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "iv") THEN
  SUBGOAL_THEN
   `cproduct t
      (\P. (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->complex)(uniformizer_idele (k:A ring) P) pow
           num_of_int(finite_adele_valuation (ring_of_integers k) P
               (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool))))) =
    cproduct t
      (\P. chi(uniformizer_idele k P) pow num_of_int(finite_adele_valuation
          (ring_of_integers k) P (SND(v:((A->complex)->complex)#((A->bool)->
          (num->A->bool)#(num->A->bool)->bool)))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "tp" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "vo" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `(P:A->bool) IN t` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex) u = chi(uniformizer_idele (k:A ring) P0) *
       chi(v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))`
  SUBST1_TAC THENL
   [USE_THEN "uv" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    USE_THEN "mult" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `idele_part_at (k:A ring) s
       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) = idele_part_at k s
       (v:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))`
  SUBST1_TAC THENL
   [USE_THEN "uv" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC IDELE_PART_AT_UNIFORMIZER_MUL THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  USE_THEN "iv" SUBST1_TAC THEN
  USE_THEN "un" SUBST1_TAC THEN USE_THEN "vn" SUBST1_TAC THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; complex_pow] THEN
  CONV_TAC COMPLEX_RING);;

let IDELE_MULTIPLICATIVE_FACTORIZATION_FINITE = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex).
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\
        (!w. w IN unit_ideles_outside k s /\
             idele_part_at k s w = ring_1(adele_ring k)
             ==> chi w = Cx(&1))
        ==> !t. FINITE t
                ==> (!P. P IN t ==> (prime_ideal (ring_of_integers k) P /\ ~(P
                    = {ring_0 k})) /\ ~(P IN s))
                    ==> !u. ring_unit (adele_ring k) (u) /\ (!P. prime_ideal
                        (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
                        s) ==> &0 <= finite_adele_valuation (ring_of_integers
                        k) P (SND(u))) /\ (!P. prime_ideal (ring_of_integers k)
                        P /\ ~(P = {ring_0 k}) /\ ~(P IN s) /\ ~(P IN (t)) ==>
                        finite_adele_valuation (ring_of_integers k) P (SND(u))
                        = &0) ==> chi (u) = chi(idele_part_at k s (u)) *
                        cproduct (t) (\P. chi(uniformizer_idele k P) pow
                        num_of_int(finite_adele_valuation (ring_of_integers k)
                        P (SND(u))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES; COMPLEX_MUL_RID] THEN
    X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)` THEN STRIP_TAC THEN
    MATCH_MP_TAC IDELE_MULTIPLICATIVE_FACTORIZATION_BASE THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P0:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iht") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tp")) THEN
  REMOVE_THEN "iht" MP_TAC THEN
  ANTS_TAC THENL [USE_THEN "tp" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nn") (LABEL_TAC "zo"))) THEN
  SUBGOAL_THEN `?n. finite_adele_valuation (ring_of_integers (k:A ring)) P0
      (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))) = &n`
   (X_CHOOSE_THEN `n:num` (LABEL_TAC "un"))
  THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN USE_THEN "nn" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
      `chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex`;
                 `t:(A->bool)->bool`; `P0:A->bool`]
    IDELE_MULTIPLICATIVE_FACTORIZATION_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    USE_THEN "tp" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`n:num`;
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`])] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

let IDELE_MULTIPLICATIVE_FACTORIZATION = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex) u.
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\
        (!w. w IN unit_ideles_outside k s /\
             idele_part_at k s w = ring_1(adele_ring k)
             ==> chi w = Cx(&1)) /\
        ring_unit (adele_ring k) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            s) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u)))
        ==> chi u =
            chi(idele_part_at k s u) *
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN s) /\ ~(finite_adele_valuation (ring_of_integers
                k) P (SND(u)) = &0)}
              (\P. chi(uniformizer_idele k P) pow
                  num_of_int(finite_adele_valuation (ring_of_integers k) P
                  (SND(u))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
      `chi:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex`]
    IDELE_MULTIPLICATIVE_FACTORIZATION_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
      ~(P = {ring_0 k}) /\ ~(P IN s) /\ ~(finite_adele_valuation
      (ring_of_integers k) P (SND(u:((A->complex)->complex)#((A->bool)->(num->
      A->bool)#(num->A->bool)->bool))) = &0)}`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
           ~(finite_adele_valuation (ring_of_integers k) P
               (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                   A->bool)->bool))) = &0)}` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
         `SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))`]
        FINITE_ADELE_VALUATION_FINITE) THEN
      REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; IDELE_FINITE_PART];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  GEN_TAC THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Products of factors >= 1 are monotone in the index set; the partial       *)
(* Euler products of the Dedekind zeta function at real x > 1 are bounded    *)
(* (by Re zeta_k(x)); N(P)^(-x) lies in (0,1/2).                             *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_MONO_SUBSET_GE_1 = prove
 (`!(f:A->real) s t.
        FINITE t /\ s SUBSET t /\ (!x. x IN t ==> &1 <= f x)
        ==> product s f <= product t f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(s:A->bool) /\ FINITE(t DIFF s:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; FINITE_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `product t (f:A->real) = product s f * product (t DIFF s) f`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `t = (s:A->bool) UNION (t DIFF s)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
    THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC PRODUCT_UNION THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&1 <= y ==> &0 <= y`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `product (t DIFF s) (\x:A. &1)` THEN CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_ONE; REAL_LE_REFL]; ALL_TAC] THEN
    MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[REAL_POS; IN_DIFF] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let NUMBER_FIELD_PRIME_NORM_RPOW_NEG = prove
 (`!(k:A ring) P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ &1 < x
        ==> &2 <= &(ideal_norm (ring_of_integers k) P) /\
            &(ideal_norm (ring_of_integers k) P) rpow (--x) = inv(&(ideal_norm
                (ring_of_integers k) P) rpow x) /\
            &1 < &(ideal_norm (ring_of_integers k) P) rpow x /\
            &0 < &(ideal_norm (ring_of_integers k) P) rpow (--x) /\
            &(ideal_norm (ring_of_integers k) P) rpow (--x) < &1 / &2 /\
            &0 < inv(&(ideal_norm (ring_of_integers k) P) rpow x) /\
            inv(&(ideal_norm (ring_of_integers k) P) rpow x) < &1 / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `&2 < &(ideal_norm (ring_of_integers (k:A ring)) P) rpow x`
      ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&(ideal_norm (ring_of_integers (k:A ring)) P) rpow &1` THEN
        CONJ_TAC THENL
     [ASM_REWRITE_TAC[RPOW_POW; REAL_POW_1];
      MATCH_MP_TAC RPOW_MONO_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < inv(&(ideal_norm (ring_of_integers (k:A ring)) P) rpow x) /\
       inv(&(ideal_norm (ring_of_integers k) P) rpow x) < &1 / &2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NUMBER_FIELD_EULER_PRODUCT_PARTIAL_BOUND = prove
 (`!(k:A ring) x.
        number_field k /\ &1 < x
        ==> ?b. !u. FINITE u /\ (!q. q IN u ==> prime_ideal (ring_of_integers
            k) q /\ ~(q = {ring_0 k}))
                    ==> product u
                          (\q. inv(&1 - inv(&(ideal_norm (ring_of_integers k)
                            q) rpow x))) <= b`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `Re(dedekind_zeta (k:A ring) (Cx x))` THEN
  X_GEN_TAC `u:(A->bool)->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_LBOUND) THEN
  EXISTS_TAC
   `\n. product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                     ~(P = {ring_0 k}) /\
                     ideal_norm (ring_of_integers k) P <= n}
                (\P:A->bool. inv(&1 - inv(&(ideal_norm (ring_of_integers k) P)
                    rpow x)))` THEN
  ASM_SIMP_TAC[DEDEKIND_ZETA_EULER_PRODUCT_REAL;
               TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MP_TAC(ISPECL
   [`\q:A->bool. ideal_norm (ring_of_integers (k:A ring)) q`;
    `u:(A->bool)->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC PRODUCT_MONO_SUBSET_GE_1 THEN
  ASM_SIMP_TAC[NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `x:real`]
      NUMBER_FIELD_PRIME_NORM_RPOW_NEG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The local-global rule for the coset 1 + d OHAT: a finite adele w that is  *)
(* 1 + d z at the primes of sb (z integral) and integral at the other        *)
(* primes, where d is a unit, lies in 1 + d OHAT.                            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_FINITE_ADELE_CONGRUENCE_LOCAL_GLOBAL = prove
 (`!(r:A ring) (sb:(A->bool)->bool)
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (w:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ ring_unit (finite_adele_ring (r:A ring)) d /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ ~(P IN sb)
             ==> finite_adele_valuation r P d = &0) /\
        z IN (integral_finite_adeles (r:A ring)) /\ w IN ring_carrier
            (finite_adele_ring (r:A ring)) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ P IN sb
             ==> w P = (ring_add (finite_adele_ring (r:A ring)) (ring_1
                 (finite_adele_ring (r:A ring)))
                          (ring_mul (finite_adele_ring (r:A ring)) d z)) P) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ ~(P IN sb)
             ==> w P IN (IMAGE (ring_fractionate (adic_completion_ring (r:A
                 ring) P) {a | ring_regular (adic_completion_ring r P) a})
                 (ring_carrier(adic_completion_ring r P))))
        ==> ?z'. z' IN (integral_finite_adeles (r:A ring)) /\
                 w = ring_add (finite_adele_ring (r:A ring)) (ring_1
                     (finite_adele_ring (r:A ring))) (ring_mul
                     (finite_adele_ring (r:A ring)) d z')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dv") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ws")
       (LABEL_TAC "wo"))))))) THEN
  SUBGOAL_THEN
   `(d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN ring_carrier
       (finite_adele_ring (r:A ring)) /\ (ring_inv (finite_adele_ring (r:A
       ring)) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
       ring_carrier (finite_adele_ring (r:A ring)) /\
    (ring_mul (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring (r:A
        ring)) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (ring_sub
        (finite_adele_ring (r:A ring))
        (w:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_1
        (finite_adele_ring (r:A ring))))) IN ring_carrier (finite_adele_ring
        (r:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL; RING_SUB;
                 RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(RESTRICTION {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0
      r})} (\P. if P IN sb then
      (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P else (ring_mul
      (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring (r:A ring))
      (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (ring_sub
      (finite_adele_ring (r:A ring))
      (w:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_1
      (finite_adele_ring (r:A ring))))) P)) IN (integral_finite_adeles (r:A
      ring))` ASSUME_TAC THENL
   [REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN COND_CASES_TAC THENL
     [UNDISCH_TAC `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
         (integral_finite_adeles (r:A ring))` THEN
      REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT;
                  IN_ELIM_THM] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL; FINITE_ADELE_RING_SUB_EVAL] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN
    REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `(ring_inv (finite_adele_ring
         (r:A ring)) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
        FINITE_ADELE_VALUATION_INTEGRAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      DISJ2_TAC THEN ASM_SIMP_TAC[FINITE_ADELE_VALUATION_INV] THEN
      USE_THEN "dv" (MP_TAC o SPEC `P:A->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      INT_ARITH_TAC;
      MATCH_MP_TAC IN_SUBRING_SUB THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN CONJ_TAC THENL
       [USE_THEN "wo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_1 THEN
        REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS]]];
    ALL_TAC] THEN
  EXISTS_TAC `(RESTRICTION {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}
      (\P. if P IN sb then (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
      else (ring_mul (finite_adele_ring (r:A ring)) (ring_inv
      (finite_adele_ring (r:A ring))
      (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (ring_sub
      (finite_adele_ring (r:A ring))
      (w:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_1
      (finite_adele_ring (r:A ring))))) P))` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(RESTRICTION {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0
      r})} (\P. if P IN sb then
      (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P else (ring_mul
      (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring (r:A ring))
      (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) (ring_sub
      (finite_adele_ring (r:A ring))
      (w:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_1
      (finite_adele_ring (r:A ring))))) P)) IN ring_carrier (finite_adele_ring
      (r:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}`; `\P:A->bool.
       ring_carrier (fraction_ring(adic_completion_ring (r:A ring) P))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ADELICGL2_FINITE_ADELE_CARTESIAN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ADELICGL2_FINITE_ADELE_CARTESIAN THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN COND_CASES_TAC THENL
   [USE_THEN "ws" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL; FINITE_ADELE_RING_SUB_EVAL] THEN
  MATCH_MP_TAC RING_CONGRUENCE_ONE_RECOVER THEN
  ASM_SIMP_TAC[ADELICGL2_FINITE_ADELE_EVAL; ETA_AX] THEN
  SUBGOAL_THEN
   `(ring_mul (finite_adele_ring (r:A ring))
       (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_inv
       (finite_adele_ring (r:A ring))
       (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool))) P = (ring_1
       (finite_adele_ring (r:A ring))) P`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RINV]; ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL]]);;

(* ========================================================================= *)
(* PART 2. The proof of RS_ZETA_TORUS_INTEGRALS.                             *)
(* ========================================================================= *)

(* ========================================================================= *)
(* The congruence unit ideles: the unit ideles (units at every finite prime) *)
(* whose finite part is 1 modulo a finite idele d.                           *)
(* ========================================================================= *)

let RSZT_IN_CD = prove
 (`!(k:A ring) d u.
        number_field k
        ==> (u IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} <=>
             ring_unit (adele_ring k) u /\ SND u IN
                 {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
                 (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) w /\ ?z. z IN
                 (integral_finite_adeles(ring_of_integers k)) /\ w = ring_add
                 (finite_adele_ring(ring_of_integers k))
                 (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                 (finite_adele_ring(ring_of_integers k)) (d) z)})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_EMPTY] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC]);;

let RSZT_CD_OPEN = prove
 (`!(k:A ring) d.
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
        ==> open_in (idele_topology k)
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)
       | u IN unit_ideles_outside (k:A ring) {} /\ ?z. z IN
       (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z)} =
    {u | u IN topspace(idele_topology k) /\ SND u IN
        {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
        (subring_generated (finite_adele_ring(ring_of_integers k))
        (integral_finite_adeles(ring_of_integers k))) w /\ ?z. z IN
        (integral_finite_adeles(ring_of_integers k)) /\ w = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z)}}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC
       `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN
    ASM_SIMP_TAC[RSZT_IN_CD] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `finite_idele_topology (ring_of_integers (k:A ring))` THEN
  ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_UNIT_CONGRUENCE;
               DEDEKIND_RING_OF_INTEGERS] THEN
  REWRITE_TAC[idele_topology; ETA_AX; CONTINUOUS_MAP_SND]);;

let RSZT_CD_MEASURABLE = prove
 (`!(k:A ring) d (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
        ==> {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} IN measure_sets
            mi`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  MATCH_MP_TAC RSZT_CD_OPEN THEN ASM_REWRITE_TAC[]);;

(* The translate of an idele by the inverse of (1,w0) lies in the congruence *)
(* unit ideles iff its finite part divided by w0 is a congruence unit.       *)

let RSZT_CD_TRANSLATE_MEM = prove
 (`!(k:A ring) d (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)) (w0:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        number_field k /\ ring_unit (adele_ring k) x /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) w0
        ==> (ring_mul (adele_ring k)
               (ring_inv (adele_ring k) ((ring_1(infinite_adele_ring k)),w0)) x
                   IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
                   z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                   ring_add (finite_adele_ring(ring_of_integers k))
                   (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                   (finite_adele_ring(ring_of_integers k)) (d) z)} <=>
             ring_mul (finite_adele_ring(ring_of_integers k)) (ring_inv
                 (finite_adele_ring(ring_of_integers k)) w0) (SND x) IN
                 {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
                 (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) w /\ ?z. z IN
                 (integral_finite_adeles(ring_of_integers k)) /\ w = ring_add
                 (finite_adele_ring(ring_of_integers k))
                 (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                 (finite_adele_ring(ring_of_integers k)) (d) z)})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) ((ring_1(infinite_adele_ring
      k)),(w0:(A->bool)->(num->A->bool)#(num->A->bool)->bool))` ASSUME_TAC
  THENL
   [REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
    ASM_REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RSZT_IN_CD; RING_UNIT_MUL; RING_UNIT_INV] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `k:A ring` ADELE_RING_FST_SND) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_INV th;
                 RING_INV; RING_UNIT_IN_CARRIER]));;

(* ------------------------------------------------------------------------- *)
(* Coset representatives of the congruence unit ideles in the unit ideles,   *)
(* with infinite part 1.                                                     *)
(* ------------------------------------------------------------------------- *)

let RSZT_CD_COSETS = prove
 (`!(k:A ring) d.
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ d IN (integral_finite_adeles(ring_of_integers k))
        ==> ?n (r:num->((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)).
              0 < n /\
              (!i. i < n
                   ==> ring_unit (adele_ring k) (r i) /\
                       FST(r i) = (ring_1(infinite_adele_ring k)) /\
                       r i IN unit_ideles_outside k {}) /\
              (!x. x IN unit_ideles_outside k {}
                   ==> ?i. i < n /\
                           ring_mul (adele_ring k)
                             (ring_inv (adele_ring k) (r i)) x IN
                            {u:((A->complex)->complex)#((A->bool)->(num->A->
                            bool)#(num->A->bool)->bool) | u IN
                            unit_ideles_outside k {} /\ ?z. z IN
                            (integral_finite_adeles(ring_of_integers k)) /\ SND
                            u = ring_add (finite_adele_ring(ring_of_integers
                            k)) (ring_1(finite_adele_ring(ring_of_integers k)))
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                            (d) z)}) /\
              (!x i j. ring_unit (adele_ring k) x /\ i < n /\ j < n /\
                       ring_mul (adele_ring k)
                         (ring_inv (adele_ring k) (r i)) x IN
                            {u:((A->complex)->complex)#((A->bool)->(num->A->
                            bool)#(num->A->bool)->bool) | u IN
                            unit_ideles_outside k {} /\ ?z. z IN
                            (integral_finite_adeles(ring_of_integers k)) /\ SND
                            u = ring_add (finite_adele_ring(ring_of_integers
                            k)) (ring_1(finite_adele_ring(ring_of_integers k)))
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                            (d) z)} /\
                       ring_mul (adele_ring k)
                         (ring_inv (adele_ring k) (r j)) x IN
                            {u:((A->complex)->complex)#((A->bool)->(num->A->
                            bool)#(num->A->bool)->bool) | u IN
                            unit_ideles_outside k {} /\ ?z. z IN
                            (integral_finite_adeles(ring_of_integers k)) /\ SND
                            u = ring_add (finite_adele_ring(ring_of_integers
                            k)) (ring_1(finite_adele_ring(ring_of_integers k)))
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                            (d) z)}
                       ==> i = j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    INTEGRAL_FINITE_UNIT_CONGRUENCE_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                 RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN
      `w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wu")
     (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un")))))) THEN
  SUBGOAL_THEN `!i. i < n ==> ring_unit (finite_adele_ring(ring_of_integers
      (k:A ring))) ((w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool) i)`
  (LABEL_TAC "wf") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "wu" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `\i:num. ((ring_1(infinite_adele_ring (k:A
      ring))),(w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool) i)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
        ((ring_1(infinite_adele_ring
        k)),(w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool) i)`
    ASSUME_TAC THENL
     [REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_EMPTY]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC
        `SND(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RSZT_CD_TRANSLATE_MEM];
    MAP_EVERY X_GEN_TAC [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)`; `i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) (ring_inv
         (finite_adele_ring(ring_of_integers k))
         ((w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool) i))
         (SND(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))) IN
      {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
          (subring_generated (finite_adele_ring(ring_of_integers k))
          (integral_finite_adeles(ring_of_integers k))) w /\ ?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ w = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)} /\
      ring_mul (finite_adele_ring(ring_of_integers k)) (ring_inv
          (finite_adele_ring(ring_of_integers k)) (w j)) (SND x) IN
          {w:(A->bool)->(num->A->bool)#(num->A->bool)->bool | ring_unit
          (subring_generated (finite_adele_ring(ring_of_integers k))
          (integral_finite_adeles(ring_of_integers k))) w /\ ?z. z IN
          (integral_finite_adeles(ring_of_integers k)) /\ w = ring_add
          (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`;
           `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
           `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)`;
                       `(w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                           i`] RSZT_CD_TRANSLATE_MEM) THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`k:A ring`;
            `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
            `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)`;
                       `(w:num->(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                           j`] RSZT_CD_TRANSLATE_MEM) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "un" MATCH_MP_TAC THEN EXISTS_TAC
        `SND(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))` THEN
    ASM_SIMP_TAC[IDELE_FINITE_PART]]);;

(* ------------------------------------------------------------------------- *)
(* The comparison of the s-part measure of the empty set with the Haar       *)
(* measure on the congruence unit ideles: a function of the infinite part    *)
(* has n times the integral over the congruence unit ideles as its integral  *)
(* for the s-part measure (n = the index).                                   *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_EMPTY_INTEGRAL_CONGRUENCE = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space) d.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\ d IN
            (integral_finite_adeles(ring_of_integers k))
        ==> ?n. 0 < n /\
                !h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                    bool)->bool)->complex.
                  (measure_integrable (s_part_measure k {} mi) h <=>
                   measure_integrable mi
                     (\u. if u IN {u:((A->complex)->complex)#((A->bool)->(num->
                         A->bool)#(num->A->bool)->bool) | u IN
                         unit_ideles_outside k {} /\ ?z. z IN
                         (integral_finite_adeles(ring_of_integers k)) /\ SND u
                         = ring_add (finite_adele_ring(ring_of_integers k))
                         (ring_1(finite_adele_ring(ring_of_integers k)))
                         (ring_mul (finite_adele_ring(ring_of_integers k)) (d)
                         z)} then h(idele_part_at k {} u)
                          else Cx(&0))) /\
                  measure_integral (s_part_measure k {} mi) h =
                  Cx(&n) *
                  measure_integral mi
                    (\u. if u IN {u:((A->complex)->complex)#((A->bool)->(num->
                        A->bool)#(num->A->bool)->bool) | u IN
                        unit_ideles_outside k {} /\ ?z. z IN
                        (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                        ring_add (finite_adele_ring(ring_of_integers k))
                        (ring_1(finite_adele_ring(ring_of_integers k)))
                        (ring_mul (finite_adele_ring(ring_of_integers k)) (d)
                        z)} then h(idele_part_at k {} u)
                         else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSZT_CD_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(X_CHOOSE_THEN
      `r:num->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ru")
     (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un"))))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
      `h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex` THEN
  SUBGOAL_THEN
   `!y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). y IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\ ?z. z IN
       (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z)} ==> y IN
       unit_ideles_outside k {}`
  (LABEL_TAC "cdu") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). y IN unit_ideles_outside (k:A ring) {} ==> ring_unit (adele_ring
       k) y`
  (LABEL_TAC "u0u") THENL
   [SIMP_TAC[unit_ideles_outside; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). y IN group_carrier(unit_group(adele_ring (k:A ring))) <=>
              ring_unit (adele_ring k) y`
  (LABEL_TAC "car") THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`;
                 `h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                     A->bool)->bool)->complex`]
                     CBDRSP_S_PART_MEASURE_INTEGRAL_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`;
       `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))measure_space`; `{u:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\
       ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
       ring_add (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z)}`;
    `unit_ideles_outside (k:A ring) {}`;
    `\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)->complex)(idele_part_at (k:A ring) {} u)`;
    `r:num->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`; `n:num`] MEASURE_INTEGRAL_FINITE_TRANSLATES) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th; CONJUNCT2 UNIT_GROUP]) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RSZT_CD_MEASURABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN USE_THEN "cdu" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "car" (fun th -> REWRITE_TAC[SUBSET; th]) THEN
    USE_THEN "u0u" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "ru" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "ex" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "un" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)`; `i:num`] THEN STRIP_TAC THEN
    USE_THEN "ru" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `x = ring_mul (adele_ring (k:A ring))
         ((r:num->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)) i)
            (ring_mul (adele_ring k) (ring_inv (adele_ring k) (r i)) x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RINV_CANCEL THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
      UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; CONJUNCT2 UNIT_GROUP] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "cdu" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)`; `i:num`] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN
  USE_THEN "ru" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
      (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` ASSUME_TAC THENL
   [USE_THEN "u0u" MATCH_MP_TAC THEN USE_THEN "cdu" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IDELE_PART_AT_MUL] THEN
  SUBGOAL_THEN
   `idele_part_at (k:A ring) {}
       ((r:num->((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)) i) = ring_1(adele_ring k)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[IDELE_PART_AT_EMPTY; adele_ring; PROD_RING];
    MATCH_MP_TAC RING_MUL_LID THEN
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    MATCH_MP_TAC IDELE_PART_AT_UNIT THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Bounds for the local sums of the two Euler products.                      *)
(* ========================================================================= *)

(* Products of factors that are below a power of the Euler factor.           *)

let RSZT_EULER_POWER_BOUND = prove
 (`!(k:A ring) x m.
        number_field k /\ &1 < x
        ==> ?b. !u (h:(A->bool)->real).
                  FINITE u /\
                  (!q. q IN u
                       ==> (prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0
                           k})) /\ &0 <= h q /\
                           h q <= inv(&1 - inv(&(ideal_norm (ring_of_integers
                            k) q) rpow x)) pow m)
                  ==> product u h <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x:real`]
    NUMBER_FIELD_EULER_PRODUCT_PARTIAL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  EXISTS_TAC `(b0:real) pow m` THEN
  MAP_EVERY X_GEN_TAC [`u:(A->bool)->bool`; `h:(A->bool)->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `product u (\q:A->bool. inv(&1 - inv(&(ideal_norm (ring_of_integers (k:A
       ring)) q) rpow x)) pow m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    USE_THEN "h" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    USE_THEN "h" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `x:real`]
      NUMBER_FIELD_PRIME_NORM_RPOW_NEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    USE_THEN "h" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* The geometric series of a complex number of norm < 1, with norms.         *)

let RSZT_GEOMETRIC_LOCAL = prove
 (`!w:complex.
        norm w < &1
        ==> real_summable (from 0) (\n. norm(w pow n)) /\
            real_infsum (from 0) (\n. norm(w pow n)) = inv(&1 - norm w) /\
            ((\n. w pow n) sums inv(Cx(&1) - w)) (from 0)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_POW] THEN
  MP_TAC(ISPECL [`0`; `norm(w:complex)`] REAL_SUMS_GP) THEN
  MP_TAC(ISPECL [`0`; `w:complex`] SUMS_GP) THEN
  ASM_REWRITE_TAC[REAL_ABS_NORM; real_pow; complex_pow; real_div;
                  complex_div; REAL_MUL_LID; COMPLEX_MUL_LID] THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMS_SUMMABLE THEN
    EXISTS_TAC `inv(&1 - norm(w:complex))` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN ASM_REWRITE_TAC[]]);;

(* (j + 2)^2 <= 5 * 2^j, and Bernoulli's inequality.                         *)

let RSZT_SQUARE_LE_POW2 = prove
 (`!j. (&j + &2) pow 2 <= &5 * &2 pow j`,
  INDUCT_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE `(j:num) = 0 \/ 1 <= j`) THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; real_pow; REAL_POW_2] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`&j - &1`; `&j + &3`] REAL_LE_MUL) THEN
  ASM_REAL_ARITH_TAC);;

let RSZT_BERNOULLI = prove
 (`!m r. &0 <= r ==> &1 + &m * r <= (&1 + r) pow m`,
  INDUCT_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[real_pow; GSYM REAL_OF_NUM_SUC] THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + r) * (&1 + &m * r)` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&m:real`; `r * r:real`] REAL_LE_MUL) THEN
    REWRITE_TAC[REAL_POS; REAL_LE_SQUARE] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN
         ASM_REWRITE_TAC[]]]);;

(* A series with terms below (n + 1)^2 r^n, where 2 r <= e0 < 1.             *)

let RSZT_SQUARE_GEOMETRIC_SUM = prove
 (`!r e0 (f:num->real).
        &0 <= r /\ &2 * r <= e0 /\ e0 < &1 /\
        (!n. &0 <= f n /\ f n <= (&n + &1) pow 2 * r pow n)
        ==> real_summable (from 0) f /\
            real_infsum (from 0) f <= &1 + &5 / (&1 - e0) * r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f")))) THEN
  SUBGOAL_THEN
   `((\n. &5 * r * e0 pow (n - 1)) real_sums (&5 * r) * inv(&1 - e0))
    (from 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`1`; `\n. &5 * r * e0 pow (n - 1)`;
                   `(&5 * r) * inv(&1 - e0)`; `0`] REAL_SUMS_REINDEX) THEN
    REWRITE_TAC[ADD_SUB; ADD_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`0`; `e0:real`] REAL_SUMS_GP) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_pow; real_div; REAL_MUL_LID] THEN
    DISCH_THEN(MP_TAC o SPEC `&5 * r` o MATCH_MP REAL_SERIES_LMUL) THEN
    REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n IN from 1 ==> abs((f:num->real) n) <= &5 * r * e0 pow (n - 1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?j. n = j + 1` (X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `n - 1` THEN UNDISCH_TAC `1 <= n` THEN ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "f" (MP_TAC o SPEC `j + 1`) THEN
    REWRITE_TAC[ADD_SUB; GSYM REAL_OF_NUM_ADD; REAL_POW_ADD; REAL_POW_1] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&5 * &2 pow j) * (r pow j * r)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `((&j + &1) + &1) pow 2 * (r pow j * r)` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MP_TAC(SPEC `j:num` RSZT_SQUARE_LE_POW2) THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE]];
      SUBGOAL_THEN
       `(&5 * &2 pow j) * (r pow j * r) = (&5 * r) * (&2 * r) pow j`
      SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:num->real`; `\n. &5 * r * e0 pow (n - 1)`; `from 1`;
                 `(&5 * r) * inv(&1 - e0)`] REAL_SERIES_COMPARISON_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`f:num->real`; `l:real`; `1`; `0`] REAL_SUMS_OFFSET_REV) THEN
  ASM_REWRITE_TAC[ARITH; SUB_REFL; SUM_SING_NUMSEG] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMS_SUMMABLE THEN
    EXISTS_TAC `l + (f:num->real) 0` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  USE_THEN "f" (MP_TAC o SPEC `0`) THEN
  UNDISCH_TAC `abs l <= (&5 * r) * inv(&1 - e0)` THEN
  REWRITE_TAC[real_pow; real_div] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

(* The Hecke sequence of unitary parameters grows at most linearly.          *)

let RSZT_HECKE_NORM = prove
 (`!(hs:num->complex) a b n.
        (?al be. norm al = &1 /\ norm be = &1 /\ a = al + be /\
                 b = al * be) /\
        hs 0 = Cx(&1) /\ hs 1 = a /\ (!n. hs(n + 2) = a * hs(n + 1) - b * hs n)
        ==> norm(hs n) <= &n + &1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `al:complex` (X_CHOOSE_THEN `be:complex`
     STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC HECKE_RECURRENCE_NORM_BOUND THEN
  MAP_EVERY EXISTS_TAC [`al:complex`; `be:complex`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `r - 1`) THEN
  ASM_SIMP_TAC[ARITH_RULE
   `1 <= (r:num) ==> r - 1 + 2 = r + 1 /\ r - 1 + 1 = r`]);;

(* The local sum of norms for the t-integral is below a fixed power of the   *)
(* Euler factor at norm y <= 2^(-x).                                         *)

let RSZT_HECKE_LOCAL_BOUND = prove
 (`!x. &1 < x
       ==> ?m:num.
             !(hs1:num->complex) (hs2:num->complex) a1 b1 a2 b2 y.
                (?al be. norm al = &1 /\ norm be = &1 /\ a1 = al + be /\
                         b1 = al * be) /\
                (?al be. norm al = &1 /\ norm be = &1 /\ a2 = al + be /\
                         b2 = al * be) /\
                hs1 0 = Cx(&1) /\ hs1 1 = a1 /\ (!n. hs1(n + 2) = a1 * hs1(n +
                    1) - b1 * hs1 n) /\ hs2 0 = Cx(&1) /\ hs2 1 = a2 /\ (!n.
                    hs2(n + 2) = a2 * hs2(n + 1) - b2 * hs2 n) /\
                norm y <= &2 rpow (--x)
                ==> real_summable (from 0)
                      (\n. norm(hs1 n * cnj(hs2 n) * y pow n)) /\
                    real_infsum (from 0)
                      (\n. norm(hs1 n * cnj(hs2 n) * y pow n)) <=
                    inv(&1 - norm y) pow m`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 rpow (--x) /\ &2 rpow (--x) < &1 / &2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN
    SUBGOAL_THEN `&2 < &2 rpow x` ASSUME_TAC THENL
     [SUBGOAL_THEN `&2 = &2 rpow &1`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
      THENL [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
      MATCH_MP_TAC RPOW_MONO_LT THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `e0 = &2 * &2 rpow (--x)` THEN
  SUBGOAL_THEN `&0 < e0 /\ e0 < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e0" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&5 / (&1 - e0)` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. norm((hs1:num->complex) n) <= &n + &1`
  (LABEL_TAC "n1") THENL
   [GEN_TAC THEN MATCH_MP_TAC RSZT_HECKE_NORM THEN
    MAP_EVERY EXISTS_TAC [`a1:complex`; `b1:complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. norm((hs2:num->complex) n) <= &n + &1`
  (LABEL_TAC "n2") THENL
   [GEN_TAC THEN MATCH_MP_TAC RSZT_HECKE_NORM THEN
    MAP_EVERY EXISTS_TAC [`a2:complex`; `b2:complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(y:complex) <= &2 rpow (--x)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`norm(y:complex)`; `e0:real`;
    `\n. norm((hs1:num->complex) n * cnj(hs2 n) * y pow n)`]
   RSZT_SQUARE_GEOMETRIC_SUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [EXPAND_TAC "e0" THEN
      UNDISCH_TAC `norm(y:complex) <= &2 rpow (--x)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_POW;
                REAL_POW_2; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    USE_THEN "n1" (fun th -> REWRITE_TAC[th; NORM_POS_LE]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[NORM_POS_LE; REAL_POW_LE];
      MATCH_MP_TAC REAL_LE_RMUL THEN
      USE_THEN "n2" (fun th -> SIMP_TAC[th; NORM_POS_LE; REAL_POW_LE])];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 + norm(y:complex)) pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 + &m * norm(y:complex)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_LADD] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC RSZT_BERNOULLI THEN REWRITE_TAC[NORM_POS_LE]];
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `y:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 < &1 - norm(y:complex)` ASSUME_TAC THENL
       [UNDISCH_TAC `norm(y:complex) <= &2 rpow (--x)` THEN
        UNDISCH_TAC `&2 rpow (--x) < &1 / &2` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      MP_TAC(SPEC `norm(y:complex)` REAL_LE_SQUARE) THEN REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* The functions of the valuation of the two Euler products are one-sided:   *)
(* ph j = c(num_of_int j) for j >= 0 and 0 for j < 0, with c 0 = 1.          *)
(* ========================================================================= *)

let RSZT_ONE_SIDED = prove
 (`!(c:num->complex) (ph:int->complex).
        (!j:int. ph j = if &0 <= j then c(num_of_int j) else Cx(&0)) /\
        c 0 = Cx(&1) /\ real_summable (from 0) (\n. norm(c n))
        ==> ph(&0) = Cx(&1) /\
            real_summable (from 0) (\n. norm(ph(&n))) /\
            real_summable (from 1) (\n. norm(ph(--(&n)))) /\
            real_infsum (from 0) (\n. norm(ph(&n))) +
            real_infsum (from 1) (\n. norm(ph(--(&n)))) =
            real_infsum (from 0) (\n. norm(c n)) /\
            infsum (from 0) (\n. ph(&n)) + infsum (from 1) (\n. ph(--(&n))) =
            infsum (from 0) c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ph") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. (ph:int->complex)(&n) = c n` (LABEL_TAC "pos") THENL
   [GEN_TAC THEN
    USE_THEN "ph" (fun th -> REWRITE_TAC[th; INT_POS; NUM_OF_INT_OF_NUM]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n IN from 1 ==> (ph:int->complex)(--(&n)) = Cx(&0)`
  (LABEL_TAC "neg") THENL
   [REWRITE_TAC[IN_FROM] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "ph" (fun th -> REWRITE_TAC[th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    MATCH_MP_TAC(TAUT `(a ==> ~b) ==> a ==> b ==> c`) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. norm((ph:int->complex)(--(&n)))) real_sums &0) (from 1) /\
    ((\n. (ph:int->complex)(--(&n))) sums Cx(&0)) (from 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC `\n:num. &0` THEN
      REWRITE_TAC[REAL_SERIES_0] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "neg" (MP_TAC o SPEC `n:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_NORM_0];
      MATCH_MP_TAC SUMS_EQ THEN EXISTS_TAC `\n:num. Cx(&0)` THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      USE_THEN "neg" (MP_TAC o SPEC `n:num`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_THEN(ACCEPT_TAC o SYM)]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pos" (fun th -> ASM_REWRITE_TAC[th]);
    USE_THEN "pos" (fun th -> ASM_REWRITE_TAC[th]);
    MATCH_MP_TAC REAL_SUMS_SUMMABLE THEN EXISTS_TAC `&0` THEN
    ASM_REWRITE_TAC[];
    USE_THEN "pos" (fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
    REWRITE_TAC[REAL_ADD_RID];
    USE_THEN "pos" (fun th -> REWRITE_TAC[th; ETA_AX]) THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP INFSUM_UNIQUE) THEN
    REWRITE_TAC[COMPLEX_ADD_RID]]);;

(* ========================================================================= *)
(* The congruence unit ideles and the congruence at the primes of sb.        *)
(* ========================================================================= *)

let RSZT_INTD_INTEGRAL = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==>
            &0 <= finite_adele_valuation (ring_of_integers k) P (d))
        ==> d IN (integral_finite_adeles(ring_of_integers k))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_UNIT_IN_CARRIER;
               RING_OF_INTEGERS]);;

(* The s-part of an idele: unit, infinite part, components, valuations.      *)

let RSZT_PART_AT_FACTS = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k})) /\ ring_unit (adele_ring k) u
        ==> ring_unit (adele_ring k) (idele_part_at k (sb) (u)) /\
            FST (idele_part_at k (sb) (u)) = FST u /\
            (!P. P IN sb ==> SND (idele_part_at k (sb) (u)) P = SND u P) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P
                IN sb) ==> finite_adele_valuation (ring_of_integers k) P
                (SND((idele_part_at k (sb) (u)))) = &0) /\
            (idele_part_at k {} ((idele_part_at k (sb) (u)))) = (idele_part_at
                k {} (u))`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[IDELE_PART_AT_UNIT];
    REWRITE_TAC[idele_part_at];
    SUBGOAL_THEN `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
        k})` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[idele_part_at; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS]
    THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `finite_adele_valuation (ring_of_integers (k:A ring)) P
        (ring_1(finite_adele_ring(ring_of_integers k)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_VALUATION_EQ_COMPONENT THEN
      REWRITE_TAC[idele_part_at; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS;
                  FINITE_ADELE_RING] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      MATCH_MP_TAC FINITE_ADELE_VALUATION_1 THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]];
    REWRITE_TAC[IDELE_PART_AT_EMPTY; PAIR_EQ] THEN
    REWRITE_TAC[idele_part_at]]);;

(* From the congruence at the primes of sb to the congruence of the finite   *)
(* part, when the valuations outside sb are nonnegative.                     *)

let RSZT_CONG_IMP_INDICATOR = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})) /\
        ring_unit (adele_ring k) u /\ (?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==>
            SND(u) P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) P) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u)))
        ==> (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "sbp")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
           (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "cg"))) (LABEL_TAC "nn"))))))) THEN
  MATCH_MP_TAC INTEGRAL_FINITE_ADELE_CONGRUENCE_LOCAL_GLOBAL THEN
  MAP_EVERY EXISTS_TAC [`sb:(A->bool)->bool`;
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_OF_INTEGERS] THEN USE_THEN "dz" ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[IDELE_FINITE_PART; RING_UNIT_IN_CARRIER];
    REWRITE_TAC[RING_OF_INTEGERS] THEN REPEAT STRIP_TAC THEN
    USE_THEN "cg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_OF_INTEGERS] THEN X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                   `SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))`]
                       FINITE_ADELE_VALUATION_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                   IDELE_FINITE_PART; RING_UNIT_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    DISJ2_TAC THEN USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* An idele with valuation 0 outside sb is a congruence unit idele iff it is *)
(* 1 modulo d at the primes of sb.                                           *)

let RSZT_CONG_CD = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ ring_unit (adele_ring k) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P (SND(u)) =
            &0)
        ==> (u IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} <=> (?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==>
            SND(u) P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) P))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
     (CONJUNCTS_THEN2 (LABEL_TAC "sbp") (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "uz"))))))) THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
        STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    RSZT_CONG_IMP_INDICATOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "uz" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ue"))) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        ASM_REWRITE_TAC[] THEN
    USE_THEN "ue" ACCEPT_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    UNIT_IDELES_OUTSIDE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(P:A->bool) IN sb` THENL
   [USE_THEN "ue" SUBST1_TAC THEN
    MATCH_MP_TAC FINITE_ADELE_VALUATION_ONE_ADD_MUL THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    USE_THEN "uz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let RSZT_FORALL_EQ_LEMMA = prove
 (`!(s:A->bool) (f:A->B) f'.
        (!x. x IN s ==> f x = f' x)
        ==> !h. (!x. x IN s ==> f x = h x) <=> (!x. x IN s ==> f' x = h x)`,
  MESON_TAC[]);;

(* The s-part of an idele is a congruence unit idele iff the idele is 1      *)
(* modulo d at the primes of sb; for unit ideles outside sb, iff the idele   *)
(* is a congruence unit idele.                                               *)

let RSZT_PART_CD = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ ring_unit (adele_ring k) u
        ==> ((idele_part_at k (sb) (u)) IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} <=> (?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==>
            SND(u) P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    RSZT_PART_AT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "pc") (CONJUNCTS_THEN2 (LABEL_TAC "pv")
     (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                 `(idele_part_at (k:A ring) (sb)
                     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)))`] RSZT_CONG_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pc" (fun th ->
    REWRITE_TAC[MATCH_MP RSZT_FORALL_EQ_LEMMA th]));;

let RSZT_PART_CD_UNITS = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ u IN unit_ideles_outside k sb
        ==> ((idele_part_at k (sb) (u)) IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} <=> u IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool)) IN unit_ideles_outside (k:A ring) sb` THEN
    SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    RSZT_PART_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RSZT_CONG_CD THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    UNIT_IDELES_OUTSIDE) THEN
  ASM_REWRITE_TAC[]);;

(* For an idele with nonnegative valuations outside sb the finite part is    *)
(* 1 modulo d iff the s-part is a congruence unit idele; an idele whose      *)
(* finite part is 1 modulo an integral d has nonnegative valuations.         *)

let RSZT_INDICATOR_CD = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ ring_unit (adele_ring k) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u)))
        ==> ((?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)) <=> (idele_part_at
            k (sb) (u)) IN {u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    RSZT_PART_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
       STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC RSZT_CONG_IMP_INDICATOR THEN
    EXISTS_TAC `sb:(A->bool)->bool` THEN ASM_REWRITE_TAC[]]);;

let RSZT_INDICATOR_NONNEG = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ d IN (integral_finite_adeles(ring_of_integers k)) /\
            ring_unit (adele_ring k) u /\
        (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z))
        ==> !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0
            <= finite_adele_valuation (ring_of_integers k) P (SND(u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
       `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ue")))))) THEN
  SUBGOAL_THEN `SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)) IN (integral_finite_adeles(ring_of_integers (k:A
      ring)))` ASSUME_TAC THENL
   [REMOVE_THEN "ue" SUBST1_TAC THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ue" (K ALL_TAC) THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_ADELE_VALUATION_INTEGRAL_NONNEG THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))`;
                 `P:A->bool`] FINITE_IDELE_COMPONENT_NONZERO) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
               IDELE_FINITE_PART]);;

(* ========================================================================= *)
(* The congruence unit ideles and the principal congruence subgroups: a      *)
(* diagonal matrix of congruence unit ideles with infinite part 1 lies in    *)
(* the principal congruence subgroup.                                        *)
(* ========================================================================= *)

let RSZT_CD_FACTS = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ u IN {u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> ring_unit (adele_ring k) u /\
            u IN unit_ideles_outside k {} /\
            SND u IN (integral_finite_adeles(ring_of_integers k)) /\ ring_unit
                (finite_adele_ring(ring_of_integers k)) (SND u) /\
            ring_inv (finite_adele_ring(ring_of_integers k)) (SND u) IN
                (integral_finite_adeles(ring_of_integers k)) /\
            ring_unit (subring_generated (finite_adele_ring(ring_of_integers
                k)) (integral_finite_adeles(ring_of_integers k))) (SND u) /\
            (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN SIMP_TAC[]);;

let RSZT_ONE_IN_CD = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
        ==> (ring_1(adele_ring k)) IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST
            (ring_1(adele_ring k)) = (ring_1(infinite_adele_ring k))`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
        UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
      ASM_REWRITE_TAC[subgroup_of; CONJUNCT2 UNIT_GROUP] THEN SIMP_TAC[];
      EXISTS_TAC `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`
          THEN
      ASM_SIMP_TAC[ADELE_RING_FST_SND; RING_MUL_RZERO; RING_ADD_RZERO;
                   RING_0; RING_1; RING_UNIT_IN_CARRIER] THEN
      MATCH_MP_TAC IN_SUBRING_0 THEN
      REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]];
    REWRITE_TAC[ADELE_RING_FST_SND]]);;

let RSZT_DIAG_IN_KD = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) (u2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\
        u1 IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST u1 =
            (ring_1(infinite_adele_ring k)) /\
        u2 IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST u2 =
            (ring_1(infinite_adele_ring k))
        ==> (ring_mat2 u1 (ring_0(adele_ring k)) (ring_0(adele_ring k))
            u2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) IN {y:(((A->complex)->complex)#((A->bool)->
            (num->A->bool)#(num->A->bool)->bool))^2^2 | y IN
            finite_adelic_gl_subgroup k /\ y IN adelic_level_zero k
            (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\ i <= 2 /\ 1
            <= j /\ j <= 2 ==> ?z. z IN integral_finite_adeles(ring_of_integers
            k) /\ SND(y$i$j) = ring_add (finite_adele_ring(ring_of_integers k))
            (if i = j then (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "f1")
     (CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "f2")))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (LABEL_TAC "z1"))))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (LABEL_TAC "z2"))))))) THEN
  MP_TAC(ISPEC `k:A ring` ADELE_RING_FST_SND) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "hs")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `SND(ring_inv (adele_ring (k:A ring))
       (u1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))) = ring_inv (finite_adele_ring(ring_of_integers k)) (SND u1) /\
    SND(ring_inv (adele_ring k)
        (u2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))) = ring_inv (finite_adele_ring(ring_of_integers k)) (SND u2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hs" (fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_INV th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_0(finite_adele_ring(ring_of_integers (k:A ring)))) IN
      (integral_finite_adeles(ring_of_integers k))` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_0 THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN (integral_finite_adeles(ring_of_integers (k:A ring))) /\
        (ring_0(finite_adele_ring(ring_of_integers k))) = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_0(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k))
            (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z)`
  ASSUME_TAC THENL
   [EXISTS_TAC `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0;
                 RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2 u1 (ring_0(adele_ring (k:A ring)))
      (ring_0(adele_ring k)) u2:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_UNIT_IN_CARRIER; RING_MUL_LZERO;
                 RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv (adele_ring (k:A ring)) (ring_mat2 u1 (ring_0(adele_ring
       k)) (ring_0(adele_ring k))
       u2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) =
    ring_mat2 (ring_inv (adele_ring k) u1) (ring_0(adele_ring k))
        (ring_0(adele_ring k))
              (ring_inv (adele_ring k) u2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_INV_MAT2_DIAGONAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[ADELIC_LEVEL_ZERO_CARRIER_ENTRIES] THEN
  REWRITE_TAC[finite_adelic_gl_subgroup; IN_ELIM_THM; DIMINDEX_2] THEN
  ASM_REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT; ARITH_EQ]);;

(* A congruence unit idele is its infinite part times a congruence unit      *)
(* idele with infinite part 1.                                               *)

let RSZT_CD_SPLIT = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ t IN {u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> ring_unit (adele_ring k) (idele_part_at k {} (t)) /\
            ((ring_1(infinite_adele_ring k)),SND t) IN
                {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
                (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z)} /\
            ring_mul (adele_ring k) (idele_part_at k {} (t))
                ((ring_1(infinite_adele_ring k)),SND t) = t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd")) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "z"))))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] IDELE_FINITE_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_PART_AT_UNIT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `((ring_1(infinite_adele_ring (k:A
         ring))),SND(t:((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)))`]
        UNIT_IDELES_OUTSIDE_EMPTY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
      USE_THEN "z" ACCEPT_TAC];
    REWRITE_TAC[IDELE_PART_AT_EMPTY; adele_ring; PROD_RING] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LID; RING_UNIT_IN_CARRIER]]);;

(* The idele norm of a congruence unit idele with infinite part 1 is 1; the  *)
(* idele norm of a congruence unit idele is that of its infinite part.       *)

let RSZT_CD_NORM = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ u IN {u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST u =
            (ring_1(infinite_adele_ring k))
        ==> idele_norm k u = &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_INTEGRAL_UNITS THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ASM_SIMP_TAC[]);;

let RSZT_CD_NORM_PART = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ t IN {u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> idele_norm k t = idele_norm k (idele_part_at k {} (t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `((ring_1(infinite_adele_ring (k:A
      ring))),SND(t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)))`]
    RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `((ring_1(infinite_adele_ring (k:A
      ring))),SND(t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)))`]
    RSZT_CD_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_RID]);;

(* The facts about a Hecke character in the form used below.                 *)

let RSZT_HECKE_FACTS = prove
 (`!(k:A ring) (chi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)->complex)).
        hecke_character k chi
        ==> (!x. ring_unit (adele_ring k) x ==> ~(chi x = Cx(&0))) /\
            (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                   ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
            continuous_map (idele_topology k,euclidean) chi`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* A unit idele outside sb whose part at sb is 1 is a congruence unit idele  *)
(* with infinite part 1.                                                     *)

let RSZT_TRIVIAL_PART_CD = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ w IN unit_ideles_outside k sb /\ (idele_part_at k (sb) (w))
            = (ring_1(adele_ring k))
        ==> w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
     (CONJUNCTS_THEN2 (LABEL_TAC "sbp") (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "p1"))))))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
       `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
       `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`]
      RSZT_PART_CD_UNITS) THEN
    ANTS_TAC THENL
     [REMOVE_THEN "p1" (K ALL_TAC) THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "p1" SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSZT_ONE_IN_CD)
        THEN
    ASM_SIMP_TAC[];
    REMOVE_THEN "p1" (MP_TAC o AP_TERM
        `FST:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)->(A->complex)->complex`)
    THEN REWRITE_TAC[idele_part_at; ADELE_RING_FST_SND]]);;

(* ========================================================================= *)
(* Invariance under the principal congruence subgroup: the central character *)
(* of a member with a nonzero Whittaker value on the torus is 1 on the       *)
(* congruence unit ideles with infinite part 1, and the Whittaker function   *)
(* on the torus is invariant under them.                                     *)
(* ========================================================================= *)

let RSZT_CHARACTER_TRIVIAL = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis tb f
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\
        cbd_level k sb U /\ f IN cbd_class_space k s0 xc U sb chis tb /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET U /\
        (?t. ring_unit (adele_ring k) t /\ ~(cbd_whittaker k (f) ((ring_mat2
            (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))) /\
        u IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST u =
            (ring_1(infinite_adele_ring k))
        ==> xc u = Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "kd") (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool)` STRIP_ASSUME_TAC)
         (CONJUNCTS_THEN2 (LABEL_TAC "cd") (LABEL_TAC "fu")))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(ring_mat2
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2) IN U` ASSUME_TAC THENL
   [USE_THEN "kd" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    MATCH_MP_TAC RSZT_DIAG_IN_KD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
      (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG]; ALL_TAC] THEN
  MP_TAC(rszt_inst [("s",`sb:((A->bool)->bool)`); ("gx",`(ring_mat2
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
      (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2)`)]
    RS_WHITTAKER_CENTRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ce")] THEN
  MP_TAC(rszt_inst [("s",`sb:((A->bool)->bool)`); ("gx",`(ring_mat2
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
      (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2)`);
                    ("y",`(ring_mat2 (u:((A->complex)->complex)#((A->bool)->
                        (num->A->bool)#(num->A->bool)->bool))
                        (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
                        (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool)):(((A->complex)->complex)#((A->
                        bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`)]
                        RS_WHITTAKER_INVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "iv")] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring)) ((ring_mat2
       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)) ((ring_mat2
       (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2))) = (ring_matrix_mul (adele_ring k) ((ring_mat2
       (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)) ((ring_mat2
       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)))`
  (LABEL_TAC "cm") THENL
   [SUBGOAL_THEN
     `(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) IN ring_carrier(adele_ring (k:A ring)) /\
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)) IN ring_carrier(adele_ring k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring (k:A ring))
         (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)) t = ring_mul (adele_ring k) t u`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LZERO;
                 RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL;
                 RING_MUL_LID; RING_MUL_RID];
    ALL_TAC] THEN
  REMOVE_THEN "ce" MP_TAC THEN REMOVE_THEN "cm" SUBST1_TAC THEN
  REMOVE_THEN "iv" SUBST1_TAC THEN
  UNDISCH_TAC `~(cbd_whittaker (k:A ring) (f) ((ring_mat2
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let RSZT_WHITTAKER_CONG_INVARIANT = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis tb f
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\
        cbd_level k sb U /\ f IN cbd_class_space k s0 xc U sb chis tb /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET U /\
        ring_unit (adele_ring k) t /\ u IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST u =
            (ring_1(infinite_adele_ring k))
        ==> cbd_whittaker k (f) ((ring_mat2 ((ring_mul (adele_ring k) (t) (u)))
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) = cbd_whittaker k (f) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "kd") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "cd") (LABEL_TAC "fu")))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSZT_ONE_IN_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `(ring_mat2
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
      (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2) IN U` ASSUME_TAC THENL
   [USE_THEN "kd" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    MATCH_MP_TAC RSZT_DIAG_IN_KD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_mat2
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
      (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_mat2 ((ring_mul (adele_ring (k:A ring))
       (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)))) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2) = (ring_matrix_mul (adele_ring k)
       ((ring_mat2 (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2)) ((ring_mat2
       (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_MAT2_DIAG THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(rszt_inst [("s",`sb:((A->bool)->bool)`); ("gx",`(ring_mat2
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
      (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2)`);
                    ("y",`(ring_mat2 (u:((A->complex)->complex)#((A->bool)->
                        (num->A->bool)#(num->A->bool)->bool))
                        (ring_0(adele_ring (k:A ring))) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                        bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`)]
                        RS_WHITTAKER_INVARIANT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* The Whittaker function on the torus as a product over the primes outside  *)
(* sb (RS_WHITTAKER_IDELE_FACTORIZATION at the base point 1), and the        *)
(* cut-off.                                                                  *)
(* ========================================================================= *)

let RSZT_ID2 = prove
 (`!(k:A ring).
        (ring_matrix_1 (adele_ring
            k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
            k)) /\ (!h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2. h IN
            group_carrier(general_linear_group(adele_ring k)) ==>
            (ring_matrix_mul (adele_ring k) ((ring_matrix_1 (adele_ring
            k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) (h)) = h)`,
  GEN_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `(general_linear_group(adele_ring (k:A
       ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)group)` GROUP_ID) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)];
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(general_linear_group(adele_ring (k:A
        ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group)`;
        `h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2`] GROUP_MUL_LID) THEN
    ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]]);;

let RSZT_LOCAL_AT_ID = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})
        ==> local_at k P ((ring_matrix_1 (adele_ring
            k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[local_at; CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP);
              RING_MATRIX_1_MAT2; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; ADELE_RING_FST_SND] THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL; RING_OF_INTEGERS]);;

let RSZT_WHITTAKER_FACTOR = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis N a b chi ac f
     (hs:((A->bool)->num->complex))
    (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ f IN cbd_class_space k
            s0 xc U sb chis ((N,a,b),chi,ac) /\ (!P. (prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\ ring_unit (adele_ring k) t /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs P 0 = Cx(&1) /\ hs P 1 = a P /\ (!n. hs P(n + 2) = a
            P * hs P(n + 1) - b P * hs P n))
        ==> cbd_whittaker k (f) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) =
            cbd_whittaker k (f) ((ring_mat2 ((idele_part_at k (sb) (t)))
                (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool))^2^2)) * cproduct {P |
                prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P
                IN sb) /\ ~(finite_adele_valuation (ring_of_integers k) P
                (SND(t)) = &0)} (\P. if &0 <= finite_adele_valuation
                (ring_of_integers k) P (SND(t)) then hs P
                (num_of_int(finite_adele_valuation (ring_of_integers k) P
                (SND(t)))) / Cx(&(ideal_norm (ring_of_integers k) P) pow
                num_of_int(finite_adele_valuation (ring_of_integers k) P
                (SND(t)))) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec")))))))) THEN
  MP_TAC(ISPEC `k:A ring` RSZT_ID2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lid")) THEN
  SUBGOAL_THEN `!P. (prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k})) /\ ~(P IN sb) ==> local_at k P ((ring_matrix_1 (adele_ring
      k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) = group_id(general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RSZT_LOCAL_AT_ID THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(rszt_inst [("s",`sb:((A->bool)->bool)`); ("gx",`(ring_matrix_1
      (adele_ring (k:A ring)):(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2)`)]
    RS_WHITTAKER_IDELE_FACTORIZATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_1 (adele_ring
       k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)) ((ring_mat2
       (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2))) = (ring_mat2
       (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) /\
    (ring_matrix_mul (adele_ring k) ((ring_matrix_1 (adele_ring
        k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)) ((ring_mat2 ((idele_part_at k (sb)
        (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)))) (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2))) = (ring_mat2 ((idele_part_at k (sb)
        (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)))) (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2)`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [CONJ_TAC THEN USE_THEN "lid" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG; IDELE_PART_AT_UNIT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC]);;

(* The part of an idele at infinity and outside sb.                          *)

let RSZT_PART_OUTSIDE_FACTS = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (adele_ring k) t
        ==> ring_unit (adele_ring k) (idele_part_at k ({q | prime_ideal
            (ring_of_integers k) q /\ ~(q = {ring_0 k})} DIFF sb) (t)) /\
            (idele_part_at k (sb) ((idele_part_at k ({q | prime_ideal
                (ring_of_integers k) q /\ ~(q = {ring_0 k})} DIFF sb) (t)))) =
                (idele_part_at k {} (t)) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P
                IN sb) ==> finite_adele_valuation (ring_of_integers k) P
                (SND((idele_part_at k ({q | prime_ideal (ring_of_integers k) q
                /\ ~(q = {ring_0 k})} DIFF sb) (t)))) = finite_adele_valuation
                (ring_of_integers k) P (SND(t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_PART_AT_UNIT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IDELE_PART_AT_EMPTY] THEN
    REWRITE_TAC[idele_part_at; FINITE_ADELE_RING; PAIR_EQ;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_DIFF] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_ADELE_VALUATION_EQ_COMPONENT THEN
    REWRITE_TAC[idele_part_at; RESTRICTION; IN_ELIM_THM; IN_DIFF;
                RING_OF_INTEGERS] THEN
    ASM_REWRITE_TAC[]]);;

(* Products over the primes outside sb where a valuation is not 0 depend on  *)
(* the valuations outside sb only.                                           *)

let RSZT_CPRODUCT_VAL_EQ = prove
 (`!(k:A ring) (sb:((A->bool)->bool)) (v1:(A->bool)->int) v2
    (ph:(A->bool)->int->complex).
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> v1 P = v2 P)
        ==> cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ ~(P IN sb) /\ ~(v1 P = &0)}
                     (\P. ph P (v1 P)) =
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN sb) /\ ~(v2 P = &0)}
                     (\P. ph P (v2 P))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
       ~(P IN sb) /\ ~((v1:(A->bool)->int) P = &0)} =
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb)
        /\ ~((v2:(A->bool)->int) P = &0)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[]]);;

(* The cut-off y1 of f on the torus: 0 unless the idele is 1 modulo d3 at    *)
(* the primes of sb, and then the value of f at the infinite part times the  *)
(* product of the local factors outside sb.                                  *)

let RSZT_CUTOFF_FACTOR = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis N a b chi ac f
     (hs:((A->bool)->num->complex))
    (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex)) (d3:(A->bool)->(num->A->bool)#(num->A->bool)->
        bool) (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ f IN cbd_class_space k
            s0 xc U sb chis ((N,a,b),chi,ac) /\ (!P. (prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs P 0 = Cx(&1) /\ hs P 1 = a P /\ (!n. hs P(n + 2) = a
            P * hs P(n + 1) - b P * hs P n)) /\
        (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\ (!P. P IN sb ==> prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ring_unit
            (adele_ring k) t
        ==> cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) =
            if (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ !P. P
                IN sb ==> SND(t) P = ring_add
                (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d3) z) P)
            then cbd_whittaker k (f) ((ring_mat2 ((idele_part_at k {} (t)))
                (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool))^2^2)) * cproduct {P |
                prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P
                IN sb) /\ ~(finite_adele_valuation (ring_of_integers k) P
                (SND(t)) = &0)} (\P. if &0 <= finite_adele_valuation
                (ring_of_integers k) P (SND(t)) then hs P
                (num_of_int(finite_adele_valuation (ring_of_integers k) P
                (SND(t)))) / Cx(&(ideal_norm (ring_of_integers k) P) pow
                num_of_int(finite_adele_valuation (ring_of_integers k) P
                (SND(t)))) else Cx(&0))
            else Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df")
       (CONJUNCTS_THEN2 (LABEL_TAC "rec") (CONJUNCTS_THEN2 (LABEL_TAC "cut")
         (CONJUNCTS_THEN2 (LABEL_TAC "sbp") ASSUME_TAC))))))))) THEN
  MP_TAC(ISPEC `k:A ring` RSZT_ID2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lid")) THEN
  SUBGOAL_THEN `!P. P IN sb ==> local_at (k:A ring) P ((ring_matrix_1
      (adele_ring k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2)) = group_id(general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) P)))` ASSUME_TAC
      THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RSZT_LOCAL_AT_ID THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sbp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring)) (idele_part_at k ({q | prime_ideal
       (ring_of_integers k) q /\ ~(q = {ring_0 k})} DIFF sb)
       (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))) /\
    (idele_part_at k (sb) ((idele_part_at k ({q | prime_ideal (ring_of_integers
        k) q /\ ~(q = {ring_0 k})} DIFF sb)
        (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))))) = (idele_part_at k {} (t)) /\
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb)
         ==> finite_adele_valuation (ring_of_integers k) P (SND((idele_part_at
             k ({q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})}
             DIFF sb) (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#
             (num->A->bool)->bool))))) = finite_adele_valuation
             (ring_of_integers k) P (SND(t)))`
  (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "pe") (LABEL_TAC "ve"))) THENL
   [MATCH_MP_TAC RSZT_PART_OUTSIDE_FACTS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cut" (MP_TAC o SPECL [`(ring_matrix_1 (adele_ring (k:A
      ring)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2)`; `t:((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring (k:A ring)) ((ring_matrix_1 (adele_ring
       k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)) ((ring_mat2
       (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2))) = (ring_mat2
       (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) /\
    (ring_matrix_mul (adele_ring k) ((ring_matrix_1 (adele_ring
        k):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)) ((ring_mat2 ((idele_part_at k ({q | prime_ideal
        (ring_of_integers k) q /\ ~(q = {ring_0 k})} DIFF sb)
        (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)))) (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2))) = (ring_mat2 ((idele_part_at k ({q
        | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})} DIFF sb)
        (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)))) (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2)`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [CONJ_TAC THEN USE_THEN "lid" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAG];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(rszt_inst [("t",`(idele_part_at (k:A ring) ({q | prime_ideal
      (ring_of_integers k) q /\ ~(q = {ring_0 k})} DIFF sb)
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)))`)] RSZT_WHITTAKER_FACTOR) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "pe" (K ALL_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "pe" SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sb:((A->bool)->bool)`;
    `\P:A->bool. finite_adele_valuation (ring_of_integers (k:A ring)) P
        (SND((idele_part_at k ({q | prime_ideal (ring_of_integers k) q /\ ~(q =
        {ring_0 k})} DIFF sb) (t:((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool)))))`;
    `\P:A->bool. finite_adele_valuation (ring_of_integers (k:A ring)) P
        (SND(t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)))`;
    `\(P:A->bool) (j:int).
        if &0 <= j
        then (hs:((A->bool)->num->complex)) P (num_of_int j) / Cx(&(ideal_norm
            (ring_of_integers (k:A ring)) P) pow num_of_int j)
        else Cx(&0)`] RSZT_CPRODUCT_VAL_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "ve" ACCEPT_TAC);;

(* On the congruence unit ideles the Whittaker function on the torus and the *)
(* central character depend on the infinite part only.                       *)

let RSZT_CD_WHITTAKER_PART = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis tb f
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ f IN cbd_class_space k
            s0 xc U sb chis tb /\ ring_unit (finite_adele_ring(ring_of_integers
            k)) d /\ {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y
            IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j.
            1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET U /\ t IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> cbd_whittaker k (f) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) = cbd_whittaker k (f) ((ring_mat2
            ((idele_part_at k {} (t))) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "kd") (LABEL_TAC "cd")))))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "sp"))) THEN
  MP_TAC(rszt_inst [("t",`(idele_part_at (k:A ring) {}
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)))`); ("u",`((ring_1(infinite_adele_ring (k:A
      ring))),SND(t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)))`)]
    RSZT_WHITTAKER_CONG_INVARIANT) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "sp" (K ALL_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "sp" SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC);;

(* ========================================================================= *)
(* The two factors of the integrand: the factor in the central idele u is    *)
(* not 0 on the congruence unit ideles; the factor of the mixed pair is the  *)
(* factor of the diagonal pair times the unitary character of the pair.      *)
(* ========================================================================= *)

let RSZT_HAAR_FACTS = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space).
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi
        ==> radon_measure (idele_topology k) mi /\
            (!x. x IN measure_carrier mi <=> ring_unit (adele_ring k) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[haar_measure; left_invariant_measure] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]);;

let RSZT_AUI_NONZERO = prove
 (`!(k:A ring) (xa:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)->complex))
     (xb:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) c (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ hecke_character k xa /\ hecke_character k xb /\
        u IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> ~((xa u * cnj(xb u) * Cx(exp(--(c) * sum (complex_embeddings k)
            (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
            Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o last o CONJUNCTS)) THEN
  SUBGOAL_THEN
   `~((xa:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex)) u = Cx(&0)) /\
       ~((xb:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)) u = Cx(&0)) /\
    ~(idele_norm (k:A ring) (u:((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool)) rpow (&2 * x - &2) = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
         `xa:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`] RSZT_HECKE_FACTS) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`k:A ring`;
          `xb:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)->complex)`] RSZT_HECKE_FACTS) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
      MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CNJ_EQ_0; CX_INJ; REAL_EXP_NZ;
                    REAL_OF_NUM_EQ; ARITH_EQ]]);;

let RSZT_AUI_PAIR = prove
 (`!(k:A ring) (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)->complex))
     (xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) c (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ has_modulus k xc1 (&1) /\
        ring_unit (adele_ring k) u
        ==> (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings k)
            (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
            Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) =
            (xc1 u * cnj(xc1 u) * Cx(exp(--(c) * sum (complex_embeddings k)
                (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
                (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
                Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
            (xc1 u * cnj(xc2 u) * Cx(idele_norm k u rpow (-- &2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex)) u * cnj(xc1 u) * Cx(idele_norm (k:A ring) u rpow (--
       &2)) = Cx(&1)`
  MP_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)` o
      GEN_REWRITE_RULE I [has_modulus]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; CX_INJ; RPOW_NEG; RPOW_POW;
                REAL_POW_1] THEN
    MATCH_MP_TAC REAL_MUL_RINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC IDELE_NORM_POS THEN
    ASM_REWRITE_TAC[];
    SPEC_TAC(`(if ?z. z IN (integral_finite_adeles(ring_of_integers (k:A
        ring))) /\ SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) = ring_add (finite_adele_ring(ring_of_integers
        k)) (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k))
        (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z) then Cx(&1) else
        Cx(&0))`,`ind:complex`) THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING]);;

(* The factor in the torus idele t is not 0 where the Whittaker function is  *)
(* not 0, and that is an open set of ideles.                                 *)

let RSZT_BTI_NONZERO = prove
 (`!(k:A ring) (y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))^2^2->complex)) x
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (adele_ring k) t /\
        ~(cbd_whittaker k (y) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) = Cx(&0))
        ==> ~((cbd_whittaker k (y) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (y) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))) =
            Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(idele_norm (k:A ring)
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)) rpow (x - &2) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
    MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CNJ_EQ_0; CX_INJ]]);;

let RSZT_WHITTAKER_NONZERO_OPEN = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis tb
     (y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ y IN cbd_class_space k
            s0 xc U sb chis tb
        ==> open_in (idele_topology k)
             {t | t IN topspace(idele_topology k) /\
                  ~(cbd_whittaker k (y) ((ring_mat2 (t) (ring_0(adele_ring k))
                      (ring_0(adele_ring k)) (ring_1(adele_ring
                      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool))^2^2)) = Cx(&0))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(rszt_inst [("s",`sb:((A->bool)->bool)`);
      ("f",`y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex)`)]
    RS_WHITTAKER_CONTINUOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`(cbd_whittaker (k:A ring)
       (y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex))) o
       (\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). (ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2))`;
    `idele_topology (k:A ring)`; `euclidean:(complex)topology`;
    `(:complex) DELETE Cx(&0)`] OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  REWRITE_TAC[o_THM; IN_DELETE; IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC
       `(general_linear_topology (adele_ring (k:A ring)) (adele_topology
       k)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)topology` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_DIAGONAL_GL2];
    REWRITE_TAC[GSYM OPEN_IN] THEN SIMP_TAC[OPEN_DELETE; OPEN_UNIV]]);;

(* ========================================================================= *)
(* Sections of the integrable products: the factor in t is integrable when   *)
(* the product is (the factor in u is not 0 on the congruence unit ideles);  *)
(* the factor in u is integrable when the product with the factor of a       *)
(* member with a nonzero Whittaker value on the torus is.                    *)
(* ========================================================================= *)

let RSZT_SECTION_RIGHT = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space)
     (xa:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (xb:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->complex)) c
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x
    (wb:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex).
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\
        hecke_character k xa /\ hecke_character k xb /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
        measure_integrable (prod_measure mi mi)
          (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)). (xa u * cnj(xb u) * Cx(exp(--(c) *
              sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if ?z.
              z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
              ring_add (finite_adele_ring(ring_of_integers k))
              (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
              (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
              Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) * wb t)
        ==> measure_integrable mi wb`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
    `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))measure_space`; `mi:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))measure_space`;
        `\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (xa u * cnj(xb u) * Cx(exp(--(c) * sum (complex_embeddings (k:A
        ring)) (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
        (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0))
        * Cx(idele_norm k (u) rpow (&2 * (x) - &2)))`;
    `wb:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex`; `{u:((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\
        ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
        ring_add (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z)}`]
    PROD_MEASURE_INTEGRABLE_MUL_IMP_RIGHT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RSZT_CD_OPEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `(ring_1(adele_ring (k:A
        ring)))` THEN
    MP_TAC(ISPECL [`k:A ring`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSZT_ONE_IN_CD)
        THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)` THEN DISCH_TAC THEN
    MATCH_MP_TAC RSZT_AUI_NONZERO THEN ASM_REWRITE_TAC[]]);;

let RSZT_SECTION_LEFT = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis tb
     (y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)) (mi:(((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))measure_space) x
    (wa:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ y IN cbd_class_space k
            s0 xc U sb chis tb /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\ (?t. ring_unit (adele_ring k) t /\
            ~(cbd_whittaker k (y) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) = Cx(&0))) /\
        measure_integrable (prod_measure mi mi)
          (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)). wa u * (cbd_whittaker k (y)
              ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
              (num->A->bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker k
              (y) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
              (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
              (num->A->bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm k
              (t) rpow ((x) - &2))))
        ==> measure_integrable mi wa`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN
           `t0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)` STRIP_ASSUME_TAC)
         ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `open_in (idele_topology (k:A ring))
      {t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool) | t IN topspace(idele_topology k) /\
                 ~(cbd_whittaker k ((y:((((A->complex)->complex)#((A->bool)->
                     (num->A->bool)#(num->A->bool)->bool))^2^2->complex)))
                     ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
                     k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
                     Cx(&0))}`
  ASSUME_TAC THENL
   [MP_TAC(rszt_inst [] RSZT_WHITTAKER_NONZERO_OPEN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~({t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool) | t IN topspace(idele_topology (k:A ring)) /\
                 ~(cbd_whittaker k ((y:((((A->complex)->complex)#((A->bool)->
                     (num->A->bool)#(num->A->bool)->bool))^2^2->complex)))
                     ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
                     k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
                     Cx(&0))} = {})`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC
       `t0:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool).
        t IN {t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | t IN topspace(idele_topology (k:A ring)) /\
                        ~(cbd_whittaker k ((y:((((A->complex)->complex)#((A->
                            bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
                            complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
                            (ring_0(adele_ring k)) (ring_1(adele_ring
                            k)):(((A->complex)->complex)#((A->bool)->(num->A->
                            bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))}
        ==> ~((cbd_whittaker k ((y:((((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2->complex))) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k
            ((y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring
            k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))) =
            Cx(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY] THEN STRIP_TAC THEN
    MATCH_MP_TAC RSZT_BTI_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
    `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))measure_space`; `mi:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))measure_space`;
        `wa:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex`;
    `\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (cbd_whittaker (k:A ring)
        ((y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        ((y:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))`;
    `{t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool) | t IN topspace(idele_topology (k:A ring)) /\
                ~(cbd_whittaker k ((y:((((A->complex)->complex)#((A->bool)->
                    (num->A->bool)#(num->A->bool)->bool))^2^2->complex)))
                    ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
                    k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                    bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) =
                    Cx(&0))}`]
    PROD_MEASURE_INTEGRABLE_MUL_IMP_LEFT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The factor in u of the mixed pair is integrable when that of the diagonal *)
(* pair is: the quotient is the unitary Hecke character of the pair.         *)

let RSZT_AUI_PAIR_INTEGRABLE = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space)
     (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->complex)) c
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x.
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\
        hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
        hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
        measure_integrable mi (\u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool). (xc1 u * cnj(xc1 u) * Cx(exp(--(c) *
            sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
            IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
            Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))))
        ==> measure_integrable mi
            (\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
            (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
            Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`] RSZT_HAAR_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex)`; `xc2:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool)->complex)`]
    RS_PAIR_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP RSZT_HECKE_FACTS)
    (LABEL_TAC "pm")) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))measure_space`; `\u:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool). (xc1 u * cnj(xc1 u) * Cx(exp(--(c) * sum
       (complex_embeddings (k:A ring)) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
       IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0))
       * Cx(idele_norm k (u) rpow (&2 * (x) - &2)))`;
       `(\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). xc1 u * cnj(xc2 u) * Cx(idele_norm (k:A ring) u rpow (-- &2)))`;
       `&1`]
    MEASURE_INTEGRABLE_COMPLEX_MUL_BOUNDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC THAV_RADON_MEASURE_MEASURABLE_CONTINUOUS THEN
      EXISTS_TAC `idele_topology (k:A ring)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)` THEN DISCH_TAC THEN
      USE_THEN "pm" (MP_TAC o SPEC
          `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)` o
        GEN_REWRITE_RULE I [has_modulus]) THEN
      ASM_REWRITE_TAC[RPOW_POW; real_pow] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_LE_REFL]];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))measure_space`; `\u:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
       (complex_embeddings (k:A ring)) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
       IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0))
       * Cx(idele_norm k (u) rpow (&2 * (x) - &2)))`;
    `\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (xc1 u * cnj(xc1 u) * Cx(exp(--(c) * sum (complex_embeddings
        (k:A ring)) (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
        (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0))
        * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
               (xc1 u * cnj(xc2 u) * Cx(idele_norm k u rpow (-- &2)))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RSZT_AUI_PAIR THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Transfer between the measures: a function of the infinite part, cut off   *)
(* to the congruence unit ideles, for the s-part measure of sb and for the   *)
(* Haar measure, against the function for the s-part measure of {}.          *)
(* ========================================================================= *)

let RSZT_SPART_CONG = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space) (sb:((A->bool)->bool))
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) d /\ d IN
            (integral_finite_adeles(ring_of_integers k)) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P (d) = &0) /\
            (!P. P IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P
            (d)) /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P
            = {ring_0 k}))
        ==> ?n. 0 < n /\ (!h:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool)->complex. (measure_integrable
            (s_part_measure k sb mi) (\a. if a IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ (measure_integrable mi (\a. if a IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ measure_integral (s_part_measure k
            {} mi) h = Cx(&(n)) * measure_integral (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
       (LABEL_TAC "sbp"))))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    S_PART_MEASURE_EMPTY_INTEGRAL_CONGRUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cmp")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)->complex` THEN
  REMOVE_THEN "cmp" (MP_TAC o SPEC
      `h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sb:((A->bool)->bool)`;
       `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))measure_space`;
    `\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\ ?z. z
        IN (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z)} then
        (h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex) (idele_part_at k {} (a))
               else Cx(&0)`]
    CBDRSP_S_PART_MEASURE_INTEGRAL_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `(\x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool).
        if x IN unit_ideles_outside (k:A ring) sb
        then (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\
            ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then
            (h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex) (idele_part_at k {} (a))
                        else Cx(&0)) (idele_part_at k (sb) (x))
        else Cx(&0)) =
    (\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). if u IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
        (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z)} then h (idele_part_at k
        {} (u)) else Cx(&0))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
       `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN
    ASM_CASES_TAC `(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool)) IN unit_ideles_outside (k:A ring) sb` THEN
    ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `ring_unit (adele_ring (k:A ring))
         (x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))` ASSUME_TAC THENL
       [UNDISCH_TAC `(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
           (num->A->bool)->bool)) IN unit_ideles_outside (k:A ring) sb` THEN
        SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
          `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
          `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`]
        RSZT_PART_CD_UNITS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
          `x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`]
        RSZT_PART_AT_FACTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN REFL_TAC;
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `~((x:((A->complex)->complex)#((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)) IN unit_ideles_outside (k:A ring) sb)` THEN
      MATCH_MP_TAC(TAUT `a ==> ~a ==> b`) THEN
      MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`; `sb:((A->bool)->bool)`]
        UNIT_IDELES_OUTSIDE_MONO) THEN
      REWRITE_TAC[EMPTY_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool)) IN {u:((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {}
          /\ ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
          ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k)) (d) z)}` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    REWRITE_TAC[]]);;

(* A function w on the ideles that is integrable and is a function h of the  *)
(* infinite part on the congruence unit ideles: h is integrable for the      *)
(* s-part measure of {}.                                                     *)

let RSZT_CONG_TRANSFER = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space)
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)
    (h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex).
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) d /\ d IN
            (integral_finite_adeles(ring_of_integers k)) /\
        measure_integrable mi w /\
        (!t. t IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} ==> w t = h
            (idele_part_at k {} (t)))
        ==> measure_integrable (s_part_measure k {} mi) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`; `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    S_PART_MEASURE_EMPTY_INTEGRAL_CONGRUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (MP_TAC o SPEC `h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool)->complex` o CONJUNCT2)) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). if u IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\ ?z. z
       IN (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z)} then
       (h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex) (idele_part_at k {} (u))
               else Cx(&0)) =
    (\u. if u IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
        (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z)} then w u else Cx(&0))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
       `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "eq" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC MEASURE_INTEGRABLE_ON_MEASURABLE_SET THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSZT_CD_MEASURABLE THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Multiplicative functions of the ideles that are 1 on the congruence unit  *)
(* ideles with infinite part 1: the value at an idele whose part at sb is a  *)
(* congruence unit is the value at the infinite part times the product of    *)
(* the powers of the values at the uniformizers outside sb.                  *)
(* ========================================================================= *)

let RSZT_OUTP_FINITE = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (adele_ring k) u
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers k) P
            (SND(u)) = &0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
         ~(P = {ring_0 (ring_of_integers k)}) /\
         ~(finite_adele_valuation (ring_of_integers k) P
             (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
             A->bool)->bool))) = &0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_ADELE_VALUATION_FINITE THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; IDELE_FINITE_PART];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_OF_INTEGERS] THEN SIMP_TAC[]]);;

let RSZT_PRODUCT_ZERO = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)) (ph:(A->bool)->complex).
        number_field k /\ ring_unit (adele_ring k) u /\
        ~(!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u)))
        ==> cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers k)
            P (SND(u)) = &0)}
              (\q. if &0 <= finite_adele_valuation (ring_of_integers k) q
                  (SND(u)) then ph q else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_OUTP_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `P:A->bool` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  UNDISCH_TAC `~(&0 <= finite_adele_valuation (ring_of_integers (k:A ring)) P
      (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))))` THEN INT_ARITH_TAC);;

let RSZT_CD_MULT_PART = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (chi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (a:((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)).
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\
        (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> chi w = Cx(&1)) /\
        a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> chi a = chi (idele_part_at k {} (a))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mu")
   (CONJUNCTS_THEN2 (LABEL_TAC "tr") ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "sp"))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `((ring_1(infinite_adele_ring (k:A
      ring))),SND(a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)))`]
    RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "mu" (MP_TAC o SPECL [`(idele_part_at (k:A ring) {}
      (a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)))`; `((ring_1(infinite_adele_ring (k:A
      ring))),SND(a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)))`])
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "sp" SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "tr" (MP_TAC o SPEC `((ring_1(infinite_adele_ring (k:A
      ring))),SND(a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool)))`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_RID]);;

let RSZT_MULT_FACTOR = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (chi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring
            k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
        (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> chi w = Cx(&1)) /\
        ring_unit (adele_ring k) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u))) /\
        (idele_part_at k (sb) (u)) IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> chi u =
            chi (idele_part_at k {} ((idele_part_at k (sb) (u)))) *
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers
                k) P (SND(u)) = &0)}
              (\P. chi(uniformizer_idele k P) pow
                  num_of_int(finite_adele_valuation (ring_of_integers k) P
                  (SND(u))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
     (CONJUNCTS_THEN2 (LABEL_TAC "sbp") (CONJUNCTS_THEN2 (LABEL_TAC "mu")
       (CONJUNCTS_THEN2 (LABEL_TAC "tr") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "nn") ASSUME_TAC))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `chi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex)`; `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)`]
    IDELE_MULTIPLICATIVE_FACTORIZATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC
       `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN STRIP_TAC THEN
    USE_THEN "tr" MATCH_MP_TAC THEN MATCH_MP_TAC RSZT_TRIVIAL_PART_CD THEN
    EXISTS_TAC `sb:((A->bool)->bool)` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RSZT_CD_MULT_PART THEN EXISTS_TAC
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  ASM_REWRITE_TAC[]);;

(* The two multiplicative functions of the proof: a power of the idele norm  *)
(* and the pair character with a power of the idele norm.                    *)

let RSZT_NORM_CHAR = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) e.
        number_field k
        ==> (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                   ==> Cx(idele_norm k (ring_mul (adele_ring k) x y) rpow e) =
                       Cx(idele_norm k x rpow e) *
                       Cx(idele_norm k y rpow e)) /\
            (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z
                IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
                (ring_1(infinite_adele_ring k))
                 ==> Cx(idele_norm k w rpow e) = Cx(&1))`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[IDELE_NORM_MUL; RPOW_MUL; CX_MUL];
    MP_TAC(ISPECL [`k:A ring`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`] RSZT_CD_NORM) THEN
    ASM_SIMP_TAC[RPOW_ONE]]);;

let RSZT_PAIR_CHAR = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->complex)) e.
        number_field k /\ hecke_character k xc1 /\ hecke_character k xc2 /\
        (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k))
             ==> xc1 w = Cx(&1) /\ xc2 w = Cx(&1))
        ==> (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                   ==> xc1(ring_mul (adele_ring k) x y) *
                       cnj(xc2(ring_mul (adele_ring k) x y)) *
                       Cx(idele_norm k (ring_mul (adele_ring k) x y) rpow e) =
                       (xc1 x * cnj(xc2 x) * Cx(idele_norm k x rpow e)) *
                       (xc1 y * cnj(xc2 y) * Cx(idele_norm k y rpow e))) /\
            (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z
                IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
                (ring_1(infinite_adele_ring k))
                 ==> xc1 w * cnj(xc2 w) * Cx(idele_norm k w rpow e) =
                     Cx(&1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) (CONJUNCTS_THEN2
     (ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) (LABEL_TAC "tr")))) THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[IDELE_NORM_MUL; RPOW_MUL; CX_MUL; CNJ_MUL] THEN
    CONV_TAC COMPLEX_RING;
    X_GEN_TAC `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)` THEN STRIP_TAC THEN
    USE_THEN "tr" (MP_TAC o SPEC
        `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)] THEN
    MP_TAC(ISPECL [`k:A ring`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`] RSZT_CD_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RPOW_ONE; CNJ_CX; COMPLEX_MUL_LID]]);;

(* The values at the uniformizer ideles: the local parameters of the two     *)
(* Euler products.                                                           *)

let RSZT_PRIME_NORM_POS = prove
 (`!(k:A ring) P. number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P =
     {ring_0 k}) ==> &0 < &(ideal_norm (ring_of_integers k) P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC);;

let RSZT_RPOW_NORM_IDENTITY = prove
 (`!a x. &0 < a
         ==> inv a rpow (&2 * x - &2) = a * a * (a rpow (--x)) pow 2 /\
             inv a rpow (x - &2) = a * a * a rpow (--x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RPOW_INV; GSYM RPOW_NEG] THENL
   [SUBGOAL_THEN `--(&2 * x - &2) = &2 + (--x + --x)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN `--(x - &2) = &2 + --x` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC]] THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_POW] THEN CONV_TAC REAL_RING);;

let RSZT_CHIA_UNIFORMIZER = prove
 (`!(k:A ring) (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)->complex))
     (xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (b1:((A->bool)->complex)) (b2:((A->bool)->complex)) x P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\
        b1 P = Cx(&(ideal_norm (ring_of_integers k) P)) * xc1(uniformizer_idele
            k P) /\
        b2 P = Cx(&(ideal_norm (ring_of_integers k) P)) * xc2(uniformizer_idele
            k P)
        ==> xc1(uniformizer_idele k P) * cnj(xc2(uniformizer_idele k P)) *
            Cx(idele_norm k (uniformizer_idele k P) rpow (&2 * x - &2)) =
            b1 P * cnj(b2 P) * Cx(&(ideal_norm (ring_of_integers k) P) rpow
                (--x)) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] IDELE_NORM_UNIFORMIZER_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`&(ideal_norm (ring_of_integers (k:A ring)) P)`; `x:real`]
      RSZT_RPOW_NORM_IDENTITY) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RSZT_PRIME_NORM_POS THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CX; CX_MUL; CX_POW] THEN
  CONV_TAC COMPLEX_RING);;

let RSZT_WFAC_UNIFORMIZER = prove
 (`!(k:A ring) x P (z1:complex) (z2:complex) n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})
        ==> (z1 / Cx(&(ideal_norm (ring_of_integers k) P) pow n)) * cnj(z2 /
            Cx(&(ideal_norm (ring_of_integers k) P) pow n)) *
            Cx(idele_norm k (uniformizer_idele k P) rpow (x - &2)) pow n =
            z1 * cnj z2 * Cx(&(ideal_norm (ring_of_integers k) P) rpow (--x))
                pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] IDELE_NORM_UNIFORMIZER_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RSZT_PRIME_NORM_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`&(ideal_norm (ring_of_integers (k:A ring)) P)`; `x:real`]
      RSZT_RPOW_NORM_IDENTITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)) pow n =
      Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_EQ_0; CX_INJ; DE_MORGAN_THM] THEN DISJ1_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[CNJ_DIV; CNJ_CX; CX_MUL; CX_POW; COMPLEX_POW_MUL;
                CNJ_POW] THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ========================================================================= *)
(* The factor in u of the mixed pair at an idele u: the function of the      *)
(* infinite part (cut off to the congruence unit ideles) at the part of u at *)
(* sb, times the product over the primes outside sb of the local function of *)
(* the valuation.                                                            *)
(* ========================================================================= *)

let RSZT_AUI_FACTOR = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->complex)) (b1:((A->bool)->complex))
     (b2:((A->bool)->complex)) c
    (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x
        (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)).
        number_field k /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k})) /\
        hecke_character k xc1 /\ hecke_character k xc2 /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\ d IN
            (integral_finite_adeles(ring_of_integers k)) /\ (!P. prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb) ==>
            finite_adele_valuation (ring_of_integers k) P (d) = &0) /\ (!P. P
            IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P (d))
            /\
        (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> xc1 w = Cx(&1) /\ xc2 w =
            Cx(&1)) /\ (!P. (prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})) /\ ~(P IN sb) ==> b1 P = Cx(&(ideal_norm
            (ring_of_integers k) P)) * xc1(uniformizer_idele k P) /\ b2 P =
            Cx(&(ideal_norm (ring_of_integers k) P)) * xc2(uniformizer_idele k
            P)) /\
        ring_unit (adele_ring k) u
        ==> (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings k)
            (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
            Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) =
            (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool). if a IN {u:((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool) | u IN unit_ideles_outside
                k {} /\ ?z. z IN (integral_finite_adeles(ring_of_integers k))
                /\ SND u = ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z)} then
                ((\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool). xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
                (complex_embeddings k) (\e. norm(FST(u) e) pow 2)) * idele_norm
                k u rpow (&2 * (x) - &2)))) (idele_part_at k {} (a)) else
                Cx(&0)) (idele_part_at k (sb) (u)) *
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers
                k) P (SND(u)) = &0)} (\q. (\(q:A->bool) (j:int). if &0 <= j
                then (b1 q * cnj(b2 q) * Cx(&(ideal_norm (ring_of_integers k)
                q) rpow (--(x))) pow 2) pow (num_of_int j) else Cx(&0)) q
                (finite_adele_valuation (ring_of_integers k) q (SND(u))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sbp")
   (CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "h2")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
         (CONJUNCTS_THEN2 (LABEL_TAC "tr") (CONJUNCTS_THEN2 (LABEL_TAC "bb")
           ASSUME_TAC)))))))))) THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) /\ ~(P IN sb) ==> &0 <= finite_adele_valuation
      (ring_of_integers k) P (SND(u:((A->complex)->complex)#((A->bool)->(num->
      A->bool)#(num->A->bool)->bool)))` THENL
   [FIRST_X_ASSUM(LABEL_TAC "nn");
    MP_TAC(ISPECL
     [`k:A ring`; `sb:((A->bool)->bool)`;
         `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)`;
      `\q:A->bool. ((b1:((A->bool)->complex)) q * cnj((b2:((A->bool)->complex))
          q) *
                    Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow
                        (--x)) pow 2) pow
                   (num_of_int(finite_adele_valuation (ring_of_integers k) q
                       (SND(u:((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool)))))`] RSZT_PRODUCT_ZERO)
                       THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    SUBGOAL_THEN `~((?z. z IN (integral_finite_adeles(ring_of_integers (k:A
        ring))) /\ SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)) = ring_add (finite_adele_ring(ring_of_integers
        k)) (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k))
        (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z)))`
     (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`]
      RSZT_INDICATOR_NONNEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC
     `~(!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(P IN sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
         (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))))` THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    RSZT_INDICATOR_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_LID];
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sb:((A->bool)->bool)`;
       `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
        A->bool)->bool)->complex)) u *
        cnj((xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)->complex)) u) *
               Cx(idele_norm (k:A ring) u rpow (&2 * x - &2))`;
                   `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                   A->bool)->bool)`]
    RSZT_MULT_FACTOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
       `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
       `xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`;
       `xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`;
                   `&2 * x - &2`] RSZT_PAIR_CHAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "fa")] THEN
  SUBGOAL_THEN
   `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0
       k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers k) P
       (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))) = &0)}
     (\q. if &0 <= finite_adele_valuation (ring_of_integers k) q (SND(u))
          then ((b1:((A->bool)->complex)) q * cnj((b2:((A->bool)->complex)) q)
              *
                Cx(&(ideal_norm (ring_of_integers k) q) rpow (--x)) pow 2) pow
               (num_of_int(finite_adele_valuation (ring_of_integers k) q
                   (SND(u))))
          else Cx(&0)) =
    cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers k) P
        (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))) = &0)}
     (\P. ((xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex))(uniformizer_idele k P) *
           cnj((xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
               A->bool)->bool)->complex))(uniformizer_idele k P)) *
           Cx(idele_norm k (uniformizer_idele k P) rpow (&2 * x - &2))) pow
          num_of_int(finite_adele_valuation (ring_of_integers k) P (SND(u))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:A->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= finite_adele_valuation (ring_of_integers (k:A ring)) q
        (SND(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)))` (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RSZT_CHIA_UNIFORMIZER THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "bb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FST (idele_part_at (k:A ring) {} ((idele_part_at k (sb)
      (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))))) = FST u`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[IDELE_PART_AT_EMPTY; idele_part_at]; ALL_TAC] THEN
  REMOVE_THEN "fa" MP_TAC THEN REWRITE_TAC[CX_MUL] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING
   `!z1 z2 z3 z4 z5 z6 z7 z8:complex.
        z1 * z2 * z4 = (z5 * z6 * z7) * z8
        ==> z1 * z2 * z3 * z4 = (z5 * z6 * z3 * z7) * z8`));;

(* The product of the local factors of the two Whittaker functions and of    *)
(* the powers of the norms of the uniformizers is the product of the local   *)
(* function of the valuation on the B side.                                  *)

let RSZT_BPROD = prove
 (`!(k:A ring) (sb:((A->bool)->bool)) (hs1:((A->bool)->num->complex))
     (hs2:((A->bool)->num->complex)) x
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (adele_ring k) t /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(t)))
        ==> cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers k)
            P (SND(t)) = &0)} (\P. if &0 <= finite_adele_valuation
            (ring_of_integers k) P (SND(t)) then hs1 P
            (num_of_int(finite_adele_valuation (ring_of_integers k) P
            (SND(t)))) / Cx(&(ideal_norm (ring_of_integers k) P) pow
            num_of_int(finite_adele_valuation (ring_of_integers k) P (SND(t))))
            else Cx(&0)) *
            cnj(cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                {ring_0 k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation
                (ring_of_integers k) P (SND(t)) = &0)} (\P. if &0 <=
                finite_adele_valuation (ring_of_integers k) P (SND(t)) then hs2
                P (num_of_int(finite_adele_valuation (ring_of_integers k) P
                (SND(t)))) / Cx(&(ideal_norm (ring_of_integers k) P) pow
                num_of_int(finite_adele_valuation (ring_of_integers k) P
                (SND(t)))) else Cx(&0))) *
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers
                k) P (SND(t)) = &0)} (\P. Cx(idele_norm k (uniformizer_idele k
                P) rpow (x - &2)) pow num_of_int(finite_adele_valuation
                (ring_of_integers k) P (SND(t)))) =
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers
                k) P (SND(t)) = &0)} (\q. (\(q:A->bool) (j:int). if &0 <= j
                then hs1 q (num_of_int j) * cnj(hs2 q (num_of_int j)) *
                Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x))) pow
                (num_of_int j) else Cx(&0)) q (finite_adele_valuation
                (ring_of_integers k) q (SND(t))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "nn"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_OUTP_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[CNJ_CPRODUCT; GSYM CPRODUCT_MUL] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= finite_adele_valuation (ring_of_integers (k:A ring)) q
      (SND(t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)))` (fun th -> REWRITE_TAC[th]) THENL
   [USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RSZT_WFAC_UNIFORMIZER THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The factor in t of the mixed pair at an idele t: the function of the      *)
(* infinite part (cut off to the congruence unit ideles of d3) at the part   *)
(* of t at sb, times the product over the primes outside sb of the local     *)
(* function of the valuation.                                                *)
(* ========================================================================= *)

let RSZT_BTI_FACTOR = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 U2 sb chis N1 a1 b1 chi1 ac1
    N2 a2 b2 chi2 ac2 f1 f2 (hs1:((A->bool)->num->complex))
        (hs2:((A->bool)->num->complex))
        (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))
        (d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    x (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc1 /\ cbd_level k sb U1 /\
        f1 IN cbd_class_space k s0 xc1 U1 sb chis ((N1,a1,b1),chi1,ac1) /\
        hecke_character k xc2 /\ cbd_level k sb U2 /\
        f2 IN cbd_class_space k s0 xc2 U2 sb chis ((N2,a2,b2),chi2,ac2) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k})) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs1 P 0 = Cx(&1) /\ hs1 P 1 = a1 P /\ (!n. hs1 P(n + 2)
            = a1 P * hs1 P(n + 1) - b1 P * hs1 P n)) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs2 P 0 = Cx(&1) /\ hs2 P 1 = a2 P /\ (!n. hs2 P(n + 2)
            = a2 P * hs2 P(n + 1) - b2 P * hs2 P n)) /\
        (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f1) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d3 /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P (d3) = &0) /\
            (!P. P IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P
            (d3)) /\
        {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} SUBSET U2 /\
            ring_unit (adele_ring k) t
        ==> (cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))) =
            (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool). if a IN {u:((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool) | u IN unit_ideles_outside
                k {} /\ ?z. z IN (integral_finite_adeles(ring_of_integers k))
                /\ SND u = ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d3) z)} then
                ((\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool). cbd_whittaker k (f1) ((ring_mat2 (t)
                (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker
                k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
                (ring_0(adele_ring k)) (ring_1(adele_ring
                k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2))))
                (idele_part_at k {} (a)) else Cx(&0)) (idele_part_at k (sb)
                (t)) *
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers
                k) P (SND(t)) = &0)} (\q. (\(q:A->bool) (j:int). if &0 <= j
                then hs1 q (num_of_int j) * cnj(hs2 q (num_of_int j)) *
                Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x))) pow
                (num_of_int j) else Cx(&0)) q (finite_adele_valuation
                (ring_of_integers k) q (SND(t))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "df") (CONJUNCTS_THEN2 (LABEL_TAC "sbp")
           (CONJUNCTS_THEN2 (LABEL_TAC "r1") (CONJUNCTS_THEN2
             (LABEL_TAC "r2") (CONJUNCTS_THEN2 (LABEL_TAC "cut")
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dz")
                 (CONJUNCTS_THEN2 (LABEL_TAC "dp") (CONJUNCTS_THEN2
                   (LABEL_TAC "kd") ASSUME_TAC))))))))))))))))) THEN
  REWRITE_TAC[] THEN
  MP_TAC(rszt_inst
   [("xc",`xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`);
       ("U",`U1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`); ("N",`N1:(A->bool)`);
    ("a",`a1:((A->bool)->complex)`); ("b",`b1:((A->bool)->complex)`);
        ("chi",`chi1:((A->real)->complex^2^2->complex)`);
    ("ac",`ac1:((((A->complex)->complex)^2^2->complex)->complex)`);
        ("f",`f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)`); ("hs",`hs1:((A->bool)->num->complex)`)]
    RSZT_CUTOFF_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    RSZT_PART_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pcd")] THEN
  USE_THEN "pcd" SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  SUBGOAL_THEN `(idele_part_at (k:A ring) (sb)
      (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))) IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
      (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
      (finite_adele_ring(ring_of_integers k))
      (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
      (finite_adele_ring(ring_of_integers k)) (d3) z)}` ASSUME_TAC THENL
   [USE_THEN "pcd" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "pcd" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_PART_AT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p0" o last o CONJUNCTS))
  THEN USE_THEN "p0" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(rszt_inst
   [("xc",`xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`);
       ("U",`U2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`); ("N",`N2:(A->bool)`);
    ("a",`a2:((A->bool)->complex)`); ("b",`b2:((A->bool)->complex)`);
        ("chi",`chi2:((A->real)->complex^2^2->complex)`);
    ("ac",`ac2:((((A->complex)->complex)^2^2->complex)->complex)`);
        ("f",`f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)`); ("hs",`hs2:((A->bool)->num->complex)`)]
    RSZT_WHITTAKER_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(rszt_inst
   [("xc",`xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`);
       ("U",`U2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`);
    ("tb",`((N2:(A->bool),a2:((A->bool)->complex),b2:((A->bool)->
        complex)),chi2:((A->real)->complex^2^2->complex),ac2:((((A->complex)->
        complex)^2^2->complex)->complex))`);
    ("f",`f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)`);
        ("d",`d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);
        ("t",`(idele_part_at (k:A ring) (sb)
        (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)))`)]
    RSZT_CD_WHITTAKER_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "p0" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P =
      {ring_0 k}) /\ ~(P IN sb) ==> &0 <= finite_adele_valuation
      (ring_of_integers k) P (SND(t:((A->complex)->complex)#((A->bool)->(num->
      A->bool)#(num->A->bool)->bool)))` THENL
   [FIRST_X_ASSUM(LABEL_TAC "nn");
    MP_TAC(ISPECL
     [`k:A ring`; `sb:((A->bool)->bool)`;
         `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)`;
      `\q:A->bool. (hs2:((A->bool)->num->complex)) q
          (num_of_int(finite_adele_valuation (ring_of_integers (k:A ring)) q
          (SND(t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))))) /
                   Cx(&(ideal_norm (ring_of_integers k) q) pow
                       num_of_int(finite_adele_valuation (ring_of_integers k) q
                       (SND(t:((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool)))))`]
      RSZT_PRODUCT_ZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `sb:((A->bool)->bool)`;
         `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)`;
      `\q:A->bool. (hs1:((A->bool)->num->complex)) q
          (num_of_int(finite_adele_valuation (ring_of_integers (k:A ring)) q
          (SND(t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))))) *
                   cnj((hs2:((A->bool)->num->complex)) q
                       (num_of_int(finite_adele_valuation (ring_of_integers k)
                       q (SND(t:((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool)))))) *
                   Cx(&(ideal_norm (ring_of_integers k) q) rpow (--x)) pow
                   (num_of_int(finite_adele_valuation (ring_of_integers k) q
                       (SND(t:((A->complex)->complex)#((A->bool)->(num->A->
                       bool)#(num->A->bool)->bool)))))`]
      RSZT_PRODUCT_ZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; CNJ_CX]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `sb:((A->bool)->bool)`;
       `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). Cx(idele_norm (k:A ring) t rpow (x - &2))`;
        `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`]
    RSZT_MULT_FACTOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
       `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `x - &2`]
       RSZT_NORM_CHAR) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "p0" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `hs1:((A->bool)->num->complex)`; `hs2:((A->bool)->num->complex)`;
                 `x:real`; `t:((A->complex)->complex)#((A->bool)->(num->A->
                     bool)#(num->A->bool)->bool)`] RSZT_BPROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CNJ_MUL] THEN
  MATCH_ACCEPT_TAC(COMPLEX_RING
   `!z1 z2 z3 z4 z5 z6 z7:complex.
        z1 * z2 * z3 = z4
        ==> (z5 * z1) * (z6 * z2) * z7 * z3 = (z5 * z6 * z7) * z4`));;

(* ========================================================================= *)
(* The local series of the two Euler products: the one-sided functions of    *)
(* the valuation, their sums and the bounds of the sums of norms.            *)
(* ========================================================================= *)

let RSZT_INFSUM_NORM_POS = prove
 (`!c:num->complex.
        real_summable (from 0) (\n. norm(c n))
        ==> &0 <= real_infsum (from 0) (\n. norm(c n))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SERIES_POS THEN
  MAP_EVERY EXISTS_TAC [`\n:num. norm((c:num->complex) n)`; `from 0`] THEN
  ASM_REWRITE_TAC[REAL_SUMS_INFSUM; NORM_POS_LE]);;

let RSZT_GEOMETRIC_SIDED = prove
 (`!(w:complex) (ph:int->complex).
        norm w < &1 /\
        (!j. ph j = if &0 <= j then w pow (num_of_int j) else Cx(&0))
        ==> ph(&0) = Cx(&1) /\ real_summable (from 0) (\n. norm(ph(&n))) /\
            real_summable (from 1) (\n. norm(ph(--(&n)))) /\
            (real_infsum (from 0) (\n. norm(ph(&n))) + real_infsum (from 1)
                (\n. norm(ph(--(&n))))) = inv(&1 - norm w) /\
            (infsum (from 0) (\n. ph(&n)) + infsum (from 1) (\n. ph(--(&n)))) =
                inv(Cx(&1) - w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ph")) THEN
  MP_TAC(SPEC `w:complex` RSZT_GEOMETRIC_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o MATCH_MP INFSUM_UNIQUE))) THEN
  MP_TAC(ISPECL [`\n:num. (w:complex) pow n`; `ph:int->complex`]
    RSZT_ONE_SIDED) THEN
  REWRITE_TAC[complex_pow] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ph" (K ALL_TAC) THEN ASM_REWRITE_TAC[GSYM CONJ_ASSOC]);;

let RSZT_SQUARE_BOUNDS = prove
 (`!r. &0 < r /\ r < &1 / &2
       ==> r pow 2 < &1 /\ &0 <= inv(&1 - r pow 2) /\
           inv(&1 - r pow 2) <= inv(&1 - r) pow 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `r pow 2 <= r` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_1] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

let RSZT_PHA_LOCAL = prove
 (`!(k:A ring) x (z1:complex) (z2:complex) q (ph:int->complex).
        number_field k /\ prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0
            k}) /\ &1 < x /\
        norm z1 = &1 /\ norm z2 = &1 /\
        (!j. ph j = if &0 <= j
                    then (z1 * cnj z2 * Cx(&(ideal_norm (ring_of_integers k) q)
                        rpow (--x)) pow 2) pow
                         (num_of_int j)
                    else Cx(&0))
        ==> ph(&0) = Cx(&1) /\ real_summable (from 0) (\n. norm(ph(&n))) /\
            real_summable (from 1) (\n. norm(ph(--(&n)))) /\
            &0 <= (real_infsum (from 0) (\n. norm(ph(&n))) + real_infsum (from
                1) (\n. norm(ph(--(&n))))) /\
            (real_infsum (from 0) (\n. norm(ph(&n))) + real_infsum (from 1)
                (\n. norm(ph(--(&n))))) <= inv(&1 - inv(&(ideal_norm
                (ring_of_integers k) q) rpow x)) pow 1 /\
            (infsum (from 0) (\n. ph(&n)) + infsum (from 1) (\n. ph(--(&n)))) =
            inv(Cx(&1) - z1 * cnj z2 * Cx(&(ideal_norm (ring_of_integers k) q)
                rpow (--x)) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "ph"))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `x:real`]
    NUMBER_FIELD_PRIME_NORM_RPOW_NEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (fun th -> REWRITE_TAC[SYM th]) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `norm(z1 * cnj z2 * Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow
       (--x)) pow 2) =
    (&(ideal_norm (ring_of_integers k) q) rpow (--x)) pow 2`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_POW;
                    COMPLEX_NORM_CX; REAL_MUL_LID; REAL_POW2_ABS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`z1 * cnj z2 * Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--x))
       pow 2`; `ph:int->complex`]
    RSZT_GEOMETRIC_SIDED) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; USE_THEN "ph" ACCEPT_TAC] THEN
    REMOVE_THEN "ph" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--x)`
        RSZT_SQUARE_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ph" (K ALL_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--x)`
      RSZT_SQUARE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The local series of the t-integral: the Hecke sequences of the two        *)
(* members at N(q)^(-x) (the local series RS_LOCAL_SERIES).                  *)

let RSZT_PRIME_NORM_RPOW_LE = prove
 (`!(k:A ring) q x.
        number_field k /\ prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0
            k}) /\ &1 < x
        ==> norm(Cx(&(ideal_norm (ring_of_integers k) q) rpow (--x))) =
            &(ideal_norm (ring_of_integers k) q) rpow (--x) /\
            &(ideal_norm (ring_of_integers k) q) rpow (--x) <= &2 rpow (--x) /\
            &(ideal_norm (ring_of_integers k) q) rpow (--x) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `x:real`]
    NUMBER_FIELD_PRIME_NORM_RPOW_NEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let RSZT_PHB_LOCAL = prove
 (`!(k:A ring) x m (hs1:num->complex) (hs2:num->complex) a1 b1 a2 b2 q
    (ph:int->complex).
        (!(hs1:num->complex) (hs2:num->complex) a1 b1 a2 b2 y. (?al be. norm al
            = &1 /\ norm be = &1 /\ a1 = al + be /\ b1 = al * be) /\ (?al be.
            norm al = &1 /\ norm be = &1 /\ a2 = al + be /\ b2 = al * be) /\
            hs1 0 = Cx(&1) /\ hs1 1 = a1 /\ (!n. hs1(n + 2) = a1 * hs1(n + 1) -
            b1 * hs1 n) /\ hs2 0 = Cx(&1) /\ hs2 1 = a2 /\ (!n. hs2(n + 2) = a2
            * hs2(n + 1) - b2 * hs2 n) /\ norm y <= &2 rpow (--(x)) ==>
            real_summable (from 0) (\n. norm(hs1 n * cnj(hs2 n) * y pow n)) /\
            real_infsum (from 0) (\n. norm(hs1 n * cnj(hs2 n) * y pow n)) <=
            inv(&1 - norm y) pow (m)) /\
        (!j. ph j = if &0 <= j
                    then hs1 (num_of_int j) * cnj(hs2 (num_of_int j)) *
                         Cx(&(ideal_norm (ring_of_integers k) q) rpow (--x))
                            pow (num_of_int j)
                    else Cx(&0)) /\
        number_field k /\ prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0
            k}) /\ &1 < x /\
        (?al be. norm al = &1 /\ norm be = &1 /\ a1 = al + be /\ b1 = al * be)
            /\ (?al be. norm al = &1 /\ norm be = &1 /\ a2 = al + be /\ b2 = al
            * be) /\
        hs1 0 = Cx(&1) /\ hs1 1 = a1 /\ (!n. hs1(n + 2) = a1 * hs1(n + 1) - b1
            * hs1 n) /\ hs2 0 = Cx(&1) /\ hs2 1 = a2 /\ (!n. hs2(n + 2) = a2 *
            hs2(n + 1) - b2 * hs2 n)
        ==> ph(&0) = Cx(&1) /\ real_summable (from 0) (\n. norm(ph(&n))) /\
            real_summable (from 1) (\n. norm(ph(--(&n)))) /\
            &0 <= (real_infsum (from 0) (\n. norm(ph(&n))) + real_infsum (from
                1) (\n. norm(ph(--(&n))))) /\
            (real_infsum (from 0) (\n. norm(ph(&n))) + real_infsum (from 1)
                (\n. norm(ph(--(&n))))) <= inv(&1 - inv(&(ideal_norm
                (ring_of_integers k) q) rpow x)) pow m /\
            (infsum (from 0) (\n. ph(&n)) + infsum (from 1) (\n. ph(--(&n)))) =
            (Cx(&1) - b1 * cnj b2 * Cx(&(ideal_norm (ring_of_integers k) q)
                rpow (--x)) pow 2) *
            cbd_rs_factor a1 b1 a2 b2 (Cx(&(ideal_norm (ring_of_integers k) q)
                rpow (--x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hlb") (CONJUNCTS_THEN2
   (LABEL_TAC "ph") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2 (LABEL_TAC "u2")
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "r1") (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "r2")))))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `x:real`]
    RSZT_PRIME_NORM_RPOW_LE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "hlb" (MP_TAC o SPECL
   [`hs1:num->complex`; `hs2:num->complex`; `a1:complex`; `b1:complex`;
    `a2:complex`; `b2:complex`; `Cx(&(ideal_norm (ring_of_integers (k:A ring))
        q) rpow (--x))`]) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "ph" (K ALL_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "bd"))] THEN
  MP_TAC(ISPECL
   [`a1:complex`; `b1:complex`; `a2:complex`; `b2:complex`;
    `hs1:num->complex`; `hs2:num->complex`; `Cx(&(ideal_norm (ring_of_integers
        (k:A ring)) q) rpow (--x))`]
    RS_LOCAL_SERIES) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "ph" (K ALL_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o MATCH_MP INFSUM_UNIQUE)] THEN
  MP_TAC(ISPECL
   [`\n:num. (hs1:num->complex) n * cnj((hs2:num->complex) n) *
             Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--x)) pow
                 n`; `ph:int->complex`]
    RSZT_ONE_SIDED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[complex_pow; CNJ_CX; COMPLEX_MUL_LID]; ALL_TAC] THEN
  REMOVE_THEN "ph" (K ALL_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPEC
     `\n:num. (hs1:num->complex) n * cnj((hs2:num->complex) n) *
              Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--x)) pow
                  n` RSZT_INFSUM_NORM_POS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "sm" ACCEPT_TAC;
    REWRITE_TAC[GSYM RPOW_NEG] THEN REMOVE_THEN "bd" MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* On the congruence unit ideles the two factors are functions of the        *)
(* infinite part: the factor in u, and the cut-off member on the torus.      *)
(* ========================================================================= *)

let RSZT_AUI_ON_CD = prove
 (`!(k:A ring) (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool)->complex))
     (xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) c (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x
     (u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ hecke_character k xc1 /\ hecke_character k xc2 /\
        (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> xc1 w = Cx(&1) /\ xc2 w =
            Cx(&1)) /\ u IN {u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings k)
            (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
            Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) =
            (\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool). xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
            (complex_embeddings k) (\e. norm(FST(u) e) pow 2)) * idele_norm k u
            rpow (&2 * (x) - &2))) (idele_part_at k {} (u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "h1")
   (CONJUNCTS_THEN2 (LABEL_TAC "h2") (CONJUNCTS_THEN2 (LABEL_TAC "tr")
     ASSUME_TAC)))) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex)`; `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)`]
    RSZT_CD_MULT_PART) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "h1" (MP_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN SIMP_TAC[];
      X_GEN_TAC `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)` THEN DISCH_TAC THEN
      USE_THEN "tr" (MP_TAC o SPEC
          `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`) THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex)`; `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)`]
    RSZT_CD_MULT_PART) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "h2" (MP_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN SIMP_TAC[];
      X_GEN_TAC `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)` THEN DISCH_TAC THEN
      USE_THEN "tr" (MP_TAC o SPEC
          `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`) THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_NORM_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IDELE_PART_AT_EMPTY; CX_MUL]);;

let RSZT_CD_OUTP_EMPTY = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ t IN {u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} ==> {P |
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) /\ ~(finite_adele_valuation (ring_of_integers k) P (SND(t)) =
            &0)} = {}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    UNIT_IDELES_OUTSIDE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; NOT_IN_EMPTY] THEN
  ASM_MESON_TAC[]);;

let RSZT_CUTOFF_ON_CD = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis N a b chi ac f
     (hs:((A->bool)->num->complex))
    (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex)) (d3:(A->bool)->(num->A->bool)#(num->A->bool)->
        bool) (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ f IN cbd_class_space k
            s0 xc U sb chis ((N,a,b),chi,ac) /\ (!P. (prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs P 0 = Cx(&1) /\ hs P 1 = a P /\ (!n. hs P(n + 2) = a
            P * hs P(n + 1) - b P * hs P n)) /\
        (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\ (!P. P IN sb ==> prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ t IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)}
        ==> cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) = cbd_whittaker k (f) ((ring_mat2
            ((idele_part_at k {} (t))) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df")
       (CONJUNCTS_THEN2 (LABEL_TAC "rec") (CONJUNCTS_THEN2 (LABEL_TAC "cut")
         (CONJUNCTS_THEN2 (LABEL_TAC "sbp") ASSUME_TAC))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "in" o last o CONJUNCTS))
  THEN
  SUBGOAL_THEN `(?z. z IN (integral_finite_adeles(ring_of_integers (k:A ring)))
      /\ !P. P IN sb ==> SND(t:((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool)) P = ring_add
      (finite_adele_ring(ring_of_integers k))
      (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
      (finite_adele_ring(ring_of_integers k))
      (d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z) P)` ASSUME_TAC
      THENL
   [REMOVE_THEN "in" (X_CHOOSE_THEN
       `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)
       THEN
    EXISTS_TAC `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(rszt_inst [] RSZT_CUTOFF_FACTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`]
    RSZT_CD_OUTP_EMPTY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_RID]);;

(* From the local facts to the two hypotheses on the functions of the        *)
(* valuation of S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT (the integral of  *)
(* a product over the primes).                                               *)

let RSZT_FAMILY_HYPS = prove
 (`!(k:A ring) (sb:((A->bool)->bool)) x m (phv:(A->bool)->int->complex).
        number_field k /\ &1 < x /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\ ~(q IN
            sb)
             ==> phv q(&0) = Cx(&1) /\ real_summable (from 0) (\n. norm(phv
                 q(&n))) /\ real_summable (from 1) (\n. norm(phv q(--(&n)))) /\
                 &0 <= (real_infsum (from 0) (\n. norm(phv q(&n))) +
                 real_infsum (from 1) (\n. norm(phv q(--(&n))))) /\
                 (real_infsum (from 0) (\n. norm(phv q(&n))) + real_infsum
                     (from 1) (\n. norm(phv q(--(&n))))) <= inv(&1 -
                     inv(&(ideal_norm (ring_of_integers k) q) rpow x)) pow m)
        ==> (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\ ~(q
            IN sb) ==> phv q(&0) = Cx(&1) /\ real_summable (from 0) (\n.
            norm(phv q(&n))) /\ real_summable (from 1) (\n. norm(phv
            q(--(&n))))) /\
            (?b. !u. FINITE u /\ (!q. q IN u ==> prime_ideal (ring_of_integers
                k) q /\ ~(q = {ring_0 k}) /\ ~(q IN sb))
                     ==> product u (\q. (real_infsum (from 0) (\n. norm(phv
                         q(&n))) + real_infsum (from 1) (\n. norm(phv
                         q(--(&n)))))) <= b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "loc"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:real`; `m:num`] RSZT_EULER_POWER_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  X_GEN_TAC `u:(A->bool)->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`u:(A->bool)->bool`;
    `\q:A->bool. (real_infsum (from 0) (\n. norm((phv:(A->bool)->int->complex)
        q(&n))) + real_infsum (from 1) (\n. norm((phv:(A->bool)->int->complex)
        q(--(&n)))))`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The integral over the central ideles: the local facts of the geometric    *)
(* series, the integrability of the function of the infinite part for the    *)
(* s-part measure of sb, and the Euler product.                              *)
(* ========================================================================= *)

let RSZT_A_LOCAL = prove
 (`!(k:A ring) (sb:((A->bool)->bool)) (a1:((A->bool)->complex))
     (b1:((A->bool)->complex)) (a2:((A->bool)->complex))
     (b2:((A->bool)->complex)) x.
        number_field k /\ &1 < x /\ (!P. (prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k})) /\ ~(P IN sb) ==> (?al be. norm al = &1 /\ norm
            be = &1 /\ a1 P = al + be /\ b1 P = al * be) /\ (?al be. norm al =
            &1 /\ norm be = &1 /\ a2 P = al + be /\ b2 P = al * be))
        ==> !q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\ ~(q
            IN sb)
                ==> (\(q:A->bool) (j:int). if &0 <= j then (b1 q * cnj(b2 q) *
                    Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x))) pow
                    2) pow (num_of_int j) else Cx(&0)) q(&0) = Cx(&1) /\
                    real_summable (from 0) (\n. norm((\(q:A->bool) (j:int). if
                    &0 <= j then (b1 q * cnj(b2 q) * Cx(&(ideal_norm
                    (ring_of_integers k) q) rpow (--(x))) pow 2) pow
                    (num_of_int j) else Cx(&0)) q(&n))) /\ real_summable (from
                    1) (\n. norm((\(q:A->bool) (j:int). if &0 <= j then (b1 q *
                    cnj(b2 q) * Cx(&(ideal_norm (ring_of_integers k) q) rpow
                    (--(x))) pow 2) pow (num_of_int j) else Cx(&0)) q(--(&n))))
                    /\
                    &0 <= (real_infsum (from 0) (\n. norm((\(q:A->bool)
                        (j:int). if &0 <= j then (b1 q * cnj(b2 q) *
                        Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x)))
                        pow 2) pow (num_of_int j) else Cx(&0)) q(&n))) +
                        real_infsum (from 1) (\n. norm((\(q:A->bool) (j:int).
                        if &0 <= j then (b1 q * cnj(b2 q) * Cx(&(ideal_norm
                        (ring_of_integers k) q) rpow (--(x))) pow 2) pow
                        (num_of_int j) else Cx(&0)) q(--(&n))))) /\
                    (real_infsum (from 0) (\n. norm((\(q:A->bool) (j:int). if
                        &0 <= j then (b1 q * cnj(b2 q) * Cx(&(ideal_norm
                        (ring_of_integers k) q) rpow (--(x))) pow 2) pow
                        (num_of_int j) else Cx(&0)) q(&n))) + real_infsum (from
                        1) (\n. norm((\(q:A->bool) (j:int). if &0 <= j then (b1
                        q * cnj(b2 q) * Cx(&(ideal_norm (ring_of_integers k) q)
                        rpow (--(x))) pow 2) pow (num_of_int j) else Cx(&0))
                        q(--(&n))))) <=
                    inv(&1 - inv(&(ideal_norm (ring_of_integers k) q) rpow x))
                        pow 1 /\
                    (infsum (from 0) (\n. (\(q:A->bool) (j:int). if &0 <= j
                        then (b1 q * cnj(b2 q) * Cx(&(ideal_norm
                        (ring_of_integers k) q) rpow (--(x))) pow 2) pow
                        (num_of_int j) else Cx(&0)) q(&n)) + infsum (from 1)
                        (\n. (\(q:A->bool) (j:int). if &0 <= j then (b1 q *
                        cnj(b2 q) * Cx(&(ideal_norm (ring_of_integers k) q)
                        rpow (--(x))) pow 2) pow (num_of_int j) else Cx(&0))
                        q(--(&n)))) =
                    inv(Cx(&1) - b1 q * cnj(b2 q) *
                                 Cx(&(ideal_norm (ring_of_integers k) q) rpow
                            (--x)) pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "un"))) THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm((b1:((A->bool)->complex)) q) = &1 /\
      norm((b2:((A->bool)->complex)) q) = &1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "un" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:real`; `(b1:((A->bool)->complex)) q`;
       `(b2:((A->bool)->complex)) q`; `q:A->bool`;
    `(\(q:A->bool) (j:int). if &0 <= j then (b1 q * cnj(b2 q) * Cx(&(ideal_norm
        (ring_of_integers (k:A ring)) q) rpow (--(x))) pow 2) pow (num_of_int
        j) else Cx(&0)) q`] RSZT_PHA_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let RSZT_A_SPART_INTEGRABLE = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space) (sb:((A->bool)->bool))
     (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->complex)) c
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    x n.
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\
        hecke_character k xc1 /\ hecke_character k xc2 /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\ (!w. w IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> xc1 w = Cx(&1) /\ xc2 w =
            Cx(&1)) /\ (!h:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool)->complex. (measure_integrable (s_part_measure
            k sb mi) (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\
            ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ (measure_integrable mi (\a. if a IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ measure_integral (s_part_measure k
            {} mi) h = Cx(&(n)) * measure_integral (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0))) /\
        measure_integrable mi (\u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) *
            sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
            IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
            Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))))
        ==> measure_integrable (s_part_measure k sb mi)
              (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                  bool)->bool). if a IN {u:((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool) | u IN
                  unit_ideles_outside k {} /\ ?z. z IN
                  (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                  ring_add (finite_adele_ring(ring_of_integers k))
                  (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                  (finite_adele_ring(ring_of_integers k)) (d) z)} then
                  ((\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool). xc1 u * cnj(xc2 u) * Cx(exp(--(c) *
                  sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2)) *
                  idele_norm k u rpow (&2 * (x) - &2)))) (idele_part_at k {}
                  (a)) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tr")
       (CONJUNCTS_THEN2 (LABEL_TAC "np") ASSUME_TAC))))))) THEN
  REMOVE_THEN "np" (MP_TAC o SPEC
      `(\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool). xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings (k:A
      ring)) (\e. norm(FST(u) e) pow 2)) * idele_norm k u rpow (&2 * (x) -
      &2)))`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `(\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\ ?z. z
       IN (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z)} then
       ((\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings k)
       (\e. norm(FST(u) e) pow 2)) * idele_norm k u rpow (&2 * (x) - &2))))
       (idele_part_at k {} (a)) else Cx(&0)) =
    (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
        (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z)} then (xc1 a * cnj(xc2
        a) * Cx(exp(--(c) * sum (complex_embeddings k) (\e. norm(FST(a) e) pow
        2))) * (if ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\
        SND(a) = ring_add (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0))
        * Cx(idele_norm k (a) rpow (&2 * (x) - &2))) else Cx(&0))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
       `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(BETA_RULE RSZT_AUI_ON_CD) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_INTEGRABLE_ON_MEASURABLE_SET THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSZT_CD_MEASURABLE THEN
    ASM_REWRITE_TAC[]]);;

(* The integral over the central ideles as the integral over the infinite    *)
(* ideles times the Euler product of the geometric series.                   *)

let RSZT_A_INTEGRAL = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space) (sb:((A->bool)->bool))
     (xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)->complex)) (xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)->complex))
    (a1:((A->bool)->complex)) (b1:((A->bool)->complex))
        (a2:((A->bool)->complex)) (b2:((A->bool)->complex)) c
        (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x n.
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\ FINITE sb /\ (!P. P IN sb ==> prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        hecke_character k xc1 /\ hecke_character k xc2 /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\ d IN
            (integral_finite_adeles(ring_of_integers k)) /\ (!P. prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb) ==>
            finite_adele_valuation (ring_of_integers k) P (d) = &0) /\ (!P. P
            IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P (d))
            /\
        (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> xc1 w = Cx(&1) /\ xc2 w =
            Cx(&1)) /\ (!P. (prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})) /\ ~(P IN sb) ==> b1 P = Cx(&(ideal_norm
            (ring_of_integers k) P)) * xc1(uniformizer_idele k P) /\ b2 P =
            Cx(&(ideal_norm (ring_of_integers k) P)) * xc2(uniformizer_idele k
            P)) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> (?al be. norm al = &1 /\ norm be = &1 /\ a1 P = al + be
            /\ b1 P = al * be) /\ (?al be. norm al = &1 /\ norm be = &1 /\ a2 P
            = al + be /\ b2 P = al * be)) /\ &1 < x /\ 0 < n /\
            (!h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex. (measure_integrable (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ (measure_integrable mi (\a. if a IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ measure_integral (s_part_measure k
            {} mi) h = Cx(&(n)) * measure_integral (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0))) /\
        measure_integrable mi (\u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) *
            sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
            IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
            Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))))
        ==> ?z. ((\q. inv(Cx(&1) - b1 q * cnj(b2 q) *
                              Cx(&(ideal_norm (ring_of_integers k) q) rpow
                            (--x)) pow 2))
                 family_products z) {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN sb)} /\
                measure_integral mi (\u:((A->complex)->complex)#((A->bool)->
                    (num->A->bool)#(num->A->bool)->bool). (xc1 u * cnj(xc2 u) *
                    Cx(exp(--(c) * sum (complex_embeddings k) (\e. norm(FST(u)
                    e) pow 2))) * (if ?z. z IN
                    (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                    ring_add (finite_adele_ring(ring_of_integers k))
                    (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                    (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1)
                    else Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))))
                    =
                inv(Cx(&n)) * measure_integral (s_part_measure k {} mi) (\u.
                    xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings
                    k) (\e. norm(FST(u) e) pow 2)) * idele_norm k u rpow (&2 *
                    (x) - &2))) * z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sbp")
   (CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "h2")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
   (CONJUNCTS_THEN2 (LABEL_TAC "tr") (CONJUNCTS_THEN2 (LABEL_TAC "bb")
   (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "np")
   (LABEL_TAC "ai"))))))))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`; `a1:((A->bool)->complex)`;
      `b1:((A->bool)->complex)`;
                 `a2:((A->bool)->complex)`; `b2:((A->bool)->complex)`;
                     `x:real`] RSZT_A_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "loc")] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`; `x:real`; `1`;
      `(\(q:A->bool) (j:int). if &0 <= j then (b1 q * cnj(b2 q) *
      Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--(x))) pow 2) pow
      (num_of_int j) else Cx(&0))`]
    RSZT_FAMILY_HYPS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fh1") (LABEL_TAC "fh2"))] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`; `sb:((A->bool)->bool)`;
      `xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->complex)`;
                 `xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool)->complex)`; `c:real`;
                     `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                     `x:real`; `n:num`]
    RSZT_A_SPART_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REMOVE_THEN "np" (LABEL_TAC "npa" o last o CONJUNCTS o
    SPEC `(\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool). xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
        (complex_embeddings (k:A ring)) (\e. norm(FST(u) e) pow 2)) *
        idele_norm k u rpow (&2 * (x) - &2)))`) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`] RSZT_HAAR_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "car" o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))measure_space`; `sb:((A->bool)->bool)`;
       `(\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\ ?z. z
       IN (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z)} then
       ((\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings k)
       (\e. norm(FST(u) e) pow 2)) * idele_norm k u rpow (&2 * (x) - &2))))
       (idele_part_at k {} (a)) else Cx(&0))`;
    `(\(q:A->bool) (j:int). if &0 <= j then (b1 q * cnj(b2 q) * Cx(&(ideal_norm
        (ring_of_integers (k:A ring)) q) rpow (--(x))) pow 2) pow (num_of_int
        j) else Cx(&0))`] S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "fp") (LABEL_TAC "ie")) o CONJUNCT2) THEN
  EXISTS_TAC `z:complex` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:A->bool`,`:A`] FAMILY_PRODUCTS_EQ) THEN
    EXISTS_TAC `\q:A->bool. (infsum (from 0) (\n. (\(q:A->bool) (j:int). if &0
        <= j then (b1 q * cnj(b2 q) * Cx(&(ideal_norm (ring_of_integers (k:A
        ring)) q) rpow (--(x))) pow 2) pow (num_of_int j) else Cx(&0)) q(&n)) +
        infsum (from 1) (\n. (\(q:A->bool) (j:int). if &0 <= j then (b1 q *
        cnj(b2 q) * Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x))) pow
        2) pow (num_of_int j) else Cx(&0)) q(--(&n))))` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "fp" ACCEPT_TAC] THEN
    X_GEN_TAC `q:A->bool` THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    CONV_TAC(BINOP_CONV(TRY_CONV BETA_CONV)) THEN
    USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))measure_space`; `\u:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
       (complex_embeddings (k:A ring)) (\e. norm(FST(u) e) pow 2))) * (if ?z. z
       IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0))
       * Cx(idele_norm k (u) rpow (&2 * (x) - &2)))`;
    `\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\
        ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
        ring_add (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d) z)} then
        ((\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool). xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
        (complex_embeddings k) (\e. norm(FST(u) e) pow 2)) * idele_norm k u
        rpow (&2 * (x) - &2)))) (idele_part_at k {} (a)) else Cx(&0))
        (idele_part_at k (sb) (a)) *
               cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                   {ring_0 k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation
                   (ring_of_integers k) P (SND(a)) = &0)} (\q. (\(q:A->bool)
                   (j:int). if &0 <= j then (b1 q * cnj(b2 q) * Cx(&(ideal_norm
                   (ring_of_integers k) q) rpow (--(x))) pow 2) pow (num_of_int
                   j) else Cx(&0)) q (finite_adele_valuation (ring_of_integers
                   k) q (SND(a))))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)` THEN
    USE_THEN "car" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    DISCH_TAC THEN CONV_TAC(BINOP_CONV(TRY_CONV BETA_CONV)) THEN
    MATCH_MP_TAC RSZT_AUI_FACTOR THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REMOVE_THEN "ie" SUBST1_TAC THEN
  REMOVE_THEN "npa" SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!z1 z2 z3:complex.
        ~(z3 = Cx(&0)) ==> z1 * z2 = inv z3 * (z3 * z1) * z2`) THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN UNDISCH_TAC `0 < n` THEN
  ARITH_TAC);;

(* ========================================================================= *)
(* The integral over the torus ideles: the factor in t on the congruence     *)
(* unit ideles of d3, the local facts of the Hecke series, and the           *)
(* integrability of the function of the infinite part for the s-part         *)
(* measure of sb.                                                            *)
(* ========================================================================= *)

let RSZT_BTI_ON_CD = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 U2 sb chis N1 a1 b1 chi1 ac1
    N2 a2 b2 chi2 ac2 f1 f2 (hs1:((A->bool)->num->complex))
        (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))
        (d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x
        (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc1 /\ cbd_level k sb U1 /\
        f1 IN cbd_class_space k s0 xc1 U1 sb chis ((N1,a1,b1),chi1,ac1) /\
        hecke_character k xc2 /\ cbd_level k sb U2 /\
        f2 IN cbd_class_space k s0 xc2 U2 sb chis ((N2,a2,b2),chi2,ac2) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k})) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs1 P 0 = Cx(&1) /\ hs1 P 1 = a1 P /\ (!n. hs1 P(n + 2)
            = a1 P * hs1 P(n + 1) - b1 P * hs1 P n)) /\
        (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f1) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d3 /\
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} SUBSET U2 /\ t IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)}
        ==> (cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))) =
            (\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool). cbd_whittaker k (f1) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2)))
            (idele_part_at k {} (t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df")
      (CONJUNCTS_THEN2 (LABEL_TAC "sbp") (CONJUNCTS_THEN2 (LABEL_TAC "r1")
      (CONJUNCTS_THEN2 (LABEL_TAC "cut") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "kd") ASSUME_TAC)))))))))))))) THEN
  REWRITE_TAC[] THEN
  MP_TAC(rszt_inst
   [("xc",`xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`);
       ("U",`U1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`); ("N",`N1:(A->bool)`);
    ("a",`a1:((A->bool)->complex)`); ("b",`b1:((A->bool)->complex)`);
        ("chi",`chi1:((A->real)->complex^2^2->complex)`);
    ("ac",`ac1:((((A->complex)->complex)^2^2->complex)->complex)`);
        ("f",`f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)`); ("hs",`hs1:((A->bool)->num->complex)`)]
    RSZT_CUTOFF_ON_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(rszt_inst
   [("xc",`xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`);
       ("U",`U2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`);
    ("tb",`((N2:(A->bool),a2:((A->bool)->complex),b2:((A->bool)->
        complex)),chi2:((A->real)->complex^2^2->complex),ac2:((((A->complex)->
        complex)^2^2->complex)->complex))`);
    ("f",`f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)`);
        ("d",`d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`)]
    RSZT_CD_WHITTAKER_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_NORM_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

let RSZT_B_LOCAL = prove
 (`!(k:A ring) (sb:((A->bool)->bool)) (a1:((A->bool)->complex))
     (b1:((A->bool)->complex)) (a2:((A->bool)->complex))
     (b2:((A->bool)->complex))
    (hs1:((A->bool)->num->complex)) (hs2:((A->bool)->num->complex)) x m.
        number_field k /\ &1 < x /\ (!P. (prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k})) /\ ~(P IN sb) ==> (?al be. norm al = &1 /\ norm
            be = &1 /\ a1 P = al + be /\ b1 P = al * be) /\ (?al be. norm al =
            &1 /\ norm be = &1 /\ a2 P = al + be /\ b2 P = al * be)) /\
            (!(hs1:num->complex) (hs2:num->complex) a1 b1 a2 b2 y. (?al be.
            norm al = &1 /\ norm be = &1 /\ a1 = al + be /\ b1 = al * be) /\
            (?al be. norm al = &1 /\ norm be = &1 /\ a2 = al + be /\ b2 = al *
            be) /\ hs1 0 = Cx(&1) /\ hs1 1 = a1 /\ (!n. hs1(n + 2) = a1 * hs1(n
            + 1) - b1 * hs1 n) /\ hs2 0 = Cx(&1) /\ hs2 1 = a2 /\ (!n. hs2(n +
            2) = a2 * hs2(n + 1) - b2 * hs2 n) /\ norm y <= &2 rpow (--(x)) ==>
            real_summable (from 0) (\n. norm(hs1 n * cnj(hs2 n) * y pow n)) /\
            real_infsum (from 0) (\n. norm(hs1 n * cnj(hs2 n) * y pow n)) <=
            inv(&1 - norm y) pow (m)) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs1 P 0 = Cx(&1) /\ hs1 P 1 = a1 P /\ (!n. hs1 P(n + 2)
            = a1 P * hs1 P(n + 1) - b1 P * hs1 P n)) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs2 P 0 = Cx(&1) /\ hs2 P 1 = a2 P /\ (!n. hs2 P(n + 2)
            = a2 P * hs2 P(n + 1) - b2 P * hs2 P n))
        ==> !q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\ ~(q
            IN sb)
                ==> (\(q:A->bool) (j:int). if &0 <= j then hs1 q (num_of_int j)
                    * cnj(hs2 q (num_of_int j)) * Cx(&(ideal_norm
                    (ring_of_integers k) q) rpow (--(x))) pow (num_of_int j)
                    else Cx(&0)) q(&0) = Cx(&1) /\ real_summable (from 0) (\n.
                    norm((\(q:A->bool) (j:int). if &0 <= j then hs1 q
                    (num_of_int j) * cnj(hs2 q (num_of_int j)) *
                    Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x))) pow
                    (num_of_int j) else Cx(&0)) q(&n))) /\ real_summable (from
                    1) (\n. norm((\(q:A->bool) (j:int). if &0 <= j then hs1 q
                    (num_of_int j) * cnj(hs2 q (num_of_int j)) *
                    Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x))) pow
                    (num_of_int j) else Cx(&0)) q(--(&n)))) /\
                    &0 <= (real_infsum (from 0) (\n. norm((\(q:A->bool)
                        (j:int). if &0 <= j then hs1 q (num_of_int j) * cnj(hs2
                        q (num_of_int j)) * Cx(&(ideal_norm (ring_of_integers
                        k) q) rpow (--(x))) pow (num_of_int j) else Cx(&0))
                        q(&n))) + real_infsum (from 1) (\n. norm((\(q:A->bool)
                        (j:int). if &0 <= j then hs1 q (num_of_int j) * cnj(hs2
                        q (num_of_int j)) * Cx(&(ideal_norm (ring_of_integers
                        k) q) rpow (--(x))) pow (num_of_int j) else Cx(&0))
                        q(--(&n))))) /\
                    (real_infsum (from 0) (\n. norm((\(q:A->bool) (j:int). if
                        &0 <= j then hs1 q (num_of_int j) * cnj(hs2 q
                        (num_of_int j)) * Cx(&(ideal_norm (ring_of_integers k)
                        q) rpow (--(x))) pow (num_of_int j) else Cx(&0))
                        q(&n))) + real_infsum (from 1) (\n. norm((\(q:A->bool)
                        (j:int). if &0 <= j then hs1 q (num_of_int j) * cnj(hs2
                        q (num_of_int j)) * Cx(&(ideal_norm (ring_of_integers
                        k) q) rpow (--(x))) pow (num_of_int j) else Cx(&0))
                        q(--(&n))))) <=
                    inv(&1 - inv(&(ideal_norm (ring_of_integers k) q) rpow x))
                        pow m /\
                    (infsum (from 0) (\n. (\(q:A->bool) (j:int). if &0 <= j
                        then hs1 q (num_of_int j) * cnj(hs2 q (num_of_int j)) *
                        Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x)))
                        pow (num_of_int j) else Cx(&0)) q(&n)) + infsum (from
                        1) (\n. (\(q:A->bool) (j:int). if &0 <= j then hs1 q
                        (num_of_int j) * cnj(hs2 q (num_of_int j)) *
                        Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x)))
                        pow (num_of_int j) else Cx(&0)) q(--(&n)))) =
                    (Cx(&1) - b1 q * cnj(b2 q) *
                              Cx(&(ideal_norm (ring_of_integers k) q) rpow
                            (--x)) pow 2) *
                    cbd_rs_factor (a1 q) (b1 q) (a2 q) (b2 q)
                                  (Cx(&(ideal_norm (ring_of_integers k) q) rpow
                            (--x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 (LABEL_TAC "hlb")
      (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2")))))) THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  USE_THEN "un" (MP_TAC o SPEC `q:A->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)]
  THEN
  USE_THEN "r1" (MP_TAC o SPEC `q:A->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))] THEN
  USE_THEN "r2" (MP_TAC o SPEC `q:A->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x:real`; `m:num`; `(hs1:((A->bool)->num->complex)) q`;
       `(hs2:((A->bool)->num->complex)) q`;
    `(a1:((A->bool)->complex)) q`; `(b1:((A->bool)->complex)) q`;
        `(a2:((A->bool)->complex)) q`; `(b2:((A->bool)->complex)) q`;
    `q:A->bool`; `(\(q:A->bool) (j:int). if &0 <= j then hs1 q (num_of_int j) *
        cnj(hs2 q (num_of_int j)) * Cx(&(ideal_norm (ring_of_integers (k:A
        ring)) q) rpow (--(x))) pow (num_of_int j) else Cx(&0)) q`]
        RSZT_PHB_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let RSZT_B_SPART_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 U2 sb chis N1 a1 b1 chi1 ac1
    N2 a2 b2 chi2 ac2 f1 f2 (hs1:((A->bool)->num->complex))
        (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))
        (d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space)
    n3.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc1 /\ cbd_level k sb U1 /\
        f1 IN cbd_class_space k s0 xc1 U1 sb chis ((N1,a1,b1),chi1,ac1) /\
        hecke_character k xc2 /\ cbd_level k sb U2 /\
        f2 IN cbd_class_space k s0 xc2 U2 sb chis ((N2,a2,b2),chi2,ac2) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k})) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs1 P 0 = Cx(&1) /\ hs1 P 1 = a1 P /\ (!n. hs1 P(n + 2)
            = a1 P * hs1 P(n + 1) - b1 P * hs1 P n)) /\
        (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f1) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d3 /\
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} SUBSET U2 /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
            (!h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex. (measure_integrable (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ (measure_integrable mi (\a. if a IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ measure_integral (s_part_measure k
            {} mi) h = Cx(&(n3)) * measure_integral (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0))) /\
        measure_integrable mi (\t:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool). (cbd_whittaker k (y1) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))
        ==> measure_integrable (s_part_measure k sb mi)
              (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                  bool)->bool). if a IN {u:((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool) | u IN
                  unit_ideles_outside k {} /\ ?z. z IN
                  (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                  ring_add (finite_adele_ring(ring_of_integers k))
                  (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                  (finite_adele_ring(ring_of_integers k)) (d3) z)} then
                  ((\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool). cbd_whittaker k (f1) ((ring_mat2 (t)
                  (ring_0(adele_ring k)) (ring_0(adele_ring k))
                  (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool))^2^2)) *
                  cnj(cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring
                  k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                  k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) -
                  &2)))) (idele_part_at k {} (a)) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df")
      (CONJUNCTS_THEN2 (LABEL_TAC "sbp") (CONJUNCTS_THEN2 (LABEL_TAC "r1")
      (CONJUNCTS_THEN2 (LABEL_TAC "cut") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "kd") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "np") ASSUME_TAC)))))))))))))))) THEN
  REMOVE_THEN "np" (MP_TAC o SPEC
      `(\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool). cbd_whittaker (k:A ring)
      (f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) * cnj(cbd_whittaker k
      (f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2)))`) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `(\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\ ?z. z
       IN (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d3) z)} then
       ((\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). cbd_whittaker k (f1:((((A->complex)->complex)#((A->bool)->(num->
       A->bool)#(num->A->bool)->bool))^2^2->complex)) ((ring_mat2 (t)
       (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)) * cnj(cbd_whittaker k
       (f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2)))) (idele_part_at k {}
       (a)) else Cx(&0)) =
    (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
        (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d3) z)} then (cbd_whittaker k
        (y1) ((ring_mat2 (a) (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2)
        ((ring_mat2 (a) (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm k (a) rpow ((x) -
        &2))) else Cx(&0))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
       `a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)` THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(rszt_inst [("t",`a:((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool)`)] RSZT_BTI_ON_CD) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURE_INTEGRABLE_ON_MEASURABLE_SET THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSZT_CD_MEASURABLE THEN
    ASM_REWRITE_TAC[]]);;

(* The integral over the torus ideles as the integral over the infinite      *)
(* ideles times the Euler product of the local Hecke series.                 *)

let RSZT_B_INTEGRAL = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 U2 sb chis N1 a1 b1 chi1 ac1
    N2 a2 b2 chi2 ac2 f1 f2 (hs1:((A->bool)->num->complex))
        (hs2:((A->bool)->num->complex))
        (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))
        (d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
    x (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))measure_space) n3.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc1 /\ cbd_level k sb U1 /\
        f1 IN cbd_class_space k s0 xc1 U1 sb chis ((N1,a1,b1),chi1,ac1) /\
        hecke_character k xc2 /\ cbd_level k sb U2 /\
        f2 IN cbd_class_space k s0 xc2 U2 sb chis ((N2,a2,b2),chi2,ac2) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k})) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs1 P 0 = Cx(&1) /\ hs1 P 1 = a1 P /\ (!n. hs1 P(n + 2)
            = a1 P * hs1 P(n + 1) - b1 P * hs1 P n)) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs2 P 0 = Cx(&1) /\ hs2 P 1 = a2 P /\ (!n. hs2 P(n + 2)
            = a2 P * hs2 P(n + 1) - b2 P * hs2 P n)) /\
        (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f1) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d3 /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P (d3) = &0) /\
            (!P. P IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P
            (d3)) /\
        {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} SUBSET U2 /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\ FINITE
            sb /\ (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ ~(P IN sb) ==> (?al be. norm al = &1 /\ norm be = &1 /\ a1
            P = al + be /\ b1 P = al * be) /\ (?al be. norm al = &1 /\ norm be
            = &1 /\ a2 P = al + be /\ b2 P = al * be)) /\ &1 < x /\ 0 < n3 /\
        (!h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool)->complex. (measure_integrable (s_part_measure k sb mi) (\a.
            if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ (measure_integrable mi (\a. if a IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ measure_integral (s_part_measure k
            {} mi) h = Cx(&(n3)) * measure_integral (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0))) /\
        measure_integrable mi (\t:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool). (cbd_whittaker k (y1) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))
        ==> ?z. ((\q. (Cx(&1) - b1 q * cnj(b2 q) *
                                Cx(&(ideal_norm (ring_of_integers k) q) rpow
                            (--x)) pow 2) *
                      cbd_rs_factor (a1 q) (b1 q) (a2 q) (b2 q)
                                    (Cx(&(ideal_norm (ring_of_integers k) q)
                            rpow (--x))))
                 family_products z) {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN sb)} /\
                measure_integral mi (\t:((A->complex)->complex)#((A->bool)->
                    (num->A->bool)#(num->A->bool)->bool). (cbd_whittaker k (y1)
                    ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
                    k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                    bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) *
                    cnj(cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring
                    k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                    k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow
                    ((x) - &2)))) =
                inv(Cx(&n3)) * measure_integral (s_part_measure k {} mi) (\t.
                    cbd_whittaker k (f1) ((ring_mat2 (t) (ring_0(adele_ring k))
                    (ring_0(adele_ring k)) (ring_1(adele_ring
                    k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2)
                    ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
                    k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                    bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))) *
                    Cx(idele_norm k t rpow ((x) - &2))) * z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df")
      (CONJUNCTS_THEN2 (LABEL_TAC "sbp") (CONJUNCTS_THEN2 (LABEL_TAC "r1")
      (CONJUNCTS_THEN2 (LABEL_TAC "r2") (CONJUNCTS_THEN2 (LABEL_TAC "cut")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dz")
      (CONJUNCTS_THEN2 (LABEL_TAC "dp") (CONJUNCTS_THEN2 (LABEL_TAC "kd")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "un") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "np") (LABEL_TAC "bi"))))))))))))))))))))))))
      THEN
  MP_TAC(SPEC `x:real` RSZT_HECKE_LOCAL_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `m:num` (LABEL_TAC "hlb"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`; `a1:((A->bool)->complex)`;
      `b1:((A->bool)->complex)`;
                 `a2:((A->bool)->complex)`; `b2:((A->bool)->complex)`;
                     `hs1:((A->bool)->num->complex)`;
                     `hs2:((A->bool)->num->complex)`;
                 `x:real`; `m:num`] RSZT_B_LOCAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "loc")] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`; `x:real`; `m:num`;
                 `(\(q:A->bool) (j:int). if &0 <= j then hs1 q (num_of_int j) *
                     cnj(hs2 q (num_of_int j)) * Cx(&(ideal_norm
                     (ring_of_integers (k:A ring)) q) rpow (--(x))) pow
                     (num_of_int j) else Cx(&0))`] RSZT_FAMILY_HYPS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fh1") (LABEL_TAC "fh2"))] THEN
  MP_TAC(rszt_inst [] RSZT_B_SPART_INTEGRABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REMOVE_THEN "np" (LABEL_TAC "npb" o last o CONJUNCTS o
    SPEC `(\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool). cbd_whittaker (k:A ring)
        (f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        (f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2)))`) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`] RSZT_HAAR_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "car" o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))measure_space`; `sb:((A->bool)->bool)`;
    `(\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\ ?z. z
        IN (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
        (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d3) z)} then
        ((\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool). cbd_whittaker k
        (f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        (f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2))))
        (idele_part_at k {} (a)) else Cx(&0))`; `(\(q:A->bool) (j:int). if &0
        <= j then hs1 q (num_of_int j) * cnj(hs2 q (num_of_int j)) *
        Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--(x))) pow
        (num_of_int j) else Cx(&0))`]
    S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "fp") (LABEL_TAC "ie")) o CONJUNCT2) THEN
  EXISTS_TAC `z:complex` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:A->bool`,`:A`] FAMILY_PRODUCTS_EQ) THEN
    EXISTS_TAC `\q:A->bool. (infsum (from 0) (\n. (\(q:A->bool) (j:int). if &0
        <= j then hs1 q (num_of_int j) * cnj(hs2 q (num_of_int j)) *
        Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--(x))) pow
        (num_of_int j) else Cx(&0)) q(&n)) + infsum (from 1) (\n. (\(q:A->bool)
        (j:int). if &0 <= j then hs1 q (num_of_int j) * cnj(hs2 q (num_of_int
        j)) * Cx(&(ideal_norm (ring_of_integers k) q) rpow (--(x))) pow
        (num_of_int j) else Cx(&0)) q(--(&n))))` THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "fp" ACCEPT_TAC] THEN
    X_GEN_TAC `q:A->bool` THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    CONV_TAC(BINOP_CONV(TRY_CONV BETA_CONV)) THEN
    USE_THEN "loc" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))measure_space`; `\t:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool). (cbd_whittaker (k:A ring) (y1) ((ring_mat2
       (t) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
       (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))`;
    `\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (\a:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool). if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool) | u IN unit_ideles_outside (k:A ring) {} /\
        ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
        ring_add (finite_adele_ring(ring_of_integers k))
        (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
        (finite_adele_ring(ring_of_integers k)) (d3) z)} then
        ((\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool). cbd_whittaker k
        (f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        (f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2))))
        (idele_part_at k {} (a)) else Cx(&0)) (idele_part_at k (sb) (a)) *
               cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P =
                   {ring_0 k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation
                   (ring_of_integers k) P (SND(a)) = &0)} (\q. (\(q:A->bool)
                   (j:int). if &0 <= j then hs1 q (num_of_int j) * cnj(hs2 q
                   (num_of_int j)) * Cx(&(ideal_norm (ring_of_integers k) q)
                   rpow (--(x))) pow (num_of_int j) else Cx(&0)) q
                   (finite_adele_valuation (ring_of_integers k) q (SND(a))))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)` THEN
    USE_THEN "car" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    DISCH_TAC THEN CONV_TAC(BINOP_CONV(TRY_CONV BETA_CONV)) THEN
    MP_TAC(rszt_inst [] RSZT_BTI_FACTOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REMOVE_THEN "ie" SUBST1_TAC THEN
  REMOVE_THEN "npb" SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!z1 z2 z3:complex.
        ~(z3 = Cx(&0)) ==> z1 * z2 = inv z3 * (z3 * z1) * z2`) THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN UNDISCH_TAC `0 < n3` THEN
  ARITH_TAC);;

(* ========================================================================= *)
(* The diagonal integrals over the infinite ideles: the factor in t of a     *)
(* diagonal pair is integrable over the ideles and is a function of the      *)
(* infinite part on the congruence unit ideles (at every point: the open     *)
(* subgroup of finite index, not an almost everywhere statement).            *)
(* ========================================================================= *)

let RSZT_DIAGF_OF_INTEGRABLE = prove
 (`!(k:A ring) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
     A->bool)->bool))measure_space)
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)) x.
        measure_integrable (s_part_measure k {} mi)
            (\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool). cbd_whittaker k (f) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (f) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2))) ==>
            measure_real_integrable (s_part_measure k {} mi) (\t.
            norm(cbd_whittaker k (f) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRABLE_CX_IFF] THEN
  SUBGOAL_THEN
   `(\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). Cx(norm(cbd_whittaker (k:A ring)
       ((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2))) pow 2 *
               idele_norm k t rpow (x - &2))) =
    (\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). cbd_whittaker k ((f:((((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2->complex))) ((ring_mat2 (t)
        (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        ((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_CNJ; CX_MUL; CX_POW];
    FIRST_ASSUM ACCEPT_TAC]);;

let RSZT_DIAGINT_MEMBER = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis tb f
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))measure_space) x.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ f IN cbd_class_space k
            s0 xc U sb chis tb /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) d /\ d IN
            (integral_finite_adeles(ring_of_integers k)) /\
        {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
            bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET U /\
        measure_integrable mi (\t:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool). (cbd_whittaker k (f) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (f) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))
        ==> measure_real_integrable (s_part_measure k {} mi) (\t.
            norm(cbd_whittaker k (f) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kd") (LABEL_TAC
      "bi")))))))))) THEN
  MATCH_MP_TAC RSZT_DIAGF_OF_INTEGRABLE THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))measure_space`;
       `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (cbd_whittaker (k:A ring)
        ((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        ((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))`;
    `(\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). cbd_whittaker (k:A ring)
        ((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        ((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2)))`]
        RSZT_CONG_TRANSFER) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)` THEN DISCH_TAC THEN
  MP_TAC(rszt_inst [] RSZT_CD_WHITTAKER_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_NORM_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

let RSZT_DIAGINT_CUTOFF = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis N a b chi ac f
     (hs:((A->bool)->num->complex))
    (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex)) (d3:(A->bool)->(num->A->bool)#(num->A->bool)->
        bool) (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space) x.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ f IN cbd_class_space k
            s0 xc U sb chis ((N,a,b),chi,ac) /\ (!P. (prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs P 0 = Cx(&1) /\ hs P 1 = a P /\ (!n. hs P(n + 2) = a
            P * hs P(n + 1) - b P * hs P n)) /\
        (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\ (!P. P IN sb ==> prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
            ring_unit (finite_adele_ring(ring_of_integers k)) d3 /\ d3 IN
            (integral_finite_adeles(ring_of_integers k)) /\
        measure_integrable mi (\t:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool). (cbd_whittaker k (y1) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (y1) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))
        ==> measure_real_integrable (s_part_measure k {} mi) (\t.
            norm(cbd_whittaker k (f) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df") (CONJUNCTS_THEN2 (LABEL_TAC
      "rec") (CONJUNCTS_THEN2 (LABEL_TAC "cut") (CONJUNCTS_THEN2 (LABEL_TAC
      "sbp") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bi"))))))))))))) THEN
  MATCH_MP_TAC RSZT_DIAGF_OF_INTEGRABLE THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))measure_space`;
       `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (cbd_whittaker (k:A ring)
        ((y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        ((y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))`;
    `(\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). cbd_whittaker (k:A ring)
        ((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k
        ((f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x) - &2)))`]
        RSZT_CONG_TRANSFER) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)` THEN DISCH_TAC THEN
  MP_TAC(rszt_inst [] RSZT_CUTOFF_ON_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_CD_NORM_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REFL_TAC);;

(* ========================================================================= *)
(* Small facts for the assembly: the bad set of a level, the Hecke           *)
(* sequences, the cut-off member is not 0 on the torus, the cancellation of  *)
(* the geometric factor, the central characters on the congruence units.     *)
(* ========================================================================= *)

let RSZT_LEVEL_FACTS = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (U:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->bool)).
        cbd_level k sb U ==> FINITE sb /\ (!P. P IN sb ==> prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN SIMP_TAC[]);;

let RSZT_HS_EXISTS = prove
 (`!(a:((A->bool)->complex)) (b:((A->bool)->complex)).
     ?hs:((A->bool)->num->complex). !P. hs P 0 = Cx(&1) /\ hs P 1 = a P /\ (!n.
     hs P(n + 2) = a P * hs P(n + 1) - b P * hs P n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
  MATCH_ACCEPT_TAC HECKE_RECURRENCE_EXISTS);;

let RSZT_FIN1_IN_CD = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
     (t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool)).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\
        ring_unit (adele_ring k) t /\ SND t =
            (ring_1(finite_adele_ring(ring_of_integers k)))
        ==> t IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ (idele_part_at k
            {} (t)) = t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s1")))) THEN
  SUBGOAL_THEN `(ring_1(finite_adele_ring(ring_of_integers (k:A ring)))) IN
      (integral_finite_adeles(ring_of_integers k)) /\
      (ring_0(finite_adele_ring(ring_of_integers k))) IN
      (integral_finite_adeles(ring_of_integers k))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_1; MATCH_MP_TAC IN_SUBRING_0] THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
         `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT; RING_UNIT_1;
                      RING_INV_1];
      EXISTS_TAC `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`
          THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_0; RING_1;
                   RING_UNIT_IN_CARRIER]];
    REWRITE_TAC[IDELE_PART_AT_EMPTY] THEN
    REMOVE_THEN "s1" (SUBST1_TAC o SYM) THEN REWRITE_TAC[PAIR]]);;

let RSZT_CUTOFF_NONZERO = prove
 (`!(k:A ring) alpha beta s0 xc U sb chis N a b chi ac f
     (hs:((A->bool)->num->complex))
    (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex)) (d3:(A->bool)->(num->A->bool)#(num->A->bool)->
        bool).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
            hecke_character k xc /\ cbd_level k sb U /\ f IN cbd_class_space k
            s0 xc U sb chis ((N,a,b),chi,ac) /\ (!P. (prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            (number_field_different (subfield_generated k {},k) I) SUBSET P ==>
            P IN sb) /\
        (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P
            IN sb) ==> hs P 0 = Cx(&1) /\ hs P 1 = a P /\ (!n. hs P(n + 2) = a
            P * hs P(n + 1) - b P * hs P n)) /\
        (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\ (!P. P IN sb ==> prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) d3 /\ (?t. ring_unit
            (adele_ring k) t /\ SND t =
            (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker
            k (f) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0)))
        ==> (?t. ring_unit (adele_ring k) t /\ ~(cbd_whittaker k (y1)
            ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df") (CONJUNCTS_THEN2 (LABEL_TAC
      "rec") (CONJUNCTS_THEN2 (LABEL_TAC "cut") (CONJUNCTS_THEN2 (LABEL_TAC
      "sbp") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nz"))))))))))) THEN
  REMOVE_THEN "nz" (X_CHOOSE_THEN
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "w0")))) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] RSZT_FIN1_IN_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "s1" (K ALL_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p0")) THEN
  EXISTS_TAC `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(rszt_inst [] RSZT_CUTOFF_ON_CD) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "p0" (K ALL_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "p0" SUBST1_TAC THEN USE_THEN "w0" ACCEPT_TAC);;

let RSZT_NORM_LT_1_NZ = prove
 (`!w. norm w < &1 ==> ~(Cx(&1) - w = Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN POP_ASSUM MP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC);;

let RSZT_W_NORM = prove
 (`!(k:A ring) x (z1:complex) (z2:complex) q.
        number_field k /\ prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0
            k}) /\ &1 < x /\
        norm z1 = &1 /\ norm z2 = &1
        ==> norm(z1 * cnj z2 * Cx(&(ideal_norm (ring_of_integers k) q) rpow
            (--x)) pow 2) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:A->bool`; `x:real`]
    NUMBER_FIELD_PRIME_NORM_RPOW_NEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; COMPLEX_NORM_POW;
                  COMPLEX_NORM_CX; REAL_MUL_LID; REAL_POW2_ABS] THEN
  MP_TAC(SPEC `&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--x)`
      RSZT_SQUARE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The geometric factor of the integral over the central ideles cancels the  *)
(* first factor of the local Hecke series.                                   *)

let RSZT_FACTOR_CANCEL = prove
 (`!(k:A ring) (sb:((A->bool)->bool)) (a1:((A->bool)->complex))
     (b1:((A->bool)->complex)) (a2:((A->bool)->complex))
     (b2:((A->bool)->complex)) x q
    (z:complex).
        number_field k /\ &1 < x /\ (!P. (prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 k})) /\ ~(P IN sb) ==> (?al be. norm al = &1 /\ norm
            be = &1 /\ a1 P = al + be /\ b1 P = al * be) /\ (?al be. norm al =
            &1 /\ norm be = &1 /\ a2 P = al + be /\ b2 P = al * be)) /\
        prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\ ~(q IN sb)
        ==> inv(Cx(&1) - b1 q * cnj(b2 q) *
                         Cx(&(ideal_norm (ring_of_integers k) q) rpow (--x))
                            pow 2) *
            ((Cx(&1) - b1 q * cnj(b2 q) *
                       Cx(&(ideal_norm (ring_of_integers k) q) rpow (--x)) pow
                           2) * z) = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN `norm((b1:((A->bool)->complex)) q) = &1 /\
      norm((b2:((A->bool)->complex)) q) = &1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "un" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:real`; `(b1:((A->bool)->complex)) q`;
      `(b2:((A->bool)->complex)) q`;
                 `q:A->bool`] RSZT_W_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RSZT_NORM_LT_1_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

(* The central characters of two members with nonzero Whittaker values on    *)
(* the torus are 1 on the congruence unit ideles with infinite part 1.       *)

let RSZT_TRIVC = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 U2 sb chis tb1 tb2 f1 f2
     (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc1 /\ cbd_level k sb U1 /\
        f1 IN cbd_class_space k s0 xc1 U1 sb chis tb1 /\
        hecke_character k xc2 /\ cbd_level k sb U2 /\
        f2 IN cbd_class_space k s0 xc2 U2 sb chis tb2 /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET U1 /\
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET U2 /\
        (?t. ring_unit (adele_ring k) t /\ ~(cbd_whittaker k (f1) ((ring_mat2
            (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))) /\ (?t. ring_unit
            (adele_ring k) t /\ ~(cbd_whittaker k (f2) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) = Cx(&0)))
        ==> (!w. w IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> xc1 w = Cx(&1) /\ xc2 w =
            Cx(&1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "k1") (CONJUNCTS_THEN2 (LABEL_TAC "k2") (CONJUNCTS_THEN2
      (LABEL_TAC "n1") (LABEL_TAC "n2"))))))))))))) THEN
  X_GEN_TAC `w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fw")) THEN
  CONJ_TAC THENL
   [MP_TAC(rszt_inst
     [("xc",`xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`);
         ("U",`U1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
         A->bool)->bool))^2^2->bool)`);
         ("tb",`tb1:(((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#((((A->complex)->complex)^2^2->
         complex)->complex))`);
      ("f",`f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)`);
          ("u",`w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`)] RSZT_CHARACTER_TRIVIAL) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(rszt_inst
     [("xc",`xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`);
         ("U",`U2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
         A->bool)->bool))^2^2->bool)`);
         ("tb",`tb2:(((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#((((A->complex)->complex)^2^2->
         complex)->complex))`);
      ("f",`f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)`);
          ("u",`w:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)`)] RSZT_CHARACTER_TRIVIAL) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* From the three integrable products to the integrable factors: the         *)
(* factors in t of the three pairs, and the factor in u of the mixed pair.   *)
(* ========================================================================= *)

let RSZT_FACTORS_INTEGRABLE = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 sb Ub chis tbu
     (y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)) (f2:((((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))^2^2->complex))
    (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
        (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space) c x.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
        hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
        cbd_level k sb Ub /\
        y1 IN cbd_class_space k s0 xc1 Ub sb chis tbu /\
        (?t. ring_unit (adele_ring k) t /\ ~(cbd_whittaker k (y1) ((ring_mat2
            (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))) /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) d /\ haar_measure
            (unit_group(adele_ring k)) (idele_topology k) mi /\
        measure_integrable (prod_measure mi mi)
          (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)). (xc1 u * cnj(xc1 u) * Cx(exp(--(c)
              * sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if
              ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
              ring_add (finite_adele_ring(ring_of_integers k))
              (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
              (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
              Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
              (cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
              (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2)) * cnj(cbd_whittaker k (y1) ((ring_mat2 (t)
              (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))) /\
        measure_integrable (prod_measure mi mi)
          (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)). (xc2 u * cnj(xc2 u) * Cx(exp(--(c)
              * sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if
              ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
              ring_add (finite_adele_ring(ring_of_integers k))
              (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
              (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
              Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
              (cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
              (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
              (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))) /\
        measure_integrable (prod_measure mi mi)
          (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)). (xc1 u * cnj(xc2 u) * Cx(exp(--(c)
              * sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if
              ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
              ring_add (finite_adele_ring(ring_of_integers k))
              (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
              (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
              Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
              (cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
              (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
              (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))
        ==> measure_integrable mi
            (\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool). (cbd_whittaker k (y1) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) * cnj(cbd_whittaker k (y1) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))) /\
            measure_integrable mi (\t:((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool). (cbd_whittaker k (f2)
                ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker
                k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
                (ring_0(adele_ring k)) (ring_1(adele_ring
                k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) -
                &2)))) /\
            measure_integrable mi (\t:((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool). (cbd_whittaker k (y1)
                ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
                (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker
                k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
                (ring_0(adele_ring k)) (ring_1(adele_ring
                k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) -
                &2)))) /\
            measure_integrable mi (\u:((A->complex)->complex)#((A->bool)->
                (num->A->bool)#(num->A->bool)->bool). (xc1 u * cnj(xc2 u) *
                Cx(exp(--(c) * sum (complex_embeddings k) (\e. norm(FST(u) e)
                pow 2))) * (if ?z. z IN
                (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
                Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nzy")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "i11") (CONJUNCTS_THEN2 (LABEL_TAC "i22") (LABEL_TAC
      "i12")))))))))))))) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))measure_space`;
         `xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`;
         `xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`; `c:real`;
         `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `x:real`; `\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool). (cbd_whittaker (k:A ring)
          ((y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) * cnj(cbd_whittaker k
          ((y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))`]
      RSZT_SECTION_RIGHT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))measure_space`;
         `xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`;
         `xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`; `c:real`;
         `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `x:real`; `\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool). (cbd_whittaker (k:A ring)
          ((f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) * cnj(cbd_whittaker k
          ((f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))`]
      RSZT_SECTION_RIGHT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))measure_space`;
         `xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`;
         `xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`; `c:real`;
         `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `x:real`; `\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool). (cbd_whittaker (k:A ring)
          ((y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) * cnj(cbd_whittaker k
          ((f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))`]
      RSZT_SECTION_RIGHT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RSZT_AUI_PAIR_INTEGRABLE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(rszt_inst
     [("xc",`xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex)`);
         ("U",`Ub:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
         A->bool)->bool))^2^2->bool)`);
         ("tb",`tbu:(((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
         ((A->real)->complex^2^2->complex)#((((A->complex)->complex)^2^2->
         complex)->complex))`);
      ("y",`y1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex)`);
      ("wa",`\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool). ((xc1:(((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool)->complex)) u *
          cnj((xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool)->complex)) u) * Cx(exp(--(c) * sum
          (complex_embeddings (k:A ring)) (\e. norm(FST(u) e) pow 2))) * (if
          ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
          ring_add (finite_adele_ring(ring_of_integers k))
          (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
          (finite_adele_ring(ring_of_integers k))
          (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z) then Cx(&1)
          else Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2)))`)]
      RSZT_SECTION_LEFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The statement at one real point x, with the indices n(d) and n(d3) of the *)
(* congruence unit ideles fixed before x.                                    *)
(* ========================================================================= *)

let RSZT_FIXED_X = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 sb Ub V1 V2 N1 a1 b1 ac1 N2 a2 b2 ac2
    f1 f2 y1 d3 d mi c n n3 x.
        number_field k /\ real_infinite_places k = {} /\
            is_slab_fundamental_domain k alpha beta s0 /\ hecke_character k xc1
            /\ has_modulus k xc1 (&1) /\ hecke_character k xc2 /\ has_modulus k
            xc2 (&1) /\ (!P. (prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})) /\ (number_field_different (subfield_generated k {},k)
            I) SUBSET P ==> P IN sb) /\ (!P. (prime_ideal (ring_of_integers k)
            P /\ ~(P = {ring_0 k})) /\ ~(P IN sb) ==> (?al be. norm al = &1 /\
            norm be = &1 /\ a1 P = al + be /\ b1 P = al * be) /\ (?al be. norm
            al = &1 /\ norm be = &1 /\ a2 P = al + be /\ b2 P = al * be)) /\
            (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
            ~(P IN sb) ==> b1 P = Cx(&(ideal_norm (ring_of_integers k) P)) *
            xc1(uniformizer_idele k P) /\ b2 P = Cx(&(ideal_norm
            (ring_of_integers k) P)) * xc2(uniformizer_idele k P)) /\ cbd_level
            k sb Ub /\ cbd_level k sb V1 /\ cbd_level k sb V2 /\ Ub SUBSET V1
            /\ Ub SUBSET V2 /\ f1 IN cbd_class_space k s0 xc1 V1 sb (cbd_ktypes
            k) ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\ f2 IN cbd_class_space
            k s0 xc2 V2 sb (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k
            (&0),ac2) /\ y1 IN cbd_class_space k s0 xc1 Ub sb (cbd_ktypes k)
            ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) d3 /\ (!P. prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0 <=
            finite_adele_valuation (ring_of_integers k) P d3) /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P d3 = &0) /\
            (!P. P IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P
            (d3)) /\ {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y
            IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j.
            1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} SUBSET V2 /\
            (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2) t. gx IN
            group_carrier(general_linear_group(adele_ring k)) /\ (!P. P IN sb
            ==> local_at k P (gx) = group_id(general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
            ring_unit (adele_ring k) t ==> cbd_whittaker k (y1)
            ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (t)
            (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) = if ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==> SND
            t P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z) P then
            cbd_whittaker k (f1) ((ring_matrix_mul (adele_ring k) (gx)
            ((ring_mat2 (idele_part_at k ({q | prime_ideal (ring_of_integers k)
            q /\ ~(q = {ring_0 k})} DIFF sb) t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) else Cx(&0)) /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) d /\ (!P. prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0 <=
            finite_adele_valuation (ring_of_integers k) P d) /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P d = &0) /\
            (!P. P IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P
            (d)) /\ {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y
            IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j.
            1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET Ub /\ (?t.
            ring_unit (adele_ring k) t /\ SND t =
            (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker
            k (f1) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
            k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
            (num->A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))) /\ (?t.
            ring_unit (adele_ring k) t /\ SND t =
            (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker
            k (f2) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
            k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
            (num->A->bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))) /\
            haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        0 < n /\ (!h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool)->complex. (measure_integrable (s_part_measure k sb
            mi) (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ (measure_integrable mi (\a. if a IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ measure_integral (s_part_measure k
            {} mi) h = Cx(&(n)) * measure_integral (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0))) /\ 0 < n3 /\
            (!h:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool)->complex. (measure_integrable (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ (measure_integrable mi (\a. if a IN
            {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ measure_integral (s_part_measure k
            {} mi) h = Cx(&(n3)) * measure_integral (s_part_measure k sb mi)
            (\a. if a IN {u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool) | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d3) z)} then h
            (idele_part_at k {} (a)) else Cx(&0))) /\ &1 < x /\
        measure_integrable (prod_measure mi mi)
          (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)). (xc1 u * cnj(xc1 u) * Cx(exp(--(c)
              * sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if
              ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
              ring_add (finite_adele_ring(ring_of_integers k))
              (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
              (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
              Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
              (cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
              (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2)) * cnj(cbd_whittaker k (y1) ((ring_mat2 (t)
              (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))) /\
        measure_integrable (prod_measure mi mi)
          (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)). (xc2 u * cnj(xc2 u) * Cx(exp(--(c)
              * sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if
              ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
              ring_add (finite_adele_ring(ring_of_integers k))
              (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
              (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
              Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
              (cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
              (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
              (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))) /\
        measure_integrable (prod_measure mi mi)
          (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
              bool)#(num->A->bool)->bool)). (xc1 u * cnj(xc2 u) * Cx(exp(--(c)
              * sum (complex_embeddings k) (\e. norm(FST(u) e) pow 2))) * (if
              ?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
              ring_add (finite_adele_ring(ring_of_integers k))
              (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
              (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else
              Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
              (cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
              (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
              (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
              k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2))))
        ==> measure_real_integrable (s_part_measure k {} mi) (\t.
            norm(cbd_whittaker k (f1) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2)) /\
            measure_real_integrable (s_part_measure k {} mi) (\t.
            norm(cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
            (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2)) /\
            ?z. ((\P. cbd_rs_factor (a1 P) (b1 P) (a2 P) (b2 P)
                (Cx(&(ideal_norm (ring_of_integers k) P) rpow (--(x)))))
                family_products z) {P | prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k}) /\ ~(P IN sb)} /\
                measure_integral (prod_measure mi mi)
                  (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                      (num->A->bool)->bool),t:((A->complex)->complex)#((A->
                      bool)->(num->A->bool)#(num->A->bool)->bool)). (xc1 u *
                      cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings k)
                      (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
                      (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                      ring_add (finite_adele_ring(ring_of_integers k))
                      (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                      (finite_adele_ring(ring_of_integers k)) (d) z) then
                      Cx(&1) else Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x)
                      - &2))) * (cbd_whittaker k (y1) ((ring_mat2 (t)
                      (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) *
                      cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
                      (ring_0(adele_ring k)) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                      bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))) *
                      Cx(idele_norm k (t) rpow ((x) - &2)))) =
                Cx(inv(&n * &n3)) * measure_integral (s_part_measure k {} mi)
                    (\t. cbd_whittaker k (f1) ((ring_mat2 (t)
                    (ring_0(adele_ring k)) (ring_0(adele_ring k))
                    (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                    bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) *
                    cnj(cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring
                    k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                    k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                    (num->A->bool)->bool))^2^2))) * Cx(idele_norm k t rpow ((x)
                    - &2))) *
                measure_integral (s_part_measure k {} mi) (\u. xc1 u * cnj(xc2
                    u) * Cx(exp(--(c) * sum (complex_embeddings k) (\e.
                    norm(FST(u) e) pow 2)) * idele_norm k u rpow (&2 * (x) -
                    &2))) * z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "df") (CONJUNCTS_THEN2 (LABEL_TAC "un")
      (CONJUNCTS_THEN2 (LABEL_TAC "bb") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "s2") (CONJUNCTS_THEN2
      ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dn3")
      (CONJUNCTS_THEN2 (LABEL_TAC "dz3") (CONJUNCTS_THEN2 (LABEL_TAC "dp3")
      (CONJUNCTS_THEN2 (LABEL_TAC "kd3") (CONJUNCTS_THEN2 (LABEL_TAC "cut")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dn")
      (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
      (CONJUNCTS_THEN2 (LABEL_TAC "kd") (CONJUNCTS_THEN2 (LABEL_TAC "nz1")
      (CONJUNCTS_THEN2 (LABEL_TAC "nz2") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "np")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "np3")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "i11")
      (CONJUNCTS_THEN2 (LABEL_TAC "i22") (LABEL_TAC
      "i12"))))))))))))))))))))))))))))))))))))))))
  THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `Ub:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool)`] RSZT_LEVEL_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sbp"))] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSZT_INTD_INTEGRAL)
      THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSZT_INTD_INTEGRAL)
      THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `{y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup (k:A ring) /\ y IN
      adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\
      i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
      integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
      (finite_adele_ring(ring_of_integers k)) (if i = j then
      (ring_1(finite_adele_ring(ring_of_integers k))) else
      (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
      (finite_adele_ring(ring_of_integers k))
      (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z)} SUBSET
      (V1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool)) /\ {y:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y
      IN adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i
      /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
      integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
      (finite_adele_ring(ring_of_integers k)) (if i = j then
      (ring_1(finite_adele_ring(ring_of_integers k))) else
      (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
      (finite_adele_ring(ring_of_integers k))
      (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z)} SUBSET
      (V2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC
       `Ub:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a1:((A->bool)->complex)`; `b1:((A->bool)->complex)`]
      RSZT_HS_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `hs1:((A->bool)->num->complex)` (LABEL_TAC "q1"))
      THEN
  MP_TAC(ISPECL [`a2:((A->bool)->complex)`; `b2:((A->bool)->complex)`]
      RSZT_HS_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `hs2:((A->bool)->num->complex)` (LABEL_TAC "q2"))
      THEN
  SUBGOAL_THEN
   `(!P. (prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})) /\
       ~(P IN sb)
         ==> (hs1:((A->bool)->num->complex)) P 0 = Cx(&1) /\
             (hs1:((A->bool)->num->complex)) P 1 = (a1:((A->bool)->complex)) P
             /\ (!n. (hs1:((A->bool)->num->complex)) P(n + 2) =
             (a1:((A->bool)->complex)) P * (hs1:((A->bool)->num->complex)) P(n
             + 1) - (b1:((A->bool)->complex)) P *
             (hs1:((A->bool)->num->complex)) P n)) /\
    (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P IN
        sb)
         ==> (hs2:((A->bool)->num->complex)) P 0 = Cx(&1) /\
             (hs2:((A->bool)->num->complex)) P 1 = (a2:((A->bool)->complex)) P
             /\ (!n. (hs2:((A->bool)->num->complex)) P(n + 2) =
             (a2:((A->bool)->complex)) P * (hs2:((A->bool)->num->complex)) P(n
             + 1) - (b2:((A->bool)->complex)) P *
             (hs2:((A->bool)->num->complex)) P n))`
  (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THENL
     [USE_THEN "q1" (ACCEPT_TAC o SPEC `P:A->bool`);
      USE_THEN "q2" (ACCEPT_TAC o SPEC `P:A->bool`)];
    ALL_TAC] THEN
  REMOVE_THEN "q1" (K ALL_TAC) THEN REMOVE_THEN "q2" (K ALL_TAC) THEN
  SUBGOAL_THEN `(?t. ring_unit (adele_ring (k:A ring)) t /\ ~(cbd_whittaker k
      ((f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex))) ((ring_mat2 (t) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) = Cx(&0))) /\ (?t. ring_unit (adele_ring k) t /\
      ~(cbd_whittaker k ((f2:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2->complex))) ((ring_mat2 (t)
      (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) = Cx(&0)))`
  (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "w2")) THENL
   [CONJ_TAC THENL
     [USE_THEN "nz1" (X_CHOOSE_THEN
         `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool)` STRIP_ASSUME_TAC);
      USE_THEN "nz2" (X_CHOOSE_THEN
          `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool)` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(rszt_inst
   [("xc",`xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`);
       ("U",`V1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`); ("chis",`cbd_ktypes (k:A ring)`);
    ("N",`N1:(A->bool)`); ("a",`a1:((A->bool)->complex)`);
        ("b",`b1:((A->bool)->complex)`);
    ("chi",`cbd_weight_type (k:A ring) (&0)`);
        ("ac",`ac1:((((A->complex)->complex)^2^2->complex)->complex)`);
        ("f",`f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)`);
    ("hs",`hs1:((A->bool)->num->complex)`)] RSZT_CUTOFF_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "wy")] THEN
  MP_TAC(rszt_inst
   [("U1",`V1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`);
       ("U2",`V2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`); ("chis",`cbd_ktypes (k:A ring)`);
    ("tb1",`((N1:(A->bool),a1:((A->bool)->complex),b1:((A->bool)->
        complex)),cbd_weight_type (k:A ring)
        (&0),ac1:((((A->complex)->complex)^2^2->complex)->complex))`);
        ("tb2",`((N2:(A->bool),a2:((A->bool)->complex),b2:((A->bool)->
        complex)),cbd_weight_type (k:A ring)
        (&0),ac2:((((A->complex)->complex)^2^2->complex)->complex))`)]
        RSZT_TRIVC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tr")] THEN
  MP_TAC(rszt_inst [("chis",`cbd_ktypes (k:A ring)`);
      ("tbu",`((N1:(A->bool),a1:((A->bool)->complex),b1:((A->bool)->
      complex)),cbd_weight_type (k:A ring)
      (&0),ac1:((((A->complex)->complex)^2^2->complex)->complex))`)]
    RSZT_FACTORS_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b11") (CONJUNCTS_THEN2
     (LABEL_TAC "b22") (CONJUNCTS_THEN2 (LABEL_TAC "b12")
       (LABEL_TAC "a12"))))] THEN
  MP_TAC(rszt_inst
   [("xc",`xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`);
       ("U",`V1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`); ("chis",`cbd_ktypes (k:A ring)`);
    ("N",`N1:(A->bool)`); ("a",`a1:((A->bool)->complex)`);
        ("b",`b1:((A->bool)->complex)`);
    ("chi",`cbd_weight_type (k:A ring) (&0)`);
        ("ac",`ac1:((((A->complex)->complex)^2^2->complex)->complex)`);
        ("f",`f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)`);
    ("hs",`hs1:((A->bool)->num->complex)`)] RSZT_DIAGINT_CUTOFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(rszt_inst
   [("xc",`xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`);
       ("U",`V2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`); ("chis",`cbd_ktypes (k:A ring)`);
    ("tb",`((N2:(A->bool),a2:((A->bool)->complex),b2:((A->bool)->
        complex)),cbd_weight_type (k:A ring)
        (&0),ac2:((((A->complex)->complex)^2^2->complex)->complex))`);
        ("f",`f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)`);
        ("d",`d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`)]
    RSZT_DIAGINT_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))measure_space`; `sb:((A->bool)->bool)`;
       `xc1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`;
       `xc2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool)->complex)`;
    `a1:((A->bool)->complex)`; `b1:((A->bool)->complex)`;
        `a2:((A->bool)->complex)`; `b2:((A->bool)->complex)`; `c:real`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `x:real`; `n:num`] RSZT_A_INTEGRAL) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "np3" (K ALL_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `zA:complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fpA") (LABEL_TAC "eqA")))] THEN
  MP_TAC(rszt_inst
   [("U1",`V1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`);
       ("U2",`V2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->bool)`); ("chis",`cbd_ktypes (k:A ring)`);
    ("chi1",`cbd_weight_type (k:A ring) (&0)`); ("chi2",`cbd_weight_type (k:A
        ring) (&0)`)] RSZT_B_INTEGRAL) THEN
  ANTS_TAC THENL
   [REMOVE_THEN "np" (K ALL_TAC) THEN REMOVE_THEN "eqA" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `zB:complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "fpB") (LABEL_TAC "eqB")))] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  EXISTS_TAC `(zA:complex) * zB` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:A->bool`,`:A`] FAMILY_PRODUCTS_EQ) THEN
    EXISTS_TAC `\q:A->bool. (\q:A->bool. inv(Cx(&1) - b1 q * cnj(b2 q) *
        Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--x)) pow 2)) q
        * (\q:A->bool. (Cx(&1) - b1 q * cnj(b2 q) * Cx(&(ideal_norm
        (ring_of_integers k) q) rpow (--x)) pow 2) * cbd_rs_factor (a1 q) (b1
        q) (a2 q) (b2 q) (Cx(&(ideal_norm (ring_of_integers k) q) rpow (--x))))
        q` THEN CONJ_TAC THENL
     [X_GEN_TAC `q:A->bool` THEN
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `sb:((A->bool)->bool)`; `a1:((A->bool)->complex)`;
           `b1:((A->bool)->complex)`; `a2:((A->bool)->complex)`;
        `b2:((A->bool)->complex)`; `x:real`; `q:A->bool`;
        `cbd_rs_factor ((a1:((A->bool)->complex)) q) ((b1:((A->bool)->complex))
            q) ((a2:((A->bool)->complex)) q)
                       ((b2:((A->bool)->complex)) q) (Cx(&(ideal_norm
                           (ring_of_integers (k:A ring)) q) rpow (--x)))`]
        RSZT_FACTOR_CANCEL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      MP_TAC(ISPECL
       [`{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
           /\ ~(P IN sb)}`; `(\q:A->bool. inv(Cx(&1) - b1 q * cnj(b2 q) *
           Cx(&(ideal_norm (ring_of_integers (k:A ring)) q) rpow (--x)) pow
           2))`; `(\q:A->bool. (Cx(&1) - b1 q * cnj(b2 q) * Cx(&(ideal_norm
           (ring_of_integers (k:A ring)) q) rpow (--x)) pow 2) * cbd_rs_factor
           (a1 q) (b1 q) (a2 q) (b2 q) (Cx(&(ideal_norm (ring_of_integers k) q)
           rpow (--x))))`; `zA:complex`; `zB:complex`]
        FAMILY_PRODUCTS_MUL) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "fpA" ACCEPT_TAC; USE_THEN "fpB" ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))measure_space`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))measure_space`;
       `\u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool). (xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings (k:A
       ring)) (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
       (integral_finite_adeles(ring_of_integers k)) /\ SND(u) = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1) else Cx(&0))
       * Cx(idele_norm k (u) rpow (&2 * (x) - &2)))`;
    `\t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool). (cbd_whittaker (k:A ring) (y1) ((ring_mat2 (t)
        (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
        (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) * Cx(idele_norm k (t) rpow ((x) - &2)))`]
        PROD_MEASURE_INTEGRAL_COMPLEX_MUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "i12" ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "eqA" SUBST1_TAC THEN REMOVE_THEN "eqB" SUBST1_TAC THEN
  REWRITE_TAC[CX_INV; CX_MUL; COMPLEX_INV_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* The theorem (the second half of the analytic block of RS_ZETA_EULER).     *)
(* ========================================================================= *)

let RS_ZETA_TORUS_INTEGRALS = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 sb Ub V1 V2 N1 a1 b1 ac1 N2 a2 b2 ac2
  f1 f2 y1 d3 d mi c.
   number_field k /\ real_infinite_places k = {} /\ is_slab_fundamental_domain
       k alpha beta s0 /\
   hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
   hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
   (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
       (number_field_different (subfield_generated k {},k) I) SUBSET P ==> P IN
       sb) /\
   (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P IN sb)
       ==> (?al be. norm al = &1 /\ norm be = &1 /\ a1 P = al + be /\ b1 P = al
       * be) /\ (?al be. norm al = &1 /\ norm be = &1 /\ a2 P = al + be /\ b2 P
       = al * be)) /\
   (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P IN sb)
        ==> b1 P = Cx(&(ideal_norm (ring_of_integers k) P)) *
            xc1(uniformizer_idele k P) /\
            b2 P = Cx(&(ideal_norm (ring_of_integers k) P)) *
                xc2(uniformizer_idele k P)) /\
   cbd_level k sb Ub /\ cbd_level k sb V1 /\ cbd_level k sb V2 /\
   Ub SUBSET V1 /\ Ub SUBSET V2 /\
   f1 IN cbd_class_space k s0 xc1 V1 sb (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
   f2 IN cbd_class_space k s0 xc2 V2 sb (cbd_ktypes k)
       ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\
   y1 IN cbd_class_space k s0 xc1 Ub sb (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
   ring_unit (finite_adele_ring(ring_of_integers k)) d3 /\ (!P. prime_ideal
       (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0 <=
       finite_adele_valuation (ring_of_integers k) P d3) /\ (!P. prime_ideal
       (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb) ==>
       finite_adele_valuation (ring_of_integers k) P d3 = &0) /\ (!P. P IN sb
       ==> &0 < finite_adele_valuation (ring_of_integers k) P (d3)) /\
       {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN adelic_level_zero
       k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\ i <= 2 /\ 1 <= j
       /\ j <= 2 ==> ?z. z IN integral_finite_adeles(ring_of_integers k) /\
       SND(y$i$j) = ring_add (finite_adele_ring(ring_of_integers k)) (if i = j
       then (ring_1(finite_adele_ring(ring_of_integers k))) else
       (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d3) z)} SUBSET V2 /\
   (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) t. gx IN group_carrier(general_linear_group(adele_ring k))
       /\ (!P. P IN sb ==> local_at k P (gx) = group_id(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
       ring_unit (adele_ring k) t ==> cbd_whittaker k (y1) ((ring_matrix_mul
       (adele_ring k) (gx) ((ring_mat2 (t) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)))) = if ?z. z IN (integral_finite_adeles(ring_of_integers
       k)) /\ !P. P IN sb ==> SND t P = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d3) z) P then cbd_whittaker k
       (f1) ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (idele_part_at k
       ({q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})} DIFF sb)
       t) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)))) else Cx(&0)) /\
   ring_unit (finite_adele_ring(ring_of_integers k)) d /\ (!P. prime_ideal
       (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0 <=
       finite_adele_valuation (ring_of_integers k) P d) /\ (!P. prime_ideal
       (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb) ==>
       finite_adele_valuation (ring_of_integers k) P d = &0) /\ (!P. P IN sb
       ==> &0 < finite_adele_valuation (ring_of_integers k) P (d)) /\
       {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN adelic_level_zero
       k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\ i <= 2 /\ 1 <= j
       /\ j <= 2 ==> ?z. z IN integral_finite_adeles(ring_of_integers k) /\
       SND(y$i$j) = ring_add (finite_adele_ring(ring_of_integers k)) (if i = j
       then (ring_1(finite_adele_ring(ring_of_integers k))) else
       (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET Ub /\
   (?t. ring_unit (adele_ring k) t /\ SND t =
       (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker k
       (f1) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))) /\ (?t. ring_unit
       (adele_ring k) t /\ SND t = (ring_1(finite_adele_ring(ring_of_integers
       k))) /\ ~(cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)) = Cx(&0))) /\
   haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\ &0 < c
   ==> ?rho. &0 < rho /\
        !x. &1 < x /\ x <= &2 /\
            measure_integrable (prod_measure mi mi)
              (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                  bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
                  bool)#(num->A->bool)->bool)). (xc1 u * cnj(xc1 u) *
                  Cx(exp(--(c) * sum (complex_embeddings k) (\e. norm(FST(u) e)
                  pow 2))) * (if ?z. z IN
                  (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                  ring_add (finite_adele_ring(ring_of_integers k))
                  (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                  (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1)
                  else Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
                  (cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
                  (ring_0(adele_ring k)) (ring_1(adele_ring
                  k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker k (y1)
                  ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
                  (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm
                  k (t) rpow ((x) - &2)))) /\
            measure_integrable (prod_measure mi mi)
              (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                  bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
                  bool)#(num->A->bool)->bool)). (xc2 u * cnj(xc2 u) *
                  Cx(exp(--(c) * sum (complex_embeddings k) (\e. norm(FST(u) e)
                  pow 2))) * (if ?z. z IN
                  (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                  ring_add (finite_adele_ring(ring_of_integers k))
                  (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                  (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1)
                  else Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
                  (cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
                  (ring_0(adele_ring k)) (ring_1(adele_ring
                  k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2)
                  ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
                  (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm
                  k (t) rpow ((x) - &2)))) /\
            measure_integrable (prod_measure mi mi)
              (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                  bool)->bool),t:((A->complex)->complex)#((A->bool)->(num->A->
                  bool)#(num->A->bool)->bool)). (xc1 u * cnj(xc2 u) *
                  Cx(exp(--(c) * sum (complex_embeddings k) (\e. norm(FST(u) e)
                  pow 2))) * (if ?z. z IN
                  (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                  ring_add (finite_adele_ring(ring_of_integers k))
                  (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                  (finite_adele_ring(ring_of_integers k)) (d) z) then Cx(&1)
                  else Cx(&0)) * Cx(idele_norm k (u) rpow (&2 * (x) - &2))) *
                  (cbd_whittaker k (y1) ((ring_mat2 (t) (ring_0(adele_ring k))
                  (ring_0(adele_ring k)) (ring_1(adele_ring
                  k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker k (f2)
                  ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
                  (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm
                  k (t) rpow ((x) - &2))))
            ==> measure_real_integrable (s_part_measure k {} mi) (\t.
                norm(cbd_whittaker k (f1) ((ring_mat2 (t) (ring_0(adele_ring
                k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2))
                /\ measure_real_integrable (s_part_measure k {} mi) (\t.
                norm(cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring
                k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2))
                /\
                ?z. ((\P. cbd_rs_factor (a1 P) (b1 P) (a2 P) (b2 P)
                    (Cx(&(ideal_norm (ring_of_integers k) P) rpow (--(x)))))
                    family_products z) {P | prime_ideal (ring_of_integers k) P
                    /\ ~(P = {ring_0 k}) /\ ~(P IN sb)} /\
                    measure_integral (prod_measure mi mi)
                      (\(u:((A->complex)->complex)#((A->bool)->(num->A->bool)#
                          (num->A->bool)->bool),t:((A->complex)->complex)#((A->
                          bool)->(num->A->bool)#(num->A->bool)->bool)). (xc1 u
                          * cnj(xc2 u) * Cx(exp(--(c) * sum (complex_embeddings
                          k) (\e. norm(FST(u) e) pow 2))) * (if ?z. z IN
                          (integral_finite_adeles(ring_of_integers k)) /\
                          SND(u) = ring_add (finite_adele_ring(ring_of_integers
                          k)) (ring_1(finite_adele_ring(ring_of_integers k)))
                          (ring_mul (finite_adele_ring(ring_of_integers k)) (d)
                          z) then Cx(&1) else Cx(&0)) * Cx(idele_norm k (u)
                          rpow (&2 * (x) - &2))) * (cbd_whittaker k (y1)
                          ((ring_mat2 (t) (ring_0(adele_ring k))
                          (ring_0(adele_ring k)) (ring_1(adele_ring
                          k)):(((A->complex)->complex)#((A->bool)->(num->A->
                          bool)#(num->A->bool)->bool))^2^2)) *
                          cnj(cbd_whittaker k (f2) ((ring_mat2 (t)
                          (ring_0(adele_ring k)) (ring_0(adele_ring k))
                          (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                          bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))) *
                          Cx(idele_norm k (t) rpow ((x) - &2)))) =
                    Cx rho * measure_integral (s_part_measure k {} mi) (\t.
                        cbd_whittaker k (f1) ((ring_mat2 (t) (ring_0(adele_ring
                        k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                        k)):(((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker
                        k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
                        (ring_0(adele_ring k)) (ring_1(adele_ring
                        k)):(((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm k t
                        rpow ((x) - &2))) * measure_integral (s_part_measure k
                        {} mi) (\u. xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
                        (complex_embeddings k) (\e. norm(FST(u) e) pow 2)) *
                        idele_norm k u rpow (&2 * (x) - &2))) * z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:((A->bool)->bool)`;
      `Ub:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool)`] RSZT_LEVEL_FACTS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSZT_INTD_INTEGRAL)
      THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSZT_INTD_INTEGRAL)
      THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`; `sb:((A->bool)->bool)`;
      `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    RSZT_SPART_CONG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`; `sb:((A->bool)->bool)`;
      `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    RSZT_SPART_CONG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `n3:num`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  EXISTS_TAC `inv(&n * &n3)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_MUL THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MP_TAC(rszt_inst [] RSZT_FIXED_X) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_rs_torusintegrals_saved_interface;;
type_invention_error := cbd_rs_torusintegrals_saved_tie;;
