(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the          *)
(* completion fibre of a quadratic extension of number fields satisfies the  *)
(* hypotheses weil_datum of the Weil representation.                         *)
(*                                                                           *)
(* Setting: k and m number fields, h : k -> m a ring homomorphism (in the    *)
(* statement k and m are on one type and h = I), P a nonzero prime of O_k,   *)
(* K_P = fraction_ring(adic_completion_ring O_k P) with the normalized       *)
(* absolute value NVP = adic_completion_abs O_k P, the primes Q of O_m over  *)
(* P (prime_fibre (k,m) h P), M_Q the completions of m with NVQ and the      *)
(* embeddings hom_Q = adic_completion_field_hom (O_k,O_m) h P Q, FIB =       *)
(* completion_fibre (k,m) h P = the product ring of the M_Q, an algebra over *)
(* K_P through FHOM = completion_fibre_hom (k,m) h P, with the product       *)
(* topology TOPF of the adic_completion_field_topology O_m Q, and INTS = the *)
(* product of the rings of integers of the M_Q.                              *)
(*                                                                           *)
(* The statement:                                                            *)
(* WEIL_DATUM_COMPLETION_FIBRE                                               *)
(*     If m has degree 2 over k, p0 in K_P has NVP p0 = 1 / N(P) and mu is a *)
(*     Haar measure of the additive group of FIB for TOPF, then the tuple D  *)
(*     = (K_P,FIB,FHOM,NVP,p0,standard_local_character k P,mu) satisfies     *)
(*     weil_datum D n TOPF for the level n = additive_character_level        *)
(*     (K_P,NVP,p0) (standard_local_character k P); 0 <= n; weil_ball D 0 =  *)
(*     INTS; the x in weil_ball D 0 with NVP(N x) = 1 are                    *)
(*     semilocal_integral_units (k,m) I P; norm and trace of FIB over K_P    *)
(*     are the product and the sum over Q of the norms and traces of M_Q     *)
(*     over K_P.                                                             *)
(*                                                                           *)
(* Further theorems (prefix WFIB_), all for a ring homomorphism h between    *)
(* number fields on two types:                                               *)
(* The completion K_P of a number field                                      *)
(*     WFIB_COMPLETION_ENV (field, NVP a nonarchimedean absolute value, the  *)
(*     topology is the metric topology of NVP, compact balls, the integers   *)
(*     are the unit ball, a uniformizer, topological ring, second            *)
(*     countable), _HAAR_EXISTS, _HAAR_MODULUS, _HAAR_SCALE (a Haar measure  *)
(*     exists, and multiplication by a scales it by NVP a), _INTEGRAL_UNIT,  *)
(*     _CHAR_0, _SQUARES (the u near 1 are squares), _DATUM (the clauses W1, *)
(*     W2, W3 of weil_datum), WFIB_STANDARD_LOCAL_CHARACTER_NORM,            *)
(*     _LEVEL_POS.                                                           *)
(* A prime Q over P                                                          *)
(*     WFIB_COMPLETION_EXTENSION (the facts on hom_Q in one statement),      *)
(*     _ABS_NORM (NVP(N_Q y) = NVQ y), _ABS_HOM (NVQ(hom_Q a) = NVP a ^ (e   *)
(*     f)), _TRACE_INTEGRAL, _INTEGRAL_BASIS_2 (an integral basis when e f = *)
(*     2), _DEGREE_1 (hom_Q is onto when e f = 1), _NORM_INDEX (for m / k    *)
(*     Galois and e f = 2 the product of two units of K_P that are not norms *)
(*     from M_Q is a norm).                                                  *)
(* The fibre                                                                 *)
(*     WFIB_PRIME_FIBRE_CASES (one prime with e f = 2, or two primes with e  *)
(*     f = 1), WFIB_FIBRE_NORM_TRACE, _ABS_NORM, _INTEGERS, _BALL_0, _UNITS, *)
(*     _FIELD_NORM_TRACE, _FIELD_NORM (one prime), _SPLIT_COORDINATES,       *)
(*     _SPLIT_IDEMPOTENT (two primes), _INTEGRAL_BASIS (clause W4),          *)
(*     _POLAR_NONDEGENERATE (W5), _TOPOLOGY, _BALL_SCALE, _BALLS (W6),       *)
(*     _HAAR_SCALE (W7), _NORMS_NEAR_1, _SPLIT_OR_FIELD (W8).                *)
(*                                                                           *)
(* Route of the proofs. K_P: ADIC_COMPLETION_FIELD_STANDARD_ENV              *)
(* (FLT/tatelocal_gauss.ml) at a uniformizer                                 *)
(* (NUMBER_FIELD_ADIC_COMPLETION_UNIFORMIZER, FLT/localunitnorm.ml),         *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY (localfield_topology.ml); the     *)
(* Haar measure from HAAR_MEASURE_INDEX_CONTENT (haarconstruct.ml) with the  *)
(* balls of radius N(P)^-n, its modulus from                                 *)
(* TATE_MODULUS_ADIC_COMPLETION_EQ_NORM (tatelocal_zetaone.ml) and           *)
(* HAAR_MODULUS (haarmeasure.ml). Q over P:                                  *)
(* NUMBER_FIELD_ADIC_COMPLETION_EXTENSION, _DATA, _NORM_VALUATION,           *)
(* DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS, _TRACE_NORM_INTEGRAL           *)
(* (adele_basechange.ml), IDEAL_NORM_RESIDUE_DEGREE (ANT/relative_split.ml). *)
(* The two cases: NUMBER_FIELD_FUNDAMENTAL_IDENTITY                          *)
(* (ANT/relative_degree.ml). Norm and trace of the fibre:                    *)
(* ALGEBRA_TRACE_NORM_PRODUCT_RING (adele_basechange.ml). The balls:         *)
(* weil_ball D j is weil_ball D 0 = INTS times an element of absolute value  *)
(* NVP p0 ^ j (WFIB_WEIL_BALL_SCALE), and multiplication by a unit is a      *)
(* homeomorphism. W7: HAAR_MODULUS_PRODUCT (haarconstruct.ml). W8: in the    *)
(* field case the norm index 2 is                                            *)
(* DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP (localunitnorm.ml) for   *)
(* the decomposition group of order e f = 2, and the units near 1 are        *)
(* squares by PRINCIPAL_UNITS_POW_SURJECTIVE (localfield_units.ml).          *)
(*                                                                           *)
(* NUMBER_FIELD_QUADRATIC_GALOIS of FLT/quadideles.ml (a quadratic           *)
(* extension of number fields is Galois) is used by the main theorem only.   *)
(*                                                                           *)
(* After five tactics the section "General lemmas" has the lemmas on rings,  *)
(* groups, absolute values, Haar measures and Weil data that do not mention  *)
(* the completions. Loading: the thirteen needs lines below in this order;   *)
(* the file sets its numeral priorities and restores the interface at its    *)
(* end.                                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weilfibre_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/infinite_adele_mixed.ml";;
type_invention_error := false;;
needs "FLT/semilocal_ideles.ml";;
type_invention_error := false;;
needs "FLT/adelic_height.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_conductor.ml";;
type_invention_error := false;;
needs "FLT/adelicschwartz.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_gauss.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_zetaone.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_psitrace.ml";;
type_invention_error := false;;
needs "FLT/haarconstruct.ml";;
type_invention_error := false;;
needs "FLT/localunitnorm.ml";;
type_invention_error := false;;
needs "FLT/quadideles.ml";;
needs "ANT/dedekind_absolute_lemmas.ml";;
type_invention_error := weilfibre_saved_tie;;

let weilfibre_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Tactics for the use of a theorem a ==> c0 /\ ... /\ cn or of a labelled   *)
(* assumption. In each the antecedent is proved from the assumptions by      *)
(* rewriting (the tactic fails if that does not prove it), and the           *)
(* conclusion is not rewritten.                                              *)
(*   WFIB_USE_TAC th idxs: assume the conjuncts with the numbers idxs (from  *)
(*   0) of the conclusion of th.                                             *)
(*   WFIB_USE_STRIP_TAC th: assume all of the conclusion, stripped.          *)
(*   WFIB_LABEL_MP_TAC lab tms ths: specialize the assumption with the label *)
(*   lab to tms, prove the antecedent of the result (rewriting also with     *)
(*   ths) and add its conclusion as an antecedent of the goal. (After        *)
(*   USE_THEN lab (MP_TAC o SPECL tms) a rewriting with the assumptions      *)
(*   would rewrite the instance to T by the labelled assumption itself.)     *)
(* ------------------------------------------------------------------------- *)

let WFIB_ANT_TAC (ths:thm list) : tactic =
  ASM_REWRITE_TAC ths THEN
  (fun (asl,w) -> failwith("WFIB_ANT_TAC: left with " ^ string_of_term w));;

let WFIB_USE_TAC (th:thm) (idxs:int list) : tactic =
  fun (asl,w) ->
    let ant = fst(dest_imp(concl th)) in
    (SUBGOAL_THEN ant (fun a ->
        let cs = CONJUNCTS(MP th a) in
        MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) idxs) THENL
     [WFIB_ANT_TAC[]; ALL_TAC]) (asl,w);;

let WFIB_USE_STRIP_TAC (th:thm) : tactic =
  fun (asl,w) ->
    let ant = fst(dest_imp(concl th)) in
    (SUBGOAL_THEN ant (fun a -> STRIP_ASSUME_TAC(MP th a)) THENL
     [WFIB_ANT_TAC[]; ALL_TAC]) (asl,w);;

let WFIB_LABEL_MP_TAC (lab:string) (tms:term list) (ths:thm list) : tactic =
  USE_THEN lab (fun th ->
    let th' = SPECL tms th in
    if is_imp(concl th') then
      SUBGOAL_THEN (fst(dest_imp(concl th'))) (fun a -> MP_TAC(MP th' a)) THENL
       [WFIB_ANT_TAC ths; ALL_TAC]
    else MP_TAC th');;

(* ------------------------------------------------------------------------- *)
(* WFIB_UNLABELLED_TAC tac ths: tac with ths and the assumptions that have   *)
(* no label. (The labelled assumptions are the quantified facts that the     *)
(* proofs instantiate by hand; some have a conclusion x = y with a variable  *)
(* x, which as a conditional rewrite applies to every term.)                 *)
(* ------------------------------------------------------------------------- *)

let WFIB_UNLABELLED_TAC (tac:thm list -> tactic) (ths:thm list) : tactic =
  fun (asl,w) ->
    tac (map snd (filter (fun (s,_) -> s = "") asl) @ ths) (asl,w);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Multiplication by a unit of a topological ring is a homeomorphism; the    *)
(* scaling of a Haar measure by the modulus of an automorphism; the modulus  *)
(* of the multiplication by a unit of a finite product of rings.             *)
(* ------------------------------------------------------------------------- *)

let WFIB_RING_MUL_UNIT_HOMEOMORPHIC_MAP = prove
 (`!(r:A ring) top a.
        topological_ring r top /\ ring_unit r a
        ==> homeomorphic_map (top,top) (ring_mul r a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID] THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[homeomorphic_maps] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_RINV;
               RING_MUL_LID]);;

let WFIB_HAAR_MODULUS_SCALE = prove
 (`!(G:A group) top m f s.
        haar_measure G top m /\ second_countable top /\
        group_automorphism G f /\ homeomorphic_map (top,top) f /\
        s IN measure_finite m
        ==> IMAGE f s IN measure_finite m /\
            measure_value m (IMAGE f s) =
            haar_modulus G top f * measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                 `f:A->A`] HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `s:A->bool` o CONJUNCT2) THEN
  ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]);;

let WFIB_HAAR_MODULUS_PRODUCT_RING = prove
 (`!(k:K->bool) (r:K->A ring) (top:K->A topology) t.
        FINITE k /\
        (!i. i IN k
             ==> topological_ring (r i) (top i) /\
                 second_countable (top i) /\
                 ?m. haar_measure (ring_additive_group (r i)) (top i) m) /\
        ring_unit (product_ring k r) t
        ==> haar_modulus (ring_additive_group (product_ring k r))
                         (product_topology k top)
                         (ring_mul (product_ring k r) t) =
            product k (\i. haar_modulus (ring_additive_group (r i)) (top i)
                                        (ring_mul (r i) (t i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K->bool`; `\i:K. ring_additive_group ((r:K->A ring) i)`;
    `top:K->A topology`;
    `\i:K. @m. haar_measure (ring_additive_group ((r:K->A ring) i))
                            ((top:K->A topology) i) m`;
    `\i:K. ring_mul ((r:K->A ring) i) ((t:K->A) i)`]
   HAAR_MODULUS_PRODUCT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_unit ((r:K->A ring) i) ((t:K->A) i)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (product_ring k (r:K->A ring)) t` THEN
      REWRITE_TAC[RING_UNIT_PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
      DISCH_THEN(MP_TAC o SPEC `i:K` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
      MATCH_MP_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC WFIB_RING_MUL_UNIT_HOMEOMORPHIC_MAP THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP_PRODUCT_RING] THEN
    AP_TERM_TAC THEN REWRITE_TAC[PRODUCT_RING; FUN_EQ_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Real numbers, finite sums and products.                                   *)
(* ------------------------------------------------------------------------- *)

let WFIB_REAL_ZPOW_2 = prove
 (`!x (j:int). x zpow (&2 * j) = (x zpow j) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_ZPOW_NUM; REAL_ZPOW_ZPOW] THEN
  AP_TERM_TAC THEN INT_ARITH_TAC);;

let WFIB_REAL_INV_MUL_LE_1 = prove
 (`!r u. &0 < r /\ u <= r ==> inv r * u <= &1`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv r * r` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_LE_REFL]]);;

let WFIB_REAL_MUL_LE_SELF = prove
 (`!(r:real) u. &0 <= r /\ u <= &1 ==> r * u <= r`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

let WFIB_PRODUCT_EQ_1_IMP = prove
 (`!(f:K->real) s.
        FINITE s /\ (!i. i IN s ==> &0 <= f i /\ f i <= &1) /\
        product s f = &1
        ==> !i. i IN s ==> f i = &1`,
  SMT_TAC[PRODUCT_EQ_1_IFF]);;

let WFIB_NSUM_EQ_2 = prove
 (`!(f:K->num) s.
        FINITE s /\ (!x. x IN s ==> 1 <= f x) /\ nsum s f = 2
        ==> (?a. s = {a} /\ f a = 2) \/
            (?a b. ~(a = b) /\ s = {a,b} /\ f a = 1 /\ f b = 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:K->num`; `s:K->bool`] NSUM_EQ_2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Absolute values: the balls at 0, the value group, two ultrametric         *)
(* estimates (the value group and the second estimate are corollaries of     *)
(* theorems of ANT/dedekind_absolute.ml, which also has the value of a       *)
(* product over a finite set).                                               *)
(* ------------------------------------------------------------------------- *)

let WFIB_ABSOLUTE_VALUE_BALL_0 = prove
 (`!(k:A ring) f r.
        field k /\ absolute_value k f
        ==> mcball (absolute_value_metric k f) (ring_0 k,r) =
            {x | x IN ring_carrier k /\ f x <= r} /\
            mball (absolute_value_metric k f) (ring_0 k,r) =
            {x | x IN ring_carrier k /\ f x < r}`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[mcball; mball; ABSOLUTE_VALUE_METRIC_FIELD; RING_0; EXTENSION;
               IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
  ASM_SIMP_TAC[RING_SUB_LZERO; ABSOLUTE_VALUE_NEG]);;

let WFIB_ABSOLUTE_VALUE_ZPOW_EXISTS = prove
 (`!(k:A ring) f p0 (j:int).
        field k /\ absolute_value k f /\ p0 IN ring_carrier k /\
        &0 < f p0
        ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                f c = f p0 zpow j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_ZPOW_EXISTS THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `&0 < (f:A->real)(ring_0 k)` THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL]);;

let WFIB_NONARCHIMEDEAN_LINCOMB_LE_1 = prove
 (`!(l:A ring) f x1 y1 x2 y2.
        nonarchimedean_absolute_value l f /\
        x1 IN ring_carrier l /\ y1 IN ring_carrier l /\
        x2 IN ring_carrier l /\ y2 IN ring_carrier l /\
        f x1 <= &1 /\ f y1 <= &1 /\ f x2 <= &1 /\ f y2 <= &1
        ==> f(ring_add l (ring_mul l x1 y1) (ring_mul l x2 y2)) <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`l:A ring`; `f:A->real`; `ring_mul l x1 y1:A`;
                 `ring_mul l x2 y2:A`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH
   `(a:real) <= &1 /\ b <= &1 ==> x <= max a b ==> x <= &1`) THEN
  CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SMT_TAC[ABSOLUTE_VALUE_POS]);;

let WFIB_NONARCHIMEDEAN_SUM_PRODUCT_LE_1 = prove
 (`!(k:A ring) f a b.
        nonarchimedean_absolute_value k f /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        f a * f b <= &1 /\ f(ring_add k a b) <= &1
        ==> f a <= &1 /\ f b <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `a:A`; `b:A`; `&1:real`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_MUL_ADD_BOUND) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE;
               REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Rings: sums and products over one or two indices, four identities,        *)
(* components in a product ring.                                             *)
(* ------------------------------------------------------------------------- *)

let WFIB_RING_SUM_PRODUCT_2 = prove
 (`!(r:A ring) (f:K->A) a b.
        ~(a = b) /\ f a IN ring_carrier r /\ f b IN ring_carrier r
        ==> ring_sum r {a,b} f = ring_add r (f a) (f b) /\
            ring_product r {a,b} f = ring_mul r (f a) (f b)`,
  SIMP_TAC[RING_SUM_2; RING_PRODUCT_2]);;

let WFIB_RING_SUM_PRODUCT_1 = prove
 (`!(r:A ring) (f:K->A) a.
        f a IN ring_carrier r
        ==> ring_sum r {a} f = f a /\ ring_product r {a} f = f a`,
  SIMP_TAC[RING_SUM_SING; RING_PRODUCT_SING]);;

let WFIB_RING_LINCOMB_SUB = prove
 (`!(l:B ring) x1 x2 x3 x4 w0 w1.
        x1 IN ring_carrier l /\ x2 IN ring_carrier l /\
        x3 IN ring_carrier l /\ x4 IN ring_carrier l /\
        w0 IN ring_carrier l /\ w1 IN ring_carrier l /\
        ring_add l (ring_mul l x1 w0) (ring_mul l x2 w1) =
        ring_add l (ring_mul l x3 w0) (ring_mul l x4 w1)
        ==> ring_add l (ring_mul l (ring_sub l x1 x3) w0)
                       (ring_mul l (ring_sub l x2 x4) w1) = ring_0 l`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let WFIB_RING_ADD_SUB_CANCEL = prove
 (`!(r:A ring) u.
        u IN ring_carrier r
        ==> ring_add r (ring_1 r) (ring_sub r u (ring_1 r)) = u`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let WFIB_RING_POLAR_DOUBLE = prove
 (`!(r:A ring) n.
        n IN ring_carrier r /\
        ring_sub r (ring_sub r
          (ring_mul r (ring_mul r (ring_add r (ring_1 r) (ring_1 r))
                                  (ring_add r (ring_1 r) (ring_1 r))) n)
          n) n = ring_0 r
        ==> ring_mul r (ring_add r (ring_1 r) (ring_1 r)) n = ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let WFIB_RING_POLAR_SPLIT = prove
 (`!(r:A ring) a1 a2.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r
        ==> ring_sub r (ring_sub r
              (ring_mul r (ring_add r a1 (ring_1 r))
                          (ring_add r a2 (ring_0 r)))
              (ring_mul r a1 a2)) (ring_mul r (ring_1 r) (ring_0 r)) = a2 /\
            ring_sub r (ring_sub r
              (ring_mul r (ring_add r a1 (ring_0 r))
                          (ring_add r a2 (ring_1 r)))
              (ring_mul r a1 a2)) (ring_mul r (ring_0 r) (ring_1 r)) = a1`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let WFIB_PRODUCT_RING_COMPONENT = prove
 (`!(k:K->bool) (r:K->A ring) i.
        i IN k
        ==> ring_0 (product_ring k r) i = ring_0 (r i) /\
            ring_1 (product_ring k r) i = ring_1 (r i) /\
            (!x. ring_neg (product_ring k r) x i = ring_neg (r i) (x i)) /\
            (!x y. ring_add (product_ring k r) x y i =
                   ring_add (r i) (x i) (y i)) /\
            (!x y. ring_mul (product_ring k r) x y i =
                   ring_mul (r i) (x i) (y i))`,
  SIMP_TAC[PRODUCT_RING; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Free bases of two elements: uniqueness of the coordinates; the form of    *)
(* the basis clause of weil_datum (free bases of one and two elements in     *)
(* explicit form: Library/ring_det.ml).                                      *)
(* ------------------------------------------------------------------------- *)

let WFIB_BASIS_2_UNIQUE = prove
 (`!(k:A ring) (l:B ring) h w0 w1 a b a' b'.
        ring_homomorphism (k,l) h /\
        w0 IN ring_carrier l /\ w1 IN ring_carrier l /\
        (!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
               ring_add l (ring_mul l (h a) w0) (ring_mul l (h b) w1) =
               ring_0 l
               ==> a = ring_0 k /\ b = ring_0 k) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\
        a' IN ring_carrier k /\ b' IN ring_carrier k /\
        ring_add l (ring_mul l (h a) w0) (ring_mul l (h b) w1) =
        ring_add l (ring_mul l (h a') w0) (ring_mul l (h b') w1)
        ==> a = a' /\ b = b'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ring_sub k a a':A`; `ring_sub k b b':A`]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `(h:A->B) a IN ring_carrier l /\ h b IN ring_carrier l /\
    h a' IN ring_carrier l /\ h b' IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B)(ring_sub k a a') = ring_sub l (h a) (h a') /\
    h(ring_sub k b b') = ring_sub l (h b) (h b')`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_SUB]; ALL_TAC] THEN
  MATCH_MP_TAC WFIB_RING_LINCOMB_SUB THEN ASM_REWRITE_TAC[]);;

let WFIB_INTEGRAL_BASIS_2_INTRO = prove
 (`!(k:A ring) (l:B ring) h w0 w1 (ints:B->bool) (nv:A->real).
        ring_homomorphism (k,l) h /\
        w0 IN ring_carrier l /\ w1 IN ring_carrier l /\
        (!x. x IN ring_carrier l
             ==> ?a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                       x = ring_add l (ring_mul l (h a) w0)
                                      (ring_mul l (h b) w1)) /\
        (!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
               ring_add l (ring_mul l (h a) w0) (ring_mul l (h b) w1) =
               ring_0 l
               ==> a = ring_0 k /\ b = ring_0 k) /\
        ints SUBSET ring_carrier l /\
        (!a b. a IN ring_carrier k /\ b IN ring_carrier k
               ==> (ring_add l (ring_mul l (h a) w0) (ring_mul l (h b) w1) IN
                    ints <=>
                    nv a <= &1 /\ nv b <= &1))
        ==> ?w. free_basis (k,l) h 2 w /\
                ints =
                {ring_add l (ring_mul l (h a) (w 0)) (ring_mul l (h b) (w 1)) |
                 a,b | a IN ring_carrier k /\ b IN ring_carrier k /\
                       nv a <= &1 /\ nv b <= &1}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "span")
     (CONJUNCTS_THEN2 (LABEL_TAC "ind" o EQT_INTRO)
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "int"))))))) THEN
  EXISTS_TAC `\i:num. if i = 0 then (w0:B) else w1` THEN
  ASM_SIMP_TAC[FREE_BASIS_SIZE_2] THEN
  REWRITE_TAC[ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    WFIB_LABEL_MP_TAC "span" [`x:B`] [] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    WFIB_LABEL_MP_TAC "int" [`a:A`; `b:A`] [] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    WFIB_LABEL_MP_TAC "int" [`a:A`; `b:A`] [] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In a group with a normal subgroup of index 2 the product of two elements  *)
(* outside the subgroup is inside (from SUBGROUP_INDEX_2_MUL_IN of           *)
(* Library/grouptheory.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let WFIB_QUOTIENT_GROUP_SIZE_2 = prove
 (`!(G:A group) n a b.
        n normal_subgroup_of G /\
        group_carrier(quotient_group G n) HAS_SIZE 2 /\
        a IN group_carrier G /\ b IN group_carrier G /\
        ~(a IN n) /\ ~(b IN n)
        ==> group_mul G a b IN n`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `(n:A->bool) normal_subgroup_of G` THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; GSYM group_cosets] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `n:A->bool`; `a:A`; `b:A`]
    SUBGROUP_INDEX_2_MUL_IN) THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The balls of the Weil datum of an algebra with a basis of two elements:   *)
(* the ball of index j is the ball of index 0 times an element of absolute   *)
(* value nv p0 zpow j.                                                       *)
(* ------------------------------------------------------------------------- *)

let WFIB_WEIL_BALL_SCALE = prove
 (`!(k:A ring) (l:B ring) h nv p0 psi mu w c (j:int).
        field k /\ absolute_value k nv /\
        ring_homomorphism (k,l) h /\ free_basis (k,l) h 2 w /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\ nv c = nv p0 zpow j
        ==> weil_ball (k,l,h,nv,p0,psi,mu) j =
            IMAGE (ring_mul l (h c)) (weil_ball (k,l,h,nv,p0,psi,mu) (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (nv:A->real) c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier k /\ x IN ring_carrier l
          ==> (h:A->B) a IN ring_carrier l /\
              ring_mul l (h a) x IN ring_carrier l /\
              nv(algebra_norm (k,l) h (ring_mul l (h a) x)) =
              nv a pow 2 * nv(algebra_norm (k,l) h x) /\
              nv(algebra_trace (k,l) h (ring_mul l (h a) x)) =
              nv a * nv(algebra_trace (k,l) h x)`
  (LABEL_TAC "sc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; ALGEBRA_NORM_MUL; ALGEBRA_TRACE_SCALAR;
                 ABSOLUTE_VALUE_MUL; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `2`; `w:num->B`; `a:A`]
      ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_POW];
    ALL_TAC] THEN
  REWRITE_TAC[weil_ball; INT_MUL_RZERO; REAL_ZPOW_0; WFIB_REAL_ZPOW_2;
              REAL_POW_ONE; EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  UNDISCH_THEN `(nv:A->real) c = nv p0 zpow j` (SUBST1_TAC o SYM) THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `ring_inv k c:A IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    WFIB_LABEL_MP_TAC "sc" [`c:A`; `x:B`] [] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    WFIB_LABEL_MP_TAC "sc" [`ring_inv k c:A`; `x:B`] [] THEN STRIP_TAC THEN
    EXISTS_TAC `ring_mul l ((h:A->B)(ring_inv k c)) x` THEN
    ASM_REWRITE_TAC[] THEN
    WFIB_UNLABELLED_TAC SIMP_TAC [ABSOLUTE_VALUE_INV] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `ring_mul l ((h:A->B) c) (h(ring_inv k c)) = ring_1 l`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`c:A`; `ring_inv k c:A`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[FIELD_MUL_RINV] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]];
      REWRITE_TAC[GSYM REAL_INV_POW] THEN
      MATCH_MP_TAC WFIB_REAL_INV_MUL_LE_1 THEN
      ASM_SIMP_TAC[REAL_POW_LT];
      MATCH_MP_TAC WFIB_REAL_INV_MUL_LE_1 THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `y:B`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    WFIB_LABEL_MP_TAC "sc" [`c:A`; `y:B`] [] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC WFIB_REAL_MUL_LE_SELF THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]]);;

(* ========================================================================= *)
(* The completion K_P of a number field at a nonzero prime.                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The field K_P with its normalized absolute value.                         *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_ENV = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})
        ==> dedekind_domain (ring_of_integers k) /\
            ~(P = {ring_0 (ring_of_integers k)}) /\
            FINITE(ring_carrier(quotient_ring (ring_of_integers k) P)) /\
            &1 < (&(ideal_norm (ring_of_integers k) P):real) /\
            ~(ideal_norm (ring_of_integers k) P = 0) /\
            field (fraction_ring (adic_completion_ring (ring_of_integers k) P))
                /\
            nonarchimedean_absolute_value (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) (adic_completion_abs (ring_of_integers
                k) P) /\
            absolute_value (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) (adic_completion_abs (ring_of_integers
                k) P) /\
            adic_completion_field_topology (ring_of_integers k) P =
                mtopology(absolute_value_metric (fraction_ring
                (adic_completion_ring (ring_of_integers k) P))
                (adic_completion_abs (ring_of_integers k) P)) /\
            (!s. compact_in (adic_completion_field_topology (ring_of_integers
                k) P) {x | x IN ring_carrier (fraction_ring
                (adic_completion_ring (ring_of_integers k) P)) /\
                (adic_completion_abs (ring_of_integers k) P) x <= s}) /\
            IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k)
                P) {a | ring_regular (adic_completion_ring (ring_of_integers k)
                P) a}) (ring_carrier (adic_completion_ring (ring_of_integers k)
                P)) = {x | x IN ring_carrier (fraction_ring
                (adic_completion_ring (ring_of_integers k) P)) /\
                (adic_completion_abs (ring_of_integers k) P) x <= &1} /\
            (?z. z IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) /\ adic_completion_abs
                (ring_of_integers k) P z = inv(&(ideal_norm (ring_of_integers
                k) P):real)) /\
            topological_ring (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) (adic_completion_field_topology
                (ring_of_integers k) P) /\
            hausdorff_space (adic_completion_field_topology (ring_of_integers
                k) P) /\
            second_countable (adic_completion_field_topology (ring_of_integers
                k) P) /\
            open_in (adic_completion_field_topology (ring_of_integers k) P)
                (IMAGE (ring_fractionate (adic_completion_ring
                (ring_of_integers k) P) {a | ring_regular (adic_completion_ring
                (ring_of_integers k) P) a}) (ring_carrier (adic_completion_ring
                (ring_of_integers k) P))) /\
            compact_in (adic_completion_field_topology (ring_of_integers k) P)
                (IMAGE (ring_fractionate (adic_completion_ring
                (ring_of_integers k) P) {a | ring_regular (adic_completion_ring
                (ring_of_integers k) P) a}) (ring_carrier (adic_completion_ring
                (ring_of_integers k) P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0 (ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (ring_of_integers (k:A ring))
      P))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `second_countable (adic_completion_field_topology
      (ring_of_integers (k:A ring)) P)` ASSUME_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY THEN
    ASM_SIMP_TAC[COUNTABLE_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (fraction_ring (adic_completion_ring (ring_of_integers
      (k:A ring)) P))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
       DEDEKIND_ADIC_COMPLETION) THEN
    ASM_SIMP_TAC[FRACTION_FIELD; DVR_IMP_DEDEKIND;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:((num->A->bool)#(num->A->bool)->bool)`
      STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z IN ring_carrier (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P)) /\ ~(z = ring_0 (fraction_ring
      (adic_completion_ring (ring_of_integers k) P)))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `adic_completion_abs (ring_of_integers (k:A ring)) P z =
      inv(&(ideal_norm (ring_of_integers k) P):real)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[adic_completion_abs; REAL_ZPOW_NEG; REAL_ZPOW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_integers (k:A ring)`; `P:A->bool`;
      `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `adic_completion_abs (ring_of_integers (k:A ring)) P`;
      `z:((num->A->bool)#(num->A->bool)->bool)`]
    ADIC_COMPLETION_FIELD_STANDARD_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_abs]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (ASSUME_TAC o C el (CONJUNCTS th)) [1; 2; 3; 5; 6; 10]) THEN
  SUBGOAL_THEN `&1 < (&(ideal_norm (ring_of_integers (k:A ring)) P):real)`
      ASSUME_TAC THENL
   [MP_TAC(SPEC `adic_completion_abs (ring_of_integers (k:A ring)) P z`
       REAL_INV_1_LT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      is_const(rator(lhs(concl th))) &&
      fst(dest_const(rator(lhs(concl th)))) = "real_inv")) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ideal_norm (ring_of_integers (k:A ring)) P = 0)` ASSUME_TAC
      THENL
   [UNDISCH_TAC `&1 < (&(ideal_norm (ring_of_integers (k:A ring)) P):real)`
       THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `absolute_value (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P)) (adic_completion_abs (ring_of_integers
      k) P)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `fraction_ring
      (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
      `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`;
      `(&(ideal_norm (ring_of_integers (k:A ring)) P):real)`;
      `adic_completion_abs (ring_of_integers (k:A ring)) P`]
    DEDEKIND_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_abs]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS) THEN
  ASM_SIMP_TAC[WFIB_ABSOLUTE_VALUE_BALL_0] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `z:((num->A->bool)#(num->A->bool)->bool)` THEN
      ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Haar measure of K_P, and the modulus of the multiplication by a.        *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_HAAR_EXISTS = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})
        ==> ?mk. haar_measure (ring_additive_group (fraction_ring
            (adic_completion_ring (ring_of_integers k) P)))
            (adic_completion_field_topology (ring_of_integers k) P) mk`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [3; 5; 6; 7; 8; 9; 12; 13; 14] THEN
  ABBREV_TAC `kp = fraction_ring (adic_completion_ring (ring_of_integers (k:A
      ring)) P)` THEN
  ABBREV_TAC `nv = adic_completion_abs (ring_of_integers (k:A ring)) P` THEN
  ABBREV_TAC `q = inv(&(ideal_norm (ring_of_integers (k:A ring)) P):real)` THEN
  ABBREV_TAC `top = adic_completion_field_topology (ring_of_integers (k:A
      ring)) P` THEN
  SUBGOAL_THEN `&0 < (q:real) /\ q < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_INV_LT_1] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (kp:((num->A->bool)#(num->A->bool)->bool) ring)`;
       `top:((num->A->bool)#(num->A->bool)->bool) topology`;
    `\n. {x | x IN ring_carrier (kp:((num->A->bool)#(num->A->bool)->bool) ring)
        /\
               (nv:((num->A->bool)#(num->A->bool)->bool)->real) x <= (q:real)
                   pow n}`]
   HAAR_MEASURE_INDEX_CONTENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TOPOLOGICAL_RING_ADDITIVE_GROUP];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `n:num` THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP; SUBSET; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; ABSOLUTE_VALUE_0;
                   ABSOLUTE_VALUE_NEG; REAL_POW_LE; REAL_LT_IMP_LE] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`kp:((num->A->bool)#(num->A->bool)->bool) ring`;
          `nv:((num->A->bool)#(num->A->bool)->bool)->real`;
          `x:((num->A->bool)#(num->A->bool)->bool)`;
          `y:((num->A->bool)#(num->A->bool)->bool)`]
        NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && is_var(lhs(concl th)) &&
        fst(dest_var(lhs(concl th))) = "top")) THEN
      MP_TAC(ISPECL [`kp:((num->A->bool)#(num->A->bool)->bool) ring`;
          `nv:((num->A->bool)#(num->A->bool)->bool)->real`;
                     `ring_0 (kp:((num->A->bool)#(num->A->bool)->bool) ring)`;
                         `(q:real) pow n`]
        OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD) THEN
      ASM_SIMP_TAC[WFIB_ABSOLUTE_VALUE_BALL_0; REAL_POW_LT];
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `n:num` THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(q:real) pow SUC n` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ARITH_TAC;
    X_GEN_TAC `v:((num->A->bool)#(num->A->bool)->bool)->bool` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = "top")) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; OPEN_IN_MTOPOLOGY] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (MP_TAC o SPEC `ring_0 (kp:((num->A->bool)#(num->A->bool)->bool) ring)` o
         CONJUNCT2) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`q:real`; `e:real`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `mball (absolute_value_metric
        (kp:((num->A->bool)#(num->A->bool)->bool) ring) nv)
                      (ring_0 kp,e)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[WFIB_ABSOLUTE_VALUE_BALL_0; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[REAL_LET_TRANS]]);;

let WFIB_COMPLETION_HAAR_MODULUS = prove
 (`!(k:A ring) P a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\
        a IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ ~(a = ring_0 (fraction_ring
            (adic_completion_ring (ring_of_integers k) P)))
        ==> haar_modulus (ring_additive_group (fraction_ring
            (adic_completion_ring (ring_of_integers k) P)))
            (adic_completion_field_topology (ring_of_integers k) P) (ring_mul
            (fraction_ring (adic_completion_ring (ring_of_integers k) P)) a) =
            adic_completion_abs (ring_of_integers k) P a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mk:((num->A->bool)#(num->A->bool)->bool)
      measure_space`) THEN
  SUBGOAL_THEN `~(P = {ring_0 (ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P)`; `adic_completion_abs (ring_of_integers
      (k:A ring)) P`;
                 `mk:((num->A->bool)#(num->A->bool)->bool) measure_space`;
                     `a:((num->A->bool)#(num->A->bool)->bool)`]
    TATE_MODULUS_ADIC_COMPLETION_EQ_NORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_abs]; ALL_TAC] THEN
  ASM_REWRITE_TAC[tate_modulus; ETA_AX]);;

let WFIB_COMPLETION_HAAR_SCALE = prove
 (`!(k:A ring) P mk a s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\
        haar_measure (ring_additive_group (fraction_ring (adic_completion_ring
            (ring_of_integers k) P))) (adic_completion_field_topology
            (ring_of_integers k) P) mk /\
        a IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ ~(a = ring_0 (fraction_ring
            (adic_completion_ring (ring_of_integers k) P))) /\
        s IN measure_finite mk
        ==> IMAGE (ring_mul (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) a) s IN measure_finite mk /\
            measure_value mk (IMAGE (ring_mul (fraction_ring
                (adic_completion_ring (ring_of_integers k) P)) a) s) =
            adic_completion_abs (ring_of_integers k) P a * measure_value mk s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [5; 12; 14] THEN
  SUBGOAL_THEN `ring_unit (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P)) a` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (fraction_ring (adic_completion_ring (ring_of_integers
       (k:A ring)) P))`; `adic_completion_field_topology (ring_of_integers (k:A
       ring)) P`; `mk:((num->A->bool)#(num->A->bool)->bool) measure_space`;
    `ring_mul (fraction_ring (adic_completion_ring (ring_of_integers (k:A
        ring)) P)) a`; `s:((num->A->bool)#(num->A->bool)->bool)->bool`]
        WFIB_HAAR_MODULUS_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC WFIB_RING_MUL_UNIT_HOMEOMORPHIC_MAP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `a:((num->A->bool)#(num->A->bool)->bool)`]
    WFIB_COMPLETION_HAAR_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integral units; characteristic 0; the elements near 1 are squares.        *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_INTEGRAL_UNIT = prove
 (`!(k:A ring) P y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ y IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P))
        ==> (ring_unit (subring_generated (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) (IMAGE (ring_fractionate
            (adic_completion_ring (ring_of_integers k) P) {a | ring_regular
            (adic_completion_ring (ring_of_integers k) P) a}) (ring_carrier
            (adic_completion_ring (ring_of_integers k) P)))) y <=>
            adic_completion_abs (ring_of_integers k) P y = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [0; 1; 3] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
      `y:((num->A->bool)#(num->A->bool)->bool)`]
    FRACTION_ADIC_COMPLETION_INTEGRAL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[adic_completion_abs] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ZPOW_EQ_1_LT; INT_NEG_EQ_0]);;

let WFIB_COMPLETION_CHAR_0 = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})
        ==> ring_char (fraction_ring (adic_completion_ring (ring_of_integers k)
            P)) = 0 /\
            ~(ring_add (fraction_ring (adic_completion_ring (ring_of_integers
                k) P)) (ring_1 (fraction_ring (adic_completion_ring
                (ring_of_integers k) P))) (ring_1 (fraction_ring
                (adic_completion_ring (ring_of_integers k) P))) = ring_0
                (fraction_ring (adic_completion_ring (ring_of_integers k)
                P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `adic_completion_ring (ring_of_integers (k:A ring)) P`
        FIELD_OF_FRACTIONS_FRACTION_RING) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
    REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
               CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPEC `fraction_ring (adic_completion_ring (ring_of_integers (k:A
        ring)) P)` RING_CHAR_EQ_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `2`) THEN
    SIMP_TAC[ARITH_RULE `2 = SUC 1`; ring_of_num; RING_OF_NUM_1; NOT_SUC]]);;

let WFIB_COMPLETION_SQUARES = prove
 (`!(k:A ring) P p0.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ p0 IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ adic_completion_abs (ring_of_integers
            k) P p0 < &1
        ==> ?n. !u. u IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\
                    adic_completion_abs (ring_of_integers k) P (ring_sub
                        (fraction_ring (adic_completion_ring (ring_of_integers
                        k) P)) u (ring_1 (fraction_ring (adic_completion_ring
                        (ring_of_integers k) P)))) <= adic_completion_abs
                        (ring_of_integers k) P p0 pow n
                    ==> ?a. ring_unit (fraction_ring (adic_completion_ring
                        (ring_of_integers k) P)) a /\ ring_mul (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P)) a a =
                        u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [3; 5; 7; 10] THEN
  MP_TAC(ISPEC `adic_completion_ring (ring_of_integers (k:A ring)) P`
      FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
     (el 1 (CONJUNCTS(REWRITE_RULE[field_of_fractions] th))))) THEN
  SUBGOAL_THEN `local_ring (adic_completion_ring (ring_of_integers (k:A ring))
      P)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {ring_of_num (adic_completion_ring (ring_of_integers k) P) 2} =
       ideal_pow (adic_completion_ring (ring_of_integers k) P) (ideal_generated
       (adic_completion_ring (ring_of_integers k) P) (IMAGE
       (adic_completion_ring_map (ring_of_integers k) P) P)) e`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_IDEAL_MAXIMAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                    RING_OF_NUM] THEN
    MP_TAC(ISPEC `adic_completion_ring (ring_of_integers (k:A ring)) P`
        RING_CHAR_EQ_0) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(&(ideal_norm (ring_of_integers (k:A ring)) P):real) /\
      inv(&(ideal_norm (ring_of_integers k) P):real) < &1` STRIP_ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_INV_LT_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`adic_completion_abs (ring_of_integers (k:A ring)) P p0`;
      `inv(&(ideal_norm (ring_of_integers (k:A ring)) P):real) pow ((e + 1) +
      e)`]
    REAL_ARCH_POW_INV) THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `u:((num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_sub (fraction_ring (adic_completion_ring (ring_of_integers
      (k:A ring)) P)) u (ring_1 (fraction_ring (adic_completion_ring
      (ring_of_integers k) P))) IN ring_carrier (fraction_ring
      (adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_abs (ring_of_integers (k:A ring)) P (ring_sub
       (fraction_ring (adic_completion_ring (ring_of_integers k) P)) u (ring_1
       (fraction_ring (adic_completion_ring (ring_of_integers k) P)))) <=
       inv(&(ideal_norm (ring_of_integers k) P):real) pow ((e + 1) + e) /\
    inv(&(ideal_norm (ring_of_integers k) P):real) pow ((e + 1) + e) <= &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub (fraction_ring (adic_completion_ring (ring_of_integers
      (k:A ring)) P)) u (ring_1 (fraction_ring (adic_completion_ring
      (ring_of_integers k) P))) IN IMAGE (ring_fractionate
      (adic_completion_ring (ring_of_integers k) P) {a | ring_regular
      (adic_completion_ring (ring_of_integers k) P) a}) (ring_carrier
      (adic_completion_ring (ring_of_integers k) P))` MP_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c IN ideal_pow (adic_completion_ring (ring_of_integers (k:A
      ring)) P) (ideal_generated (adic_completion_ring (ring_of_integers k) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)) ((e + 1) +
      e)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
       `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
       `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
       `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`;
       `(&(ideal_norm (ring_of_integers (k:A ring)) P):real)`;
       `adic_completion_abs (ring_of_integers (k:A ring)) P`;
                   `c:num->A->bool`; `(e + 1) + e`]
      DVR_ABSOLUTE_VALUE_IDEAL_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_abs]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; REAL_INV_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_sub")) (lhs(concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
      `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`; `(e + 1) +
      e`; `c:num->A->bool`]
    PRINCIPAL_UNITS_ONE_ADD) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= (e + 1) + e`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
      `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)`; `2`;
      `e:num`; `e + 1`;
                 `ring_add (adic_completion_ring (ring_of_integers (k:A ring))
                     P) (ring_1 (adic_completion_ring (ring_of_integers k) P))
                     c`]
    PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ASM_REWRITE_TAC[ARITH_RULE `e < e + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit (adic_completion_ring (ring_of_integers (k:A ring))
      P) v` ASSUME_TAC THENL
   [UNDISCH_TAC `v IN principal_units (adic_completion_ring (ring_of_integers
       (k:A ring)) P) (ideal_generated (adic_completion_ring (ring_of_integers
       k) P) (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)) (e +
       1)` THEN
    SIMP_TAC[principal_units; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `v IN ring_carrier (adic_completion_ring (ring_of_integers (k:A
      ring)) P)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `ring_fractionate (adic_completion_ring (ring_of_integers (k:A
      ring)) P) {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
      a} v` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring (adic_completion_ring (ring_of_integers (k:A ring))
       P)) (ring_fractionate (adic_completion_ring (ring_of_integers k) P) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) P) a} v)
       (ring_fractionate (adic_completion_ring (ring_of_integers k) P) {a |
       ring_regular (adic_completion_ring (ring_of_integers k) P) a} v) =
    ring_fractionate (adic_completion_ring (ring_of_integers k) P) {a |
        ring_regular (adic_completion_ring (ring_of_integers k) P) a} (ring_add
        (adic_completion_ring (ring_of_integers k) P) (ring_1
        (adic_completion_ring (ring_of_integers k) P)) c)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_pow")) (lhs(concl th)))) THEN
    ASM_SIMP_TAC[RING_POW_2] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P) {a
       | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
       (ring_add (adic_completion_ring (ring_of_integers k) P) (ring_1
       (adic_completion_ring (ring_of_integers k) P)) c) =
    ring_add (fraction_ring (adic_completion_ring (ring_of_integers k) P))
        (ring_1 (fraction_ring (adic_completion_ring (ring_of_integers k) P)))
        (ring_fractionate (adic_completion_ring (ring_of_integers k) P) {a |
        ring_regular (adic_completion_ring (ring_of_integers k) P) a} c)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_1; RING_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "ring_sub")) (lhs(concl th)))) THEN
  MATCH_MP_TAC WFIB_RING_ADD_SUB_CANCEL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The standard local character has absolute value 1 and level >= 0.         *)
(* ------------------------------------------------------------------------- *)

let WFIB_LOCAL_ADELE_IN_CARRIER =
  let lemma = prove
   (`!r:A ring. ring_0(fraction_ring r) IN
                IMAGE (ring_fractionate r {a | ring_regular r a})
                      (ring_carrier r)`,
    GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_0(r:A ring)` THEN REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `{a | ring_regular (r:A ring) a}`]
      RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])) in
  prove
   (`!(k:A ring) p y.
        prime_ideal (ring_of_integers k) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\
        y IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) p))
        ==> (ring_0(infinite_adele_ring k),
             RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0(ring_of_integers k)})}
              (\P. if P = p then y
                   else ring_0(fraction_ring(adic_completion_ring
                                 (ring_of_integers k) P))))
            IN ring_carrier(adele_ring k)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:A->bool}` THEN
      REWRITE_TAC[FINITE_SING; SUBSET; IN_SING] THEN
      X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_CASES_TAC `P:A->bool = p` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[lemma]]);;

let WFIB_STANDARD_LOCAL_CHARACTER_NORM = prove
 (`!(k:A ring) P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ x IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P))
        ==> norm(standard_local_character k P x) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[standard_local_character] THEN
  MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
  EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_STANDARD] THEN
  MATCH_MP_TAC WFIB_LOCAL_ADELE_IN_CARRIER THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let WFIB_STANDARD_LOCAL_CHARACTER_LEVEL_POS = prove
 (`!(k:A ring) P p0.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\
        p0 IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ adic_completion_abs (ring_of_integers
            k) P p0 = inv(&(ideal_norm (ring_of_integers k) P):real)
        ==> &0 <= additive_character_level (fraction_ring (adic_completion_ring
            (ring_of_integers k) P),adic_completion_abs (ring_of_integers k)
            P,p0)
                    (standard_local_character k P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [1; 3; 10] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_integers (k:A ring)`; `P:A->bool`;
      `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `adic_completion_abs (ring_of_integers (k:A ring)) P`;
                 `p0:((num->A->bool)#(num->A->bool)->bool)`]
                     ADIC_COMPLETION_FIELD_STANDARD_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_abs]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(el 9 (CONJUNCTS th)) THEN REWRITE_TAC[el 10 (CONJUNCTS th)]) THEN
  ABBREV_TAC
   `lev = additive_character_level (fraction_ring (adic_completion_ring
       (ring_of_integers (k:A ring)) P),adic_completion_abs (ring_of_integers
       k) P,p0)
            (standard_local_character k P)` THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; INT_NOT_LE] THEN DISCH_TAC THEN
  X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)` THEN
  REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
  MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&(ideal_norm (ring_of_integers (k:A ring)) P):real) zpow (lev +
      &1)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(&(ideal_norm (ring_of_integers (k:A ring)) P):real)`; `lev +
      &1:int`; `&0:int`]
    REAL_ZPOW_MONO) THEN
  REWRITE_TAC[REAL_ZPOW_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of weil_datum on the field K_P, its Haar measure and its      *)
(* character (W1, W2, W3).                                                   *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_DATUM = prove
 (`!(k:A ring) P p0.
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\
        p0 IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ adic_completion_abs (ring_of_integers
            k) P p0 = inv(&(ideal_norm (ring_of_integers k) P):real)
        ==> field (fraction_ring (adic_completion_ring (ring_of_integers k) P))
            /\
            nonarchimedean_absolute_value (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) (adic_completion_abs (ring_of_integers
                k) P) /\
            p0 IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) /\
            &0 < adic_completion_abs (ring_of_integers k) P p0 /\
                adic_completion_abs (ring_of_integers k) P p0 < &1 /\
            (!x. x IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) /\ ~(x = ring_0 (fraction_ring
                (adic_completion_ring (ring_of_integers k) P)))
                 ==> ?j:int. adic_completion_abs (ring_of_integers k) P x =
                     adic_completion_abs (ring_of_integers k) P p0 zpow j) /\
            (!r. compact_in (mtopology(absolute_value_metric (fraction_ring
                (adic_completion_ring (ring_of_integers k) P))
                (adic_completion_abs (ring_of_integers k) P)))
                            {x | x IN ring_carrier (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                                /\ (adic_completion_abs (ring_of_integers k) P)
                                x <= r}) /\
            (?mk. haar_measure (ring_additive_group (fraction_ring
                (adic_completion_ring (ring_of_integers k) P)))
                               (mtopology(absolute_value_metric (fraction_ring
                                   (adic_completion_ring (ring_of_integers k)
                                   P)) (adic_completion_abs (ring_of_integers
                                   k) P)))
                               mk /\
                  !a s. a IN ring_carrier (fraction_ring (adic_completion_ring
                      (ring_of_integers k) P)) /\ ~(a = ring_0 (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))) /\
                        s IN measure_finite mk
                        ==> IMAGE (ring_mul (fraction_ring
                            (adic_completion_ring (ring_of_integers k) P)) a) s
                            IN measure_finite mk /\
                            measure_value mk (IMAGE (ring_mul (fraction_ring
                                (adic_completion_ring (ring_of_integers k) P))
                                a) s) =
                            adic_completion_abs (ring_of_integers k) P a *
                                measure_value mk s) /\
            (!x y. x IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) /\ y IN ring_carrier (fraction_ring
                (adic_completion_ring (ring_of_integers k) P))
                   ==> standard_local_character k P (ring_add (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)) x y) =
                       standard_local_character k P x *
                       standard_local_character k P y) /\
            (!x. x IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P))
                 ==> norm(standard_local_character k P x) = &1) /\
            (!x. x IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) /\
                 adic_completion_abs (ring_of_integers k) P x <=
                     inv(adic_completion_abs (ring_of_integers k) P p0) zpow
                   additive_character_level (fraction_ring
                       (adic_completion_ring (ring_of_integers k)
                       P),adic_completion_abs (ring_of_integers k) P,p0)
                     (standard_local_character k P)
                 ==> standard_local_character k P x = Cx(&1)) /\
            (?x. x IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) /\
                 adic_completion_abs (ring_of_integers k) P x <=
                     inv(adic_completion_abs (ring_of_integers k) P p0) zpow
                   (additive_character_level (fraction_ring
                       (adic_completion_ring (ring_of_integers k)
                       P),adic_completion_abs (ring_of_integers k) P,p0)
                      (standard_local_character k P) + &1) /\
                 ~(standard_local_character k P x = Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0 (ring_of_integers (k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_of_integers (k:A ring)`; `P:A->bool`;
      `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `adic_completion_abs (ring_of_integers (k:A ring)) P`;
                 `p0:((num->A->bool)#(num->A->bool)->bool)`]
                     ADIC_COMPLETION_FIELD_STANDARD_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_abs]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    is_var(rand(lhs(concl th))) &&
    fst(dest_var(rand(lhs(concl th)))) = "p0")) THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun i -> ASSUME_TAC(el i cs)) [0; 1; 2; 3; 4; 5; 6; 7; 8; 9])
        THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_HAAR_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `mk:((num->A->bool)#(num->A->bool)->bool) measure_space` THEN
        DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
        `mk:((num->A->bool)#(num->A->bool)->bool) measure_space`;
                   `a:((num->A->bool)#(num->A->bool)->bool)`;
                       `s:((num->A->bool)#(num->A->bool)->bool)->bool`]
      WFIB_COMPLETION_HAAR_SCALE) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    MATCH_MP_TAC WFIB_STANDARD_LOCAL_CHARACTER_NORM THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* A prime Q of m over P: the completion M_Q over K_P.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The embedding of K_P in M_Q: the facts used below in one statement.       *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_EXTENSION = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q
        ==> dedekind_domain (ring_of_integers k) /\ dedekind_domain
            (ring_of_integers m) /\
            ring_monomorphism (ring_of_integers k,ring_of_integers m) h /\
            ~(Q = {ring_0 m}) /\ ~(Q = {ring_0 (ring_of_integers m)}) /\
            ~(P = {ring_0 (ring_of_integers k)}) /\
            {x | x IN ring_carrier (ring_of_integers k) /\ h x IN Q} = P /\
            ~(ramification_index (ring_of_integers k,ring_of_integers m) h Q =
                0) /\ ~(residue_degree (ring_of_integers k,ring_of_integers m)
                h Q = 0) /\ ~((ramification_index (ring_of_integers
                k,ring_of_integers m) h Q * residue_degree (ring_of_integers
                k,ring_of_integers m) h Q) = 0) /\
            field (fraction_ring (adic_completion_ring (ring_of_integers k) P))
                /\ field (fraction_ring (adic_completion_ring (ring_of_integers
                m) Q)) /\
            ring_monomorphism (fraction_ring (adic_completion_ring
                (ring_of_integers k) P),fraction_ring (adic_completion_ring
                (ring_of_integers m) Q)) (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers m) h P Q) /\
            ring_homomorphism (fraction_ring (adic_completion_ring
                (ring_of_integers k) P),fraction_ring (adic_completion_ring
                (ring_of_integers m) Q)) (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers m) h P Q) /\
            (&(ideal_norm (ring_of_integers m) Q):real) = (&(ideal_norm
                (ring_of_integers k) P):real) pow residue_degree
                (ring_of_integers k,ring_of_integers m) h Q /\
            ring_homomorphism (adic_completion_ring (ring_of_integers k)
                P,adic_completion_ring (ring_of_integers m) Q)
                (adic_completion_ring_hom (ring_of_integers m) Q h) /\
            ring_homomorphism (adic_completion_ring (ring_of_integers m)
                Q,fraction_ring (adic_completion_ring (ring_of_integers m) Q))
                (ring_fractionate (adic_completion_ring (ring_of_integers m) Q)
                {a | ring_regular (adic_completion_ring (ring_of_integers m) Q)
                a}) /\
            (!c. c IN ring_carrier (adic_completion_ring (ring_of_integers k)
                P) ==> adic_completion_field_hom (ring_of_integers
                k,ring_of_integers m) h P Q (ring_fractionate
                (adic_completion_ring (ring_of_integers k) P) {a | ring_regular
                (adic_completion_ring (ring_of_integers k) P) a} c) =
                ring_fractionate (adic_completion_ring (ring_of_integers m) Q)
                {a | ring_regular (adic_completion_ring (ring_of_integers m) Q)
                a} (adic_completion_ring_hom (ring_of_integers m) Q h c)) /\
            (?b. free_basis (adic_completion_ring (ring_of_integers k)
                P,adic_completion_ring (ring_of_integers m) Q)
                (adic_completion_ring_hom (ring_of_integers m) Q h)
                (ramification_index (ring_of_integers k,ring_of_integers m) h Q
                * residue_degree (ring_of_integers k,ring_of_integers m) h Q) b
                /\
                 free_basis (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P),fraction_ring
                     (adic_completion_ring (ring_of_integers m) Q))
                     (adic_completion_field_hom (ring_of_integers
                     k,ring_of_integers m) h P Q) (ramification_index
                     (ring_of_integers k,ring_of_integers m) h Q *
                     residue_degree (ring_of_integers k,ring_of_integers m) h
                     Q) (ring_fractionate (adic_completion_ring
                     (ring_of_integers m) Q) {a | ring_regular
                     (adic_completion_ring (ring_of_integers m) Q) a} o b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) [0; 1; 2] THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) [0; 1; 2; 3; 5; 6; 7] THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [5] THEN
  WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
    [2; 5] THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism (ring_of_integers (k:A ring),ring_of_integers
       (m:B ring)) (h:A->B)`)) THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism (fraction_ring (adic_completion_ring
       (ring_of_integers (k:A ring)) P),fraction_ring (adic_completion_ring
       (ring_of_integers (m:B ring)) Q)) (adic_completion_field_hom
       (ring_of_integers k,ring_of_integers m) (h:A->B) P Q)`)) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_of_integers (m:B ring)`;
      `h:A->B`; `Q:B->bool`]
    IDEAL_NORM_RESIDUE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_OF_NUM_POW] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_of_integers (m:B ring)`;
      `h:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_HOMOMORPHISM_ADIC_COMPLETION_RING_HOM) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`ring_of_integers (m:B ring)`; `Q:B->bool`]
      DEDEKIND_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `adic_completion_ring (ring_of_integers (k:A ring)) P`
      FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  MP_TAC(ISPEC `adic_completion_ring (ring_of_integers (m:B ring)) Q`
      FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(el 1 (CONJUNCTS(REWRITE_RULE[field_of_fractions] th)))) THEN
  DISCH_TAC THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism (adic_completion_ring (ring_of_integers (m:B
       ring)) Q,fraction_ring (adic_completion_ring (ring_of_integers m) Q))
       (ring_fractionate (adic_completion_ring (ring_of_integers m) Q) {a |
       ring_regular (adic_completion_ring (ring_of_integers m) Q) a})`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_of_integers (m:B ring)`;
      `h:A->B`; `Q:B->bool`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `q /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [EXISTS_TAC `b:num->num->B->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (adic_completion_ring (ring_of_integers (k:A
      ring)) P,adic_completion_ring (ring_of_integers (m:B ring)) Q)
      (adic_completion_ring_hom (ring_of_integers m) Q (h:A->B))` ASSUME_TAC
      THENL
   [MATCH_MP_TAC FREE_BASIS_MONOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`(ramification_index (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) Q * residue_degree
        (ring_of_integers k,ring_of_integers m) h Q)`; `b:num->num->B->bool`]
        THEN
    ASM_REWRITE_TAC[MULT_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
      `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`;
      `fraction_ring (adic_completion_ring (ring_of_integers (m:B ring)) Q)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (m:B ring)) Q)
      {a | ring_regular (adic_completion_ring (ring_of_integers m) Q) a} o
      adic_completion_ring_hom (ring_of_integers m) Q (h:A->B)`]
    FRACTION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[GSYM adic_completion_field_hom; o_THM] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `adic_completion_ring (ring_of_integers (m:B ring)) Q` THEN
        ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The absolute value of the norm and of the image of K_P, the trace of      *)
(* an integer.                                                               *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_ABS_NORM = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q /\ y IN
            ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
            m) Q))
        ==> adic_completion_abs (ring_of_integers k) P (algebra_norm
            (fraction_ring (adic_completion_ring (ring_of_integers k)
            P),fraction_ring (adic_completion_ring (ring_of_integers m) Q))
            (adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
            h P Q) y) = adic_completion_abs (ring_of_integers m) Q y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [9; 10; 11; 13; 14; 18] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `0 < (ramification_index (ring_of_integers (k:A
      ring),ring_of_integers (m:B ring)) (h:A->B) Q * residue_degree
      (ring_of_integers k,ring_of_integers m) h Q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  ASM_CASES_TAC `y = ring_0 (fraction_ring (adic_completion_ring
      (ring_of_integers (m:B ring)) Q))` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `algebra_norm (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P),fraction_ring (adic_completion_ring
        (ring_of_integers (m:B ring)) Q)) (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers m) (h:A->B) P Q) (ring_0
        (fraction_ring (adic_completion_ring (ring_of_integers m) Q))) = ring_0
        (fraction_ring (adic_completion_ring (ring_of_integers k) P))`
        SUBST1_TAC THENL
     [MATCH_MP_TAC ALGEBRA_NORM_0_FREE_BASIS THEN
      MAP_EVERY EXISTS_TAC [`(ramification_index (ring_of_integers (k:A
          ring),ring_of_integers (m:B ring)) (h:A->B) Q * residue_degree
          (ring_of_integers k,ring_of_integers m) h Q)`; `ring_fractionate
          (adic_completion_ring (ring_of_integers (m:B ring)) Q) {a |
          ring_regular (adic_completion_ring (ring_of_integers m) Q) a} o
          (b:num->num->B->bool)`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ADIC_COMPLETION_ABS_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(algebra_norm (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P),fraction_ring (adic_completion_ring
      (ring_of_integers (m:B ring)) Q)) (adic_completion_field_hom
      (ring_of_integers k,ring_of_integers m) (h:A->B) P Q) y = ring_0
      (fraction_ring (adic_completion_ring (ring_of_integers k) P)))`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
       ring),ring_of_integers (m:B ring)) (h:A->B) P Q`; `fraction_ring
       (adic_completion_ring (ring_of_integers (k:A ring)) P)`; `fraction_ring
       (adic_completion_ring (ring_of_integers (m:B ring)) Q)`;
       `(ramification_index (ring_of_integers (k:A ring),ring_of_integers (m:B
       ring)) (h:A->B) Q * residue_degree (ring_of_integers k,ring_of_integers
       m) h Q)`;
                   `ring_fractionate (adic_completion_ring (ring_of_integers
                       (m:B ring)) Q) {a | ring_regular (adic_completion_ring
                       (ring_of_integers m) Q) a} o (b:num->num->B->bool)`;
                       `y:((num->B->bool)#(num->B->bool)->bool)`]
      ALGEBRA_NORM_EQ_0_FREE_BASIS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADIC_COMPLETION_ABS_NONZERO] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                 `y:((num->B->bool)#(num->B->bool)->bool)`]
    NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_ZPOW_NUM; REAL_ZPOW_ZPOW] THEN
  AP_TERM_TAC THEN REWRITE_TAC[INT_MUL_RNEG]);;

let WFIB_COMPLETION_ABS_HOM = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q a.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q /\ a IN
            ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
            k) P))
        ==> adic_completion_abs (ring_of_integers m) Q
            (adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
            h P Q a) = adic_completion_abs (ring_of_integers k) P a pow
            (ramification_index (ring_of_integers k,ring_of_integers m) h Q *
            residue_degree (ring_of_integers k,ring_of_integers m) h Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [10; 13; 18] THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [7] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->num->B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (m:B ring)) (h:A->B) P Q a IN ring_carrier
      (fraction_ring (adic_completion_ring (ring_of_integers m) Q))` ASSUME_TAC
      THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                 `adic_completion_field_hom (ring_of_integers (k:A
                     ring),ring_of_integers (m:B ring)) (h:A->B) P Q a`]
                     WFIB_COMPLETION_ABS_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (m:B ring)) (h:A->B) P Q`; `fraction_ring
      (adic_completion_ring (ring_of_integers (k:A ring)) P)`; `fraction_ring
      (adic_completion_ring (ring_of_integers (m:B ring)) Q)`;
      `(ramification_index (ring_of_integers (k:A ring),ring_of_integers (m:B
      ring)) (h:A->B) Q * residue_degree (ring_of_integers k,ring_of_integers
      m) h Q)`;
                 `ring_fractionate (adic_completion_ring (ring_of_integers (m:B
                     ring)) Q) {a | ring_regular (adic_completion_ring
                     (ring_of_integers m) Q) a} o (b:num->num->B->bool)`;
                     `a:((num->A->bool)#(num->A->bool)->bool)`]
    ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

let WFIB_COMPLETION_ABS_HOM_LE_1 = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q a.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q /\ a IN
            ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
            k) P)) /\ adic_completion_abs (ring_of_integers k) P a <= &1
        ==> adic_completion_abs (ring_of_integers m) Q
            (adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
            h P Q a) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                 `a:((num->A->bool)#(num->A->bool)->bool)`]
                     WFIB_COMPLETION_ABS_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC REAL_POW_1_LE THEN
  ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_POS]);;

let WFIB_COMPLETION_TRACE_INTEGRAL = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q y.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q /\ y IN
            ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
            m) Q)) /\ adic_completion_abs (ring_of_integers m) Q y <= &1
        ==> adic_completion_abs (ring_of_integers k) P (algebra_trace
            (fraction_ring (adic_completion_ring (ring_of_integers k)
            P),fraction_ring (adic_completion_ring (ring_of_integers m) Q))
            (adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
            h P Q) y) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [0; 1; 2; 3; 4; 5; 6; 8] THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [10] THEN
  WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
    [10] THEN
  SUBGOAL_THEN `y IN IMAGE (ring_fractionate (adic_completion_ring
      (ring_of_integers (m:B ring)) Q) {a | ring_regular (adic_completion_ring
      (ring_of_integers m) Q) a}) (ring_carrier (adic_completion_ring
      (ring_of_integers m) Q))` MP_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->B->bool`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_of_integers (m:B ring)`;
      `h:A->B`; `Q:B->bool`; `P:A->bool`;
                 `c:num->B->bool`]
    DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_fractionate (adic_completion_ring (ring_of_integers (k:A
      ring)) P) {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
      a} (algebra_trace (adic_completion_ring (ring_of_integers k)
      P,adic_completion_ring (ring_of_integers (m:B ring)) Q)
      (adic_completion_ring_hom (ring_of_integers m) Q (h:A->B)) c) IN IMAGE
      (ring_fractionate (adic_completion_ring (ring_of_integers k) P) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) P) a})
      (ring_carrier (adic_completion_ring (ring_of_integers k) P))` MP_TAC
      THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An integral basis of M_Q over K_P when e f = 2 (coordinate form).         *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_INTEGRAL_BASIS_2 = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q /\
            (ramification_index (ring_of_integers k,ring_of_integers m) h Q *
            residue_degree (ring_of_integers k,ring_of_integers m) h Q) = 2
        ==> ?b0 b1.
              b0 IN ring_carrier (fraction_ring (adic_completion_ring
                  (ring_of_integers m) Q)) /\ b1 IN ring_carrier (fraction_ring
                  (adic_completion_ring (ring_of_integers m) Q)) /\
              (!y. y IN ring_carrier (fraction_ring (adic_completion_ring
                  (ring_of_integers m) Q))
                   ==> ?a b. a IN ring_carrier (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)) /\
                             b IN ring_carrier (fraction_ring
                                 (adic_completion_ring (ring_of_integers k) P))
                                 /\
                             y = ring_add (fraction_ring (adic_completion_ring
                                 (ring_of_integers m) Q)) (ring_mul
                                 (fraction_ring (adic_completion_ring
                                 (ring_of_integers m) Q))
                                 (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers m) h P Q a) b0) (ring_mul
                                 (fraction_ring (adic_completion_ring
                                 (ring_of_integers m) Q))
                                 (adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers m) h P Q b) b1)) /\
              (!a b. a IN ring_carrier (fraction_ring (adic_completion_ring
                  (ring_of_integers k) P)) /\ b IN ring_carrier (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P)) /\
                     ring_add (fraction_ring (adic_completion_ring
                         (ring_of_integers m) Q)) (ring_mul (fraction_ring
                         (adic_completion_ring (ring_of_integers m) Q))
                         (adic_completion_field_hom (ring_of_integers
                         k,ring_of_integers m) h P Q a) b0) (ring_mul
                         (fraction_ring (adic_completion_ring (ring_of_integers
                         m) Q)) (adic_completion_field_hom (ring_of_integers
                         k,ring_of_integers m) h P Q b) b1) = ring_0
                         (fraction_ring (adic_completion_ring (ring_of_integers
                         m) Q))
                     ==> a = ring_0 (fraction_ring (adic_completion_ring
                         (ring_of_integers k) P)) /\ b = ring_0 (fraction_ring
                         (adic_completion_ring (ring_of_integers k) P))) /\
              (!a b. a IN ring_carrier (fraction_ring (adic_completion_ring
                  (ring_of_integers k) P)) /\ b IN ring_carrier (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P))
                     ==> (adic_completion_abs (ring_of_integers m) Q (ring_add
                         (fraction_ring (adic_completion_ring (ring_of_integers
                         m) Q)) (ring_mul (fraction_ring (adic_completion_ring
                         (ring_of_integers m) Q)) (adic_completion_field_hom
                         (ring_of_integers k,ring_of_integers m) h P Q a) b0)
                         (ring_mul (fraction_ring (adic_completion_ring
                         (ring_of_integers m) Q)) (adic_completion_field_hom
                         (ring_of_integers k,ring_of_integers m) h P Q b) b1))
                         <= &1 <=>
                          adic_completion_abs (ring_of_integers k) P a <= &1 /\
                              adic_completion_abs (ring_of_integers k) P b <=
                              &1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [3; 13; 15; 16; 17; 18] THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [10] THEN
  WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
    [6; 10] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->num->B->bool` MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
     [`adic_completion_ring_hom (ring_of_integers (m:B ring)) Q (h:A->B)`;
      `adic_completion_ring (ring_of_integers (k:A ring)) P`;
      `adic_completion_ring (ring_of_integers (m:B ring)) Q`;
      `b:num->num->B->bool`]
    FREE_BASIS_SIZE_2) THEN
  MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (m:B ring)) (h:A->B) P Q`;
      `fraction_ring (adic_completion_ring (ring_of_integers (k:A
      ring)) P)`; `fraction_ring (adic_completion_ring (ring_of_integers (m:B
      ring)) Q)`; `ring_fractionate
      (adic_completion_ring (ring_of_integers (m:B ring)) Q) {a | ring_regular
      (adic_completion_ring (ring_of_integers m) Q) a} o
      (b:num->num->B->bool)`]
    FREE_BASIS_SIZE_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "rspan") (K ALL_TAC))))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "kspan") (LABEL_TAC "kind"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_fractionate (adic_completion_ring (ring_of_integers (m:B ring)) Q) {a
       | ring_regular (adic_completion_ring (ring_of_integers m) Q) a}
       ((b:num->num->B->bool) 0)`; `ring_fractionate (adic_completion_ring
       (ring_of_integers (m:B ring)) Q) {a | ring_regular (adic_completion_ring
       (ring_of_integers m) Q) a} ((b:num->num->B->bool) 1)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `adic_completion_abs (ring_of_integers (m:B ring)) Q (ring_fractionate
       (adic_completion_ring (ring_of_integers m) Q) {a | ring_regular
       (adic_completion_ring (ring_of_integers m) Q) a} ((b:num->num->B->bool)
       0)) <= &1 /\
    adic_completion_abs (ring_of_integers m) Q (ring_fractionate
        (adic_completion_ring (ring_of_integers m) Q) {a | ring_regular
        (adic_completion_ring (ring_of_integers m) Q) a} ((b:num->num->B->bool)
        1)) <= &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_fractionate (adic_completion_ring (ring_of_integers (m:B ring)) Q)
         {a | ring_regular (adic_completion_ring (ring_of_integers m) Q) a}
         ((b:num->num->B->bool) 0) IN IMAGE (ring_fractionate
         (adic_completion_ring (ring_of_integers m) Q) {a | ring_regular
         (adic_completion_ring (ring_of_integers m) Q) a}) (ring_carrier
         (adic_completion_ring (ring_of_integers m) Q)) /\
      ring_fractionate (adic_completion_ring (ring_of_integers m) Q) {a |
          ring_regular (adic_completion_ring (ring_of_integers m) Q) a}
          ((b:num->num->B->bool) 1) IN IMAGE (ring_fractionate
          (adic_completion_ring (ring_of_integers m) Q) {a | ring_regular
          (adic_completion_ring (ring_of_integers m) Q) a}) (ring_carrier
          (adic_completion_ring (ring_of_integers m) Q))`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:((num->A->bool)#(num->A->bool)->bool)`;
      `c:((num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
       (m:B ring)) (h:A->B) P Q a IN ring_carrier (fraction_ring
       (adic_completion_ring (ring_of_integers m) Q)) /\
       adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P Q
       c IN ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
       m) Q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    ABBREV_TAC
     `y = ring_add (fraction_ring (adic_completion_ring (ring_of_integers (m:B
         ring)) Q)) (ring_mul (fraction_ring (adic_completion_ring
         (ring_of_integers m) Q)) (adic_completion_field_hom (ring_of_integers
         (k:A ring),ring_of_integers m) (h:A->B) P Q a) (ring_fractionate
         (adic_completion_ring (ring_of_integers m) Q) {a | ring_regular
         (adic_completion_ring (ring_of_integers m) Q) a}
         ((b:num->num->B->bool) 0))) (ring_mul (fraction_ring
         (adic_completion_ring (ring_of_integers m) Q))
         (adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P
         Q c) (ring_fractionate (adic_completion_ring (ring_of_integers m) Q)
         {a | ring_regular (adic_completion_ring (ring_of_integers m) Q) a} (b
         1)))` THEN
    SUBGOAL_THEN `y IN IMAGE (ring_fractionate (adic_completion_ring
        (ring_of_integers (m:B ring)) Q) {a | ring_regular
        (adic_completion_ring (ring_of_integers m) Q) a}) (ring_carrier
        (adic_completion_ring (ring_of_integers m) Q))` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "y" THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num->B->bool` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "rspan" (MP_TAC o SPEC `d:num->B->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:num->A->bool`
     (X_CHOOSE_THEN `c1:num->A->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_fractionate (adic_completion_ring (ring_of_integers (k:A
        ring)) P) {a | ring_regular (adic_completion_ring (ring_of_integers k)
        P) a} c0 IN IMAGE (ring_fractionate (adic_completion_ring
        (ring_of_integers k) P) {a | ring_regular (adic_completion_ring
        (ring_of_integers k) P) a}) (ring_carrier (adic_completion_ring
        (ring_of_integers k) P)) /\ ring_fractionate (adic_completion_ring
        (ring_of_integers k) P) {a | ring_regular (adic_completion_ring
        (ring_of_integers k) P) a} c1 IN IMAGE (ring_fractionate
        (adic_completion_ring (ring_of_integers k) P) {a | ring_regular
        (adic_completion_ring (ring_of_integers k) P) a}) (ring_carrier
        (adic_completion_ring (ring_of_integers k) P))` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
         `fraction_ring (adic_completion_ring (ring_of_integers (m:B ring))
         Q)`; `adic_completion_field_hom (ring_of_integers (k:A
         ring),ring_of_integers (m:B ring)) (h:A->B) P Q`; `ring_fractionate
         (adic_completion_ring (ring_of_integers (m:B ring)) Q) {a |
         ring_regular (adic_completion_ring (ring_of_integers m) Q) a}
         ((b:num->num->B->bool) 0)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (m:B ring)) Q)
          {a | ring_regular (adic_completion_ring (ring_of_integers m) Q) a}
          ((b:num->num->B->bool) 1)`;
          `a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
          {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
          c0`; `ring_fractionate (adic_completion_ring (ring_of_integers (k:A
          ring)) P) {a | ring_regular (adic_completion_ring (ring_of_integers
          k) P) a} c1`] WFIB_BASIS_2_UNIQUE) THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN(fun th -> ASM_REWRITE_TAC[th])] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `adic_completion_ring_hom (ring_of_integers (m:B ring)) Q (h:A->B) c0 IN
         ring_carrier (adic_completion_ring (ring_of_integers m) Q) /\
         adic_completion_ring_hom (ring_of_integers m) Q h c1 IN ring_carrier
         (adic_completion_ring (ring_of_integers m) Q)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ASSUME `ring_homomorphism (adic_completion_ring (ring_of_integers
        (m:B ring)) Q,fraction_ring (adic_completion_ring (ring_of_integers m)
        Q)) (ring_fractionate (adic_completion_ring (ring_of_integers m) Q) {a
        | ring_regular (adic_completion_ring (ring_of_integers m) Q) a})`) THEN
    REWRITE_TAC[ring_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL];
    STRIP_TAC THEN
    MATCH_MP_TAC WFIB_NONARCHIMEDEAN_LINCOMB_LE_1 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC WFIB_COMPLETION_ABS_HOM_LE_1 THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The case e f = 1: K_P -> M_Q is onto.                                     *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_DEGREE_1 = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q /\
            (ramification_index (ring_of_integers k,ring_of_integers m) h Q *
            residue_degree (ring_of_integers k,ring_of_integers m) h Q) = 1
        ==> (!y. y IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q))
                 ==> ?a. a IN ring_carrier (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P)) /\ y = adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers m) h P Q a) /\
            (!a. a IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P))
                 ==> algebra_norm (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P),fraction_ring
                     (adic_completion_ring (ring_of_integers m) Q))
                     (adic_completion_field_hom (ring_of_integers
                     k,ring_of_integers m) h P Q) (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers m) h P Q a) = a /\
                     algebra_trace (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P),fraction_ring
                     (adic_completion_ring (ring_of_integers m) Q))
                     (adic_completion_field_hom (ring_of_integers
                     k,ring_of_integers m) h P Q) (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers m) h P Q a) = a /\
                     adic_completion_abs (ring_of_integers m) Q
                         (adic_completion_field_hom (ring_of_integers
                         k,ring_of_integers m) h P Q a) = adic_completion_abs
                         (ring_of_integers k) P a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [10; 11; 13; 18] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->num->B->bool`
   (MP_TAC o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
       ring),ring_of_integers (m:B ring)) (h:A->B) P Q`;
       `fraction_ring (adic_completion_ring (ring_of_integers (k:A
       ring)) P)`; `fraction_ring (adic_completion_ring (ring_of_integers (m:B
       ring)) Q)`; `ring_fractionate
       (adic_completion_ring (ring_of_integers (m:B ring)) Q) {a | ring_regular
       (adic_completion_ring (ring_of_integers m) Q) a} o
       (b:num->num->B->bool)`]
      FREE_BASIS_SIZE_1) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    ABBREV_TAC `u = ring_fractionate (adic_completion_ring (ring_of_integers
        (m:B ring)) Q) {a | ring_regular (adic_completion_ring
        (ring_of_integers m) Q) a} ((b:num->num->B->bool) 0)` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "span") (K ALL_TAC))) THEN
    USE_THEN "span" (MP_TAC o SPEC `ring_1 (fraction_ring (adic_completion_ring
        (ring_of_integers (m:B ring)) Q))`) THEN
    REWRITE_TAC[RING_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((num->A->bool)#(num->A->bool)->bool)`
        STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q c IN ring_carrier
        (fraction_ring (adic_completion_ring (ring_of_integers m) Q))`
        ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~(c = ring_0 (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P)))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_1 (fraction_ring (adic_completion_ring
          (ring_of_integers (m:B ring)) Q)) = ring_mul (fraction_ring
          (adic_completion_ring (ring_of_integers m) Q))
          (adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers m) (h:A->B) P Q (ring_0 (fraction_ring
          (adic_completion_ring (ring_of_integers k) P)))) u` THEN
      SUBGOAL_THEN `adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (m:B ring)) (h:A->B) P Q (ring_0
          (fraction_ring (adic_completion_ring (ring_of_integers k) P))) =
          ring_0 (fraction_ring (adic_completion_ring (ring_of_integers m) Q))`
          SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P)) c` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN `u = adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q (ring_inv
        (fraction_ring (adic_completion_ring (ring_of_integers k) P)) c)`
        SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers
         (m:B ring)) Q)`; `adic_completion_field_hom (ring_of_integers (k:A
         ring),ring_of_integers (m:B ring)) (h:A->B) P Q c`;
         `u:((num->B->bool)#(num->B->bool)->bool)`] RING_RINV_UNIQUE) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_INV];
      ALL_TAC] THEN
    X_GEN_TAC `y:((num->B->bool)#(num->B->bool)->bool)` THEN DISCH_TAC THEN
    WFIB_LABEL_MP_TAC "span" [`y:((num->B->bool)#(num->B->bool)->bool)`] []
        THEN
    DISCH_THEN(X_CHOOSE_THEN `a:((num->A->bool)#(num->A->bool)->bool)`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul (fraction_ring (adic_completion_ring (ring_of_integers
        (k:A ring)) P)) a (ring_inv (fraction_ring (adic_completion_ring
        (ring_of_integers k) P)) c)` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers (k:A
        ring)) P)`; `fraction_ring (adic_completion_ring (ring_of_integers (m:B
        ring)) Q)`; `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q`]
        RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_INV]);
    X_GEN_TAC `a:((num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q`; `fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) P)`; `fraction_ring
        (adic_completion_ring (ring_of_integers (m:B ring)) Q)`; `1`;
                   `ring_fractionate (adic_completion_ring (ring_of_integers
                       (m:B ring)) Q) {a | ring_regular (adic_completion_ring
                       (ring_of_integers m) Q) a} o (b:num->num->B->bool)`;
                       `a:((num->A->bool)#(num->A->bool)->bool)`]
      ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_OF_NUM_1; RING_MUL_LID; RING_POW_1] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`; `a:((num->A->bool)#(num->A->bool)->bool)`]
                       WFIB_COMPLETION_ABS_HOM) THEN
    ASM_REWRITE_TAC[REAL_POW_1]]);;

(* ------------------------------------------------------------------------- *)
(* The norm index 2 (the place where m / k is Galois enters): for            *)
(* e f = 2 the product of two units of K_P that are not norms from M_Q       *)
(* is a norm.                                                                *)
(* ------------------------------------------------------------------------- *)

let WFIB_COMPLETION_NORM_INDEX = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q a b.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q /\
        extension_degree (k,m) h = 2 /\ galois_extension (k,m) h /\
        (ramification_index (ring_of_integers k,ring_of_integers m) h Q *
            residue_degree (ring_of_integers k,ring_of_integers m) h Q) = 2 /\
        ring_unit (fraction_ring (adic_completion_ring (ring_of_integers k) P))
            a /\ ring_unit (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) b /\
        ~(a IN IMAGE (algebra_norm (fraction_ring (adic_completion_ring
            (ring_of_integers k) P),fraction_ring (adic_completion_ring
            (ring_of_integers m) Q)) (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers m) h P Q))
            (group_carrier(unit_group (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q))))) /\
        ~(b IN IMAGE (algebra_norm (fraction_ring (adic_completion_ring
            (ring_of_integers k) P),fraction_ring (adic_completion_ring
            (ring_of_integers m) Q)) (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers m) h P Q))
            (group_carrier(unit_group (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q)))))
        ==> ring_mul (fraction_ring (adic_completion_ring (ring_of_integers k)
            P)) a b IN
            IMAGE (algebra_norm (fraction_ring (adic_completion_ring
                (ring_of_integers k) P),fraction_ring (adic_completion_ring
                (ring_of_integers m) Q)) (adic_completion_field_hom
                (ring_of_integers k,ring_of_integers m) h P Q))
                (group_carrier(unit_group (fraction_ring (adic_completion_ring
                (ring_of_integers m) Q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [13] THEN
  ABBREV_TAC `d = decomposition_group (k:A ring,m:B ring) (h:A->B) Q` THEN
  SUBGOAL_THEN `FINITE(group_carrier (d:(B->B)group)) /\
                CARD(group_carrier d) = 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN CONJ_TAC THENL
     [REWRITE_TAC[DECOMPOSITION_GROUP] THEN
      MATCH_MP_TAC FINITE_RESTRICT THEN
      MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`]
        EXTENSION_DEGREE_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_HOMOMORPHISM_IMP_EXTENSION;
                   NUMBER_FIELD_IMP_FIELD; ARITH_EQ];
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `m:B ring`; `P:A->bool`;
                     `Q:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `d:(B->B)group` PRIME_ORDER_IMP_CYCLIC_GROUP) THEN
  ASM_REWRITE_TAC[PRIME_2; cyclic_group] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`; `t:B->B`;
    `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
        `fraction_ring (adic_completion_ring (ring_of_integers (m:B ring)) Q)`;
        `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q`]
   DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ABBREV_TAC `hh = IMAGE (algebra_norm (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P),fraction_ring (adic_completion_ring
      (ring_of_integers (m:B ring)) Q)) (adic_completion_field_hom
      (ring_of_integers k,ring_of_integers m) (h:A->B) P Q))
      (group_carrier(unit_group (fraction_ring (adic_completion_ring
      (ring_of_integers m) Q))))` THEN
  SUBGOAL_THEN `(hh:((num->A->bool)#(num->A->bool)->bool)->bool)
      normal_subgroup_of unit_group (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P))`
  ASSUME_TAC THENL
   [SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
    EXPAND_TAC "hh" THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group (fraction_ring (adic_completion_ring
        (ring_of_integers (m:B ring)) Q))` THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:((num->B->bool)#(num->B->bool)->bool)` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`; `y:((num->B->bool)#(num->B->bool)->bool)`]
        NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRA_NORM_MUL THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P))`;
      `hh:((num->A->bool)#(num->A->bool)->bool)->bool`;
      `a:((num->A->bool)#(num->A->bool)->bool)`;
      `b:((num->A->bool)#(num->A->bool)->bool)`]
    WFIB_QUOTIENT_GROUP_SIZE_2) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]);;

(* ========================================================================= *)
(* The completion fibre.                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The primes over P: one prime with e f = 2 or two primes with e f = 1.     *)
(* ------------------------------------------------------------------------- *)

let WFIB_PRIME_FIBRE_CASES = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k})
        ==> (?Q. prime_fibre (k,m) h P = {Q} /\ (ramification_index
            (ring_of_integers k,ring_of_integers m) h Q * residue_degree
            (ring_of_integers k,ring_of_integers m) h Q) = 2) \/
            (?Q1 Q2. ~(Q1 = Q2) /\ prime_fibre (k,m) h P = {Q1,Q2} /\
                     (ramification_index (ring_of_integers k,ring_of_integers
                         m) h Q1 * residue_degree (ring_of_integers
                         k,ring_of_integers m) h Q1) = 1 /\ (ramification_index
                         (ring_of_integers k,ring_of_integers m) h Q2 *
                         residue_degree (ring_of_integers k,ring_of_integers m)
                         h Q2) = 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\Q:B->bool. (ramification_index (ring_of_integers (k:A
      ring),ring_of_integers (m:B ring)) (h:A->B) Q * residue_degree
      (ring_of_integers k,ring_of_integers m) h Q)`; `prime_fibre (k:A ring,m:B
      ring) (h:A->B) P`] WFIB_NSUM_EQ_2) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[RING_OF_INTEGERS];
    X_GEN_TAC `Q:B->bool` THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_COMPLETION_EXTENSION) [9] THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`];
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
      NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; prime_fibre]]);;

(* ------------------------------------------------------------------------- *)
(* Elements of the fibre and their components.                               *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_HOM = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P.
        completion_fibre_hom (k,m) h P = \a. RESTRICTION (prime_fibre (k,m) h
            P) (\Q. adic_completion_field_hom (ring_of_integers
            k,ring_of_integers m) h P Q a)`,
  REWRITE_TAC[completion_fibre_hom; prime_fibre]);;

let WFIB_FIBRE_COMPONENT = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q.
        Q IN prime_fibre (k,m) h P
        ==> ring_0 (completion_fibre (k,m) h P) Q = ring_0 (fraction_ring
            (adic_completion_ring (ring_of_integers m) Q)) /\
            ring_1 (completion_fibre (k,m) h P) Q = ring_1 (fraction_ring
                (adic_completion_ring (ring_of_integers m) Q)) /\
            (!x y. ring_add (completion_fibre (k,m) h P) x y Q = ring_add
                (fraction_ring (adic_completion_ring (ring_of_integers m) Q))
                (x Q) (y Q)) /\
            (!x y. ring_mul (completion_fibre (k,m) h P) x y Q = ring_mul
                (fraction_ring (adic_completion_ring (ring_of_integers m) Q))
                (x Q) (y Q)) /\
            (!a. completion_fibre_hom (k,m) h P a Q = adic_completion_field_hom
                (ring_of_integers k,ring_of_integers m) h P Q a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; WFIB_FIBRE_HOM] THEN
  SIMP_TAC[WFIB_PRODUCT_RING_COMPONENT; RESTRICTION]);;

let WFIB_FIBRE_COMPONENT_IN_CARRIER = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q x.
        Q IN prime_fibre (k,m) h P /\ x IN ring_carrier (completion_fibre (k,m)
            h P)
        ==> x Q IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `Q:B->bool` o CONJUNCT2)) THEN
  ASM_REWRITE_TAC[]);;

let WFIB_FIBRE_EQ = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P x y.
        x IN ring_carrier (completion_fibre (k,m) h P) /\ y IN ring_carrier
            (completion_fibre (k,m) h P) /\
        (!Q. Q IN prime_fibre (k,m) h P ==> x Q = y Q)
        ==> x = y`,
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING] THEN
  SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS]);;

let WFIB_FIBRE_RESTRICTION = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P
     (y:(B->bool)->((num->B->bool)#(num->B->bool)->bool)).
        (!Q. Q IN prime_fibre (k,m) h P ==> y Q IN ring_carrier (fraction_ring
            (adic_completion_ring (ring_of_integers m) Q)))
        ==> RESTRICTION (prime_fibre (k,m) h P) y IN ring_carrier
            (completion_fibre (k,m) h P) /\
            (!Q. Q IN prime_fibre (k,m) h P ==> RESTRICTION (prime_fibre (k,m)
                h P) y Q = y Q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let WFIB_PRIME_FIBRE_MEMBER = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ Q IN
            prime_fibre (k,m) h P
        ==> number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_ideal (ring_of_integers m) Q /\ IMAGE h P SUBSET Q`,
  REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[]);;

let WFIB_FINITE_PRIME_FIBRE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> FINITE
            (prime_fibre (k,m) h P)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_PRIME_FIBRE THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Norm and trace of the fibre are the product and the sum of the local      *)
(* norms and traces; the absolute value of the norm; the integers.           *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_NORM_TRACE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ x IN
            ring_carrier (completion_fibre (k,m) h P)
        ==> algebra_norm (fraction_ring (adic_completion_ring (ring_of_integers
            k) P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P)
            x = ring_product (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) (prime_fibre (k,m) h P) (\Q. algebra_norm
            (fraction_ring (adic_completion_ring (ring_of_integers k)
            P),fraction_ring (adic_completion_ring (ring_of_integers m) Q))
            (adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
            h P Q) (x Q)) /\
            algebra_trace (fraction_ring (adic_completion_ring
                (ring_of_integers k) P),completion_fibre (k,m) h P)
                (completion_fibre_hom (k,m) h P) x = ring_sum (fraction_ring
                (adic_completion_ring (ring_of_integers k) P)) (prime_fibre
                (k,m) h P) (\Q. algebra_trace (fraction_ring
                (adic_completion_ring (ring_of_integers k) P),fraction_ring
                (adic_completion_ring (ring_of_integers m) Q))
                (adic_completion_field_hom (ring_of_integers k,ring_of_integers
                m) h P Q) (x Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
       `\Q:B->bool. fraction_ring (adic_completion_ring (ring_of_integers (m:B
       ring)) Q)`; `\Q:B->bool. adic_completion_field_hom (ring_of_integers
       (k:A ring),ring_of_integers (m:B ring)) (h:A->B) P Q`; `prime_fibre (k:A
       ring,m:B ring) (h:A->B) P`;
       `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
  REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE; GSYM WFIB_FIBRE_HOM] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[WFIB_FINITE_PRIME_FIBRE] THEN
  X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [13; 18] THEN
  ASM_SMT_TAC[]);;

let WFIB_FIBRE_ABS_NORM = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ x IN
            ring_carrier (completion_fibre (k,m) h P)
        ==> adic_completion_abs (ring_of_integers k) P (algebra_norm
            (fraction_ring (adic_completion_ring (ring_of_integers k)
            P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P) x)
            = product (prime_fibre (k,m) h P) (\Q. adic_completion_abs
            (ring_of_integers m) Q (x Q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
      `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
    WFIB_FIBRE_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [5; 7] THEN
  MP_TAC(ISPECL
   [`fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
       `adic_completion_abs (ring_of_integers (k:A ring)) P`; `\Q:B->bool.
       algebra_norm (fraction_ring (adic_completion_ring (ring_of_integers (k:A
       ring)) P),fraction_ring (adic_completion_ring (ring_of_integers (m:B
       ring)) Q)) (adic_completion_field_hom (ring_of_integers
       k,ring_of_integers m) (h:A->B) P Q)
       ((x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q)`; `prime_fibre
       (k:A ring,m:B ring) (h:A->B) P`]
   ABSOLUTE_VALUE_RING_PRODUCT) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; ALGEBRA_TRACE_NORM_IN_CARRIER;
               WFIB_FINITE_PRIME_FIBRE] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `Q:B->bool` THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC WFIB_COMPLETION_ABS_NORM THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC WFIB_FIBRE_COMPONENT_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

let WFIB_FIBRE_INTEGERS = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> cartesian_product (prime_fibre (k,m) h P) (\Q. IMAGE
            (ring_fractionate (adic_completion_ring (ring_of_integers m) Q) {a
            | ring_regular (adic_completion_ring (ring_of_integers m) Q) a})
            (ring_carrier (adic_completion_ring (ring_of_integers m) Q))) =
            {x | x IN ring_carrier (completion_fibre (k,m) h P) /\
                 !Q. Q IN (prime_fibre (k,m) h P) ==> (adic_completion_abs
                     (ring_of_integers m) Q) (x Q) <= &1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q y. Q IN prime_fibre (k:A ring,m:B ring) (h:A->B) P
          ==> (y IN IMAGE (ring_fractionate (adic_completion_ring
              (ring_of_integers m) Q) {a | ring_regular (adic_completion_ring
              (ring_of_integers m) Q) a}) (ring_carrier (adic_completion_ring
              (ring_of_integers m) Q)) <=> y IN ring_carrier (fraction_ring
              (adic_completion_ring (ring_of_integers m) Q)) /\
              adic_completion_abs (ring_of_integers m) Q y <= &1)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_COMPLETION_EXTENSION) [3] THEN
    WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
      [10] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; COMPLETION_FIBRE_PRIME_FIBRE;
              PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
  ASM_CASES_TAC `EXTENSIONAL (prime_fibre (k:A ring,m:B ring) (h:A->B) P)
      (x:((B->bool)->(num->B->bool)#(num->B->bool)->bool))` THEN
      ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The field case: one prime Q over P.                                       *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_FIELD_NORM_TRACE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_fibre (k,m) h P = {Q} /\ x IN ring_carrier (completion_fibre
            (k,m) h P)
        ==> algebra_norm (fraction_ring (adic_completion_ring (ring_of_integers
            k) P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P)
            x = algebra_norm (fraction_ring (adic_completion_ring
            (ring_of_integers k) P),fraction_ring (adic_completion_ring
            (ring_of_integers m) Q)) (adic_completion_field_hom
            (ring_of_integers k,ring_of_integers m) h P Q) (x Q) /\
            algebra_trace (fraction_ring (adic_completion_ring
            (ring_of_integers k) P),completion_fibre (k,m) h P)
            (completion_fibre_hom (k,m) h P) x = algebra_trace (fraction_ring
            (adic_completion_ring (ring_of_integers k) P),fraction_ring
            (adic_completion_ring (ring_of_integers m) Q))
            (adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
            h P Q) (x Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
      `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
    WFIB_FIBRE_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[WFIB_RING_SUM_PRODUCT_1; ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let WFIB_FIBRE_FIELD_NORM = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_fibre (k,m) h P = {Q}
        ==> (!x. x IN ring_carrier (completion_fibre (k,m) h P)
                 ==> adic_completion_abs (ring_of_integers k) P (algebra_norm
                     (fraction_ring (adic_completion_ring (ring_of_integers k)
                     P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m)
                     h P) x) = adic_completion_abs (ring_of_integers m) Q (x
                     Q)) /\
            (!x. x IN ring_carrier (completion_fibre (k,m) h P) /\ algebra_norm
                (fraction_ring (adic_completion_ring (ring_of_integers k)
                P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P)
                x = ring_0 (fraction_ring (adic_completion_ring
                (ring_of_integers k) P))
                 ==> x = ring_0 (completion_fibre (k,m) h P)) /\
            (!a. (?t. ring_unit (completion_fibre (k,m) h P) t /\ algebra_norm
                (fraction_ring (adic_completion_ring (ring_of_integers k)
                P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P)
                t = a) <=>
                 a IN IMAGE (algebra_norm (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P),fraction_ring
                     (adic_completion_ring (ring_of_integers m) Q))
                     (adic_completion_field_hom (ring_of_integers
                     k,ring_of_integers m) h P Q)) (group_carrier(unit_group
                     (fraction_ring (adic_completion_ring (ring_of_integers m)
                     Q)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Q:B->bool) IN prime_fibre (k:A ring,m:B ring) (h:A->B) P`
      ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [3; 11] THEN
  WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
    [7] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
       DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
                       WFIB_FIBRE_ABS_NORM) THEN
    ASM_REWRITE_TAC[PRODUCT_SING];
    DISCH_THEN(LABEL_TAC "abs")] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
       STRIP_TAC THEN
    WFIB_LABEL_MP_TAC "abs"
        [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] [] THEN
    ASM_REWRITE_TAC[ADIC_COMPLETION_ABS_0] THEN
    DISCH_THEN(ASSUME_TAC o SYM) THEN
    SUBGOAL_THEN `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q IN
        ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
        (m:B ring)) Q))` ASSUME_TAC THENL
     [MATCH_MP_TAC WFIB_FIBRE_COMPONENT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC WFIB_FIBRE_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[RING_0; IN_SING; FORALL_UNWIND_THM2] THEN
    ASM_SIMP_TAC[WFIB_FIBRE_COMPONENT] THEN
    MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers (m:B
        ring)) Q)`; `adic_completion_abs (ring_of_integers (m:B ring)) Q`;
        `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q`]
        ABSOLUTE_VALUE_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:((num->A->bool)#(num->A->bool)->bool)` THEN
  REWRITE_TAC[IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN
       `t:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC)
       THEN
    EXISTS_TAC `(t:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q` THEN
    SUBGOAL_THEN `t IN ring_carrier (completion_fibre (k:A ring,m:B ring)
        (h:A->B) P)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`;
                       `t:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
                       WFIB_FIBRE_FIELD_NORM_TRACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_unit (completion_fibre (k:A ring,m:B ring) (h:A->B) P) t`
        THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; RING_UNIT_PRODUCT_RING;
                IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_SING];
    DISCH_THEN(X_CHOOSE_THEN `y:((num->B->bool)#(num->B->bool)->bool)`
        STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `\q:B->bool. (y:((num->B->bool)#(num->B->bool)->bool))`]
                       WFIB_FIBRE_RESTRICTION) THEN
    ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; STRIP_TAC] THEN
    EXISTS_TAC `RESTRICTION {Q:B->bool} (\q:B->bool.
        (y:((num->B->bool)#(num->B->bool)->bool)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; RING_UNIT_PRODUCT_RING] THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_SING;
                      FORALL_UNWIND_THM2; IN_ELIM_THM];
      MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                     `Q:B->bool`;
                     `RESTRICTION {Q:B->bool} (\q:B->bool.
                         (y:((num->B->bool)#(num->B->bool)->bool)))`]
        WFIB_FIBRE_FIELD_NORM_TRACE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The split case: two primes Q1, Q2 over P, and the coordinates a1, a2      *)
(* of an element x of the fibre: x Q1 = hom1 a1, x Q2 = hom2 a2.             *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_SPLIT_COORDINATES = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q1 Q2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_fibre (k,m) h P = {Q1,Q2} /\ ~(Q1 = Q2) /\
        (ramification_index (ring_of_integers k,ring_of_integers m) h Q1 *
            residue_degree (ring_of_integers k,ring_of_integers m) h Q1) = 1 /\
            (ramification_index (ring_of_integers k,ring_of_integers m) h Q2 *
            residue_degree (ring_of_integers k,ring_of_integers m) h Q2) = 1
        ==> (!x. x IN ring_carrier (completion_fibre (k,m) h P)
                 ==> ?a1 a2. a1 IN ring_carrier (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)) /\
                             a2 IN ring_carrier (fraction_ring
                                 (adic_completion_ring (ring_of_integers k) P))
                                 /\
                             x Q1 = adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers m) h P Q1 a1 /\ x Q2 =
                                 adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers m) h P Q2 a2) /\
            (!a1 a2. a1 IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) /\ a2 IN ring_carrier (fraction_ring
                (adic_completion_ring (ring_of_integers k) P))
                     ==> ?x. x IN ring_carrier (completion_fibre (k,m) h P) /\
                             x Q1 = adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers m) h P Q1 a1 /\ x Q2 =
                                 adic_completion_field_hom (ring_of_integers
                                 k,ring_of_integers m) h P Q2 a2) /\
            (!x a1 a2.
                 x IN ring_carrier (completion_fibre (k,m) h P) /\
                 a1 IN ring_carrier (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P)) /\ a2 IN ring_carrier
                     (fraction_ring (adic_completion_ring (ring_of_integers k)
                     P)) /\
                 x Q1 = adic_completion_field_hom (ring_of_integers
                     k,ring_of_integers m) h P Q1 a1 /\ x Q2 =
                     adic_completion_field_hom (ring_of_integers
                     k,ring_of_integers m) h P Q2 a2
                 ==> algebra_norm (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P),completion_fibre (k,m) h P)
                     (completion_fibre_hom (k,m) h P) x = ring_mul
                     (fraction_ring (adic_completion_ring (ring_of_integers k)
                     P)) a1 a2 /\
                     algebra_trace (fraction_ring (adic_completion_ring
                         (ring_of_integers k) P),completion_fibre (k,m) h P)
                         (completion_fibre_hom (k,m) h P) x = ring_add
                         (fraction_ring (adic_completion_ring (ring_of_integers
                         k) P)) a1 a2 /\
                     adic_completion_abs (ring_of_integers m) Q1 (x Q1) =
                         adic_completion_abs (ring_of_integers k) P a1 /\
                     adic_completion_abs (ring_of_integers m) Q2 (x Q2) =
                         adic_completion_abs (ring_of_integers k) P a2) /\
            (!x y. x IN ring_carrier (completion_fibre (k,m) h P) /\ y IN
                ring_carrier (completion_fibre (k,m) h P) /\
                   x Q1 = y Q1 /\ x Q2 = y Q2
                   ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Q1:B->bool) IN prime_fibre (k:A ring,m:B ring) (h:A->B) P /\
      Q2 IN prime_fibre (k,m) h P` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Q2:B->bool = Q1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
    WFIB_COMPLETION_DEGREE_1) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
    WFIB_COMPLETION_DEGREE_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s2") (LABEL_TAC "d2")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "d1")) THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
      WFIB_COMPLETION_EXTENSION) [13] THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
      WFIB_COMPLETION_EXTENSION) [13] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
       DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q1 IN ring_carrier
         (fraction_ring (adic_completion_ring (ring_of_integers (m:B ring))
         Q1)) /\
      x Q2 IN ring_carrier (fraction_ring (adic_completion_ring
          (ring_of_integers m) Q2))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[WFIB_FIBRE_COMPONENT_IN_CARRIER]; ALL_TAC] THEN
    REMOVE_THEN "s1" (MP_TAC o SPEC
        `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q1`) THEN
    REMOVE_THEN "s2" (MP_TAC o SPEC
        `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q2`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`a1:((num->A->bool)#(num->A->bool)->bool)`;
        `a2:((num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
      `\Q:B->bool. if Q = Q1 then adic_completion_field_hom (ring_of_integers
          (k:A ring),ring_of_integers (m:B ring)) (h:A->B) P Q1 a1 else
          adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P
          Q2 a2`]
      WFIB_FIBRE_RESTRICTION) THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION {Q1:B->bool,Q2}
      (\Q:B->bool. if Q = Q1 then adic_completion_field_hom (ring_of_integers
          (k:A ring),ring_of_integers (m:B ring)) (h:A->B) P Q1 a1 else
          adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P
          Q2 a2)` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
        `a1:((num->A->bool)#(num->A->bool)->bool)`;
        `a2:((num->A->bool)#(num->A->bool)->bool)`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
        `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
      WFIB_FIBRE_NORM_TRACE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[WFIB_RING_SUM_PRODUCT_2; ALGEBRA_TRACE_NORM_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
        `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN STRIP_TAC
        THEN
    MATCH_MP_TAC WFIB_FIBRE_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY]]);;

let WFIB_FIBRE_SPLIT_IDEMPOTENT = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P Q1 Q2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            prime_fibre (k,m) h P = {Q1,Q2} /\ ~(Q1 = Q2) /\
        (ramification_index (ring_of_integers k,ring_of_integers m) h Q1 *
            residue_degree (ring_of_integers k,ring_of_integers m) h Q1) = 1 /\
            (ramification_index (ring_of_integers k,ring_of_integers m) h Q2 *
            residue_degree (ring_of_integers k,ring_of_integers m) h Q2) = 1
        ==> ?e. e IN ring_carrier (completion_fibre (k,m) h P) /\ ring_mul
            (completion_fibre (k,m) h P) e e = e /\
                ~(e = ring_0 (completion_fibre (k,m) h P)) /\ ~(e = ring_1
                    (completion_fibre (k,m) h P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                 `Q1:B->bool`; `Q2:B->bool`]
    WFIB_FIBRE_SPLIT_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "mk" (el 1 cs) THEN LABEL_TAC "eq" (el 3 cs)) THEN
  SUBGOAL_THEN `(Q1:B->bool) IN prime_fibre (k:A ring,m:B ring) (h:A->B) P /\
      Q2 IN prime_fibre (k,m) h P` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
      WFIB_COMPLETION_EXTENSION) [11; 13] THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
      WFIB_COMPLETION_EXTENSION) [11; 13] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
       (m:B ring)) (h:A->B) P Q1 (ring_1 (fraction_ring (adic_completion_ring
       (ring_of_integers k) P))) = ring_1 (fraction_ring (adic_completion_ring
       (ring_of_integers m) Q1)) /\
    adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P Q2
        (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k) P)))
        = ring_0 (fraction_ring (adic_completion_ring (ring_of_integers m)
        Q2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1; MATCH_MP_TAC RING_HOMOMORPHISM_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  WFIB_LABEL_MP_TAC "mk" [`ring_1 (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P))`; `ring_0 (fraction_ring
      (adic_completion_ring (ring_of_integers (k:A ring)) P))`] [RING_0;
      RING_1] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN STRIP_TAC
      THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "eq" MATCH_MP_TAC THEN
    WFIB_UNLABELLED_TAC SIMP_TAC
     [RING_MUL; WFIB_FIBRE_COMPONENT; RING_MUL_LID; RING_MUL_LZERO; RING_0;
      RING_1];
    DISCH_THEN(MP_TAC o C AP_THM `Q1:B->bool`) THEN
    WFIB_UNLABELLED_TAC SIMP_TAC [WFIB_FIBRE_COMPONENT; FIELD_NONTRIVIAL];
    DISCH_THEN(MP_TAC o C AP_THM `Q2:B->bool`) THEN
    WFIB_UNLABELLED_TAC SIMP_TAC [WFIB_FIBRE_COMPONENT; FIELD_NONTRIVIAL]]);;

(* ========================================================================= *)
(* The clauses of weil_datum for the fibre.                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The ball of index 0 is the product of the rings of integers, and its      *)
(* elements with a norm of absolute value 1 are the integral units.          *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_BALL_0 = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P p0 psi mu.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k})
        ==> weil_ball (fraction_ring (adic_completion_ring (ring_of_integers k)
            P),completion_fibre (k,m) h P,completion_fibre_hom (k,m) h
            P,adic_completion_abs (ring_of_integers k) P,p0,psi,mu) (&0) =
            cartesian_product (prime_fibre (k,m) h P) (\Q. IMAGE
            (ring_fractionate (adic_completion_ring (ring_of_integers m) Q) {a
            | ring_regular (adic_completion_ring (ring_of_integers m) Q) a})
            (ring_carrier (adic_completion_ring (ring_of_integers m) Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_FIBRE_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[weil_ball; INT_MUL_RZERO; REAL_ZPOW_0; EXTENSION;
              IN_ELIM_THM] THEN
  X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
  ASM_CASES_TAC `x IN ring_carrier (completion_fibre (k:A ring,m:B ring)
      (h:A->B) P)` THEN ASM_REWRITE_TAC[] THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [6; 7] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
      WFIB_PRIME_FIBRE_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                     `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
                         WFIB_FIBRE_ABS_NORM) THEN
      ASM_REWRITE_TAC[PRODUCT_SING; IN_SING; FORALL_UNWIND_THM2] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                     `Q1:B->bool`; `Q2:B->bool`]
        WFIB_FIBRE_SPLIT_COORDINATES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        MP_TAC(SPEC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` (el 0
            (CONJUNCTS th))) THEN
        LABEL_TAC "nt" (el 2 (CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a1:((num->A->bool)#(num->A->bool)->bool)`
       (X_CHOOSE_THEN `a2:((num->A->bool)#(num->A->bool)->bool)`
           STRIP_ASSUME_TAC)) THEN
      REMOVE_THEN "nt" (MP_TAC o SPECL
          [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
          `a1:((num->A->bool)#(num->A->bool)->bool)`;
          `a2:((num->A->bool)#(num->A->bool)->bool)`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
      UNDISCH_TAC `adic_completion_abs (ring_of_integers (k:A ring)) P
          (algebra_trace (fraction_ring (adic_completion_ring (ring_of_integers
          k) P),completion_fibre (k,m:B ring) (h:A->B) P) (completion_fibre_hom
          (k,m) h P) x) <= &1` THEN
      UNDISCH_TAC `adic_completion_abs (ring_of_integers (k:A ring)) P
          (algebra_norm (fraction_ring (adic_completion_ring (ring_of_integers
          k) P),completion_fibre (k,m:B ring) (h:A->B) P) (completion_fibre_hom
          (k,m) h P) x) <= &1` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN REPEAT DISCH_TAC THEN
      MATCH_MP_TAC WFIB_NONARCHIMEDEAN_SUM_PRODUCT_LE_1 THEN
      EXISTS_TAC `fraction_ring (adic_completion_ring (ring_of_integers (k:A
          ring)) P)` THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                     `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
                         WFIB_FIBRE_ABS_NORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC PRODUCT_LE_1 THEN
      ASM_SIMP_TAC[WFIB_FINITE_PRIME_FIBRE; ADIC_COMPLETION_ABS_POS];
      MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                     `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
                         WFIB_FIBRE_NORM_TRACE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
      ASM_SIMP_TAC[WFIB_FINITE_PRIME_FIBRE; REAL_POS;
                   ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC WFIB_COMPLETION_TRACE_INTEGRAL THEN
      WFIB_USE_STRIP_TAC
       (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
          WFIB_PRIME_FIBRE_MEMBER) THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC WFIB_FIBRE_COMPONENT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
      ASM_REWRITE_TAC[]]]);;

let WFIB_FIBRE_UNITS = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P p0 psi mu.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k})
        ==> {x | x IN weil_ball (fraction_ring (adic_completion_ring
            (ring_of_integers k) P),completion_fibre (k,m) h
            P,completion_fibre_hom (k,m) h P,adic_completion_abs
            (ring_of_integers k) P,p0,psi,mu) (&0) /\ (adic_completion_abs
            (ring_of_integers k) P) (algebra_norm (fraction_ring
            (adic_completion_ring (ring_of_integers k) P),completion_fibre
            (k,m) h P) (completion_fibre_hom (k,m) h P) x) = &1} =
            semilocal_integral_units (k,m) h P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[WFIB_FIBRE_BALL_0] THEN
  ASM_SIMP_TAC[WFIB_FIBRE_INTEGERS] THEN
  REWRITE_TAC[semilocal_integral_units; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
  ASM_CASES_TAC `x IN ring_carrier (completion_fibre (k:A ring,m:B ring)
      (h:A->B) P)` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[WFIB_FIBRE_ABS_NORM] THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,m:B ring) (h:A->B) P
        ==> (ring_unit (subring_generated (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q)) (IMAGE (ring_fractionate
            (adic_completion_ring (ring_of_integers m) Q) {a | ring_regular
            (adic_completion_ring (ring_of_integers m) Q) a}) (ring_carrier
            (adic_completion_ring (ring_of_integers m) Q))))
            ((x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q) <=>
             adic_completion_abs (ring_of_integers m) Q (x Q) = &1)`
  (fun th -> SIMP_TAC[th]) THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC WFIB_COMPLETION_INTEGRAL_UNIT THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_COMPLETION_EXTENSION) [3] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC WFIB_FIBRE_COMPONENT_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC WFIB_PRODUCT_EQ_1_IMP THEN
    ASM_SIMP_TAC[WFIB_FINITE_PRIME_FIBRE; ADIC_COMPLETION_ABS_POS];
    DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_REFL];
      MATCH_MP_TAC PRODUCT_EQ_1 THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* W4: the integers of the fibre are free on a basis of the fibre over       *)
(* K_P.                                                                      *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_INTEGRAL_BASIS = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k})
        ==> ?w. free_basis (fraction_ring (adic_completion_ring
            (ring_of_integers k) P),completion_fibre (k,m) h P)
            (completion_fibre_hom (k,m) h P) 2 w /\
                cartesian_product (prime_fibre (k,m) h P) (\Q. IMAGE
                    (ring_fractionate (adic_completion_ring (ring_of_integers
                    m) Q) {a | ring_regular (adic_completion_ring
                    (ring_of_integers m) Q) a}) (ring_carrier
                    (adic_completion_ring (ring_of_integers m) Q))) =
                {ring_add (completion_fibre (k,m) h P) (ring_mul
                    (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h
                    P a) (w 0)) (ring_mul (completion_fibre (k,m) h P)
                    (completion_fibre_hom (k,m) h P b) (w 1)) |
                 a,b | a IN ring_carrier (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P)) /\ b IN ring_carrier
                     (fraction_ring (adic_completion_ring (ring_of_integers k)
                     P)) /\
                       (adic_completion_abs (ring_of_integers k) P) a <= &1 /\
                           (adic_completion_abs (ring_of_integers k) P) b <=
                           &1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier (fraction_ring (adic_completion_ring
       (ring_of_integers (k:A ring)) P)) ==> completion_fibre_hom (k,m:B ring)
       (h:A->B) P a IN ring_carrier (completion_fibre (k,m) h P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_FIBRE_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_PRIME_FIBRE_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(Q:B->bool) IN prime_fibre (k:A ring,m:B ring) (h:A->B) P`
       ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`] WFIB_COMPLETION_INTEGRAL_BASIS_2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:((num->B->bool)#(num->B->bool)->bool)`
        (X_CHOOSE_THEN `b1:((num->B->bool)#(num->B->bool)->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "kspan")
         (CONJUNCTS_THEN2 (LABEL_TAC "kind") (LABEL_TAC "kint"))))))) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `\q:B->bool. (b0:((num->B->bool)#(num->B->bool)->bool))`]
                       WFIB_FIBRE_RESTRICTION) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `\q:B->bool. (b1:((num->B->bool)#(num->B->bool)->bool))`]
                       WFIB_FIBRE_RESTRICTION) THEN
    ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2] THEN
    ABBREV_TAC `w1 = RESTRICTION {Q:B->bool} (\q:B->bool.
        (b1:((num->B->bool)#(num->B->bool)->bool)))` THEN
    ABBREV_TAC `w0 = RESTRICTION {Q:B->bool} (\q:B->bool.
        (b0:((num->B->bool)#(num->B->bool)->bool)))` THEN
    STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!a c. a IN ring_carrier (fraction_ring (adic_completion_ring
         (ring_of_integers (k:A ring)) P)) /\ c IN ring_carrier (fraction_ring
         (adic_completion_ring (ring_of_integers k) P))
            ==> ring_add (completion_fibre (k,m:B ring) (h:A->B) P) (ring_mul
                (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P a)
                w0) (ring_mul (completion_fibre (k,m) h P)
                (completion_fibre_hom (k,m) h P c) w1) IN ring_carrier
                (completion_fibre (k,m) h P) /\
                ring_add (completion_fibre (k,m) h P) (ring_mul
                    (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h
                    P a) w0) (ring_mul (completion_fibre (k,m) h P)
                    (completion_fibre_hom (k,m) h P c) w1) Q =
                ring_add (fraction_ring (adic_completion_ring (ring_of_integers
                    m) Q)) (ring_mul (fraction_ring (adic_completion_ring
                    (ring_of_integers m) Q)) (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers m) h P Q a) b0)
                    (ring_mul (fraction_ring (adic_completion_ring
                    (ring_of_integers m) Q)) (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers m) h P Q c) b1)`
    (LABEL_TAC "cf") THENL
     [REPEAT STRIP_TAC THENL
       [WFIB_UNLABELLED_TAC SIMP_TAC [RING_ADD; RING_MUL];
        WFIB_UNLABELLED_TAC SIMP_TAC [WFIB_FIBRE_COMPONENT]];
      ALL_TAC] THEN
    MATCH_MP_TAC WFIB_INTEGRAL_BASIS_2_INTRO THEN
    MAP_EVERY EXISTS_TAC
        [`w0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
        `w1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
         DISCH_TAC THEN
      SUBGOAL_THEN `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q IN
          ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
          (m:B ring)) Q))` ASSUME_TAC THENL
       [MATCH_MP_TAC WFIB_FIBRE_COMPONENT_IN_CARRIER THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      WFIB_LABEL_MP_TAC "kspan"
          [`(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q`] [] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
          `a:((num->A->bool)#(num->A->bool)->bool)` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
          `c:((num->A->bool)#(num->A->bool)->bool)` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      WFIB_LABEL_MP_TAC "cf" [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] [] THEN STRIP_TAC THEN
      MATCH_MP_TAC WFIB_FIBRE_EQ THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`] THEN
      ASM_REWRITE_TAC[IN_SING; FORALL_UNWIND_THM2];
      MAP_EVERY X_GEN_TAC [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
      USE_THEN "kind" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      WFIB_LABEL_MP_TAC "cf" [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] [] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      WFIB_UNLABELLED_TAC SIMP_TAC [WFIB_FIBRE_COMPONENT];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
      WFIB_LABEL_MP_TAC "cf" [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] [] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2] THEN
      USE_THEN "kint" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q1:B->bool`; `Q2:B->bool`]
      WFIB_FIBRE_SPLIT_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "co" (el 0 cs) THEN LABEL_TAC "mk" (el 1 cs) THEN
      LABEL_TAC "nt" (el 2 cs) THEN LABEL_TAC "eq" (el 3 cs)) THEN
    SUBGOAL_THEN `(Q1:B->bool) IN prime_fibre (k:A ring,m:B ring) (h:A->B) P /\
        Q2 IN prime_fibre (k,m) h P` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
        WFIB_COMPLETION_EXTENSION) [12; 13] THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
        WFIB_COMPLETION_EXTENSION) [12; 13] THEN
    SUBGOAL_THEN
     `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
         (m:B ring)) (h:A->B) P Q1 (ring_1 (fraction_ring (adic_completion_ring
         (ring_of_integers k) P))) = ring_1 (fraction_ring
         (adic_completion_ring (ring_of_integers m) Q1)) /\
      adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P Q1
          (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k)
          P))) = ring_0 (fraction_ring (adic_completion_ring (ring_of_integers
          m) Q1)) /\
      adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P Q2
          (ring_1 (fraction_ring (adic_completion_ring (ring_of_integers k)
          P))) = ring_1 (fraction_ring (adic_completion_ring (ring_of_integers
          m) Q2)) /\
      adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P Q2
          (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k)
          P))) = ring_0 (fraction_ring (adic_completion_ring (ring_of_integers
          m) Q2))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      (MATCH_MP_TAC RING_HOMOMORPHISM_1 ORELSE
       MATCH_MP_TAC RING_HOMOMORPHISM_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    WFIB_LABEL_MP_TAC "mk" [`ring_1 (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P))`; `ring_0 (fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) P))`] [RING_0;
        RING_1] THEN
    WFIB_LABEL_MP_TAC "mk" [`ring_0 (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P))`; `ring_1 (fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) P))`] [RING_0;
        RING_1] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `w1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC)
        THEN
    DISCH_THEN(X_CHOOSE_THEN
        `w0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC)
        THEN
    SUBGOAL_THEN
     `!a c. a IN ring_carrier (fraction_ring (adic_completion_ring
         (ring_of_integers (k:A ring)) P)) /\ c IN ring_carrier (fraction_ring
         (adic_completion_ring (ring_of_integers k) P))
            ==> ring_add (completion_fibre (k,m:B ring) (h:A->B) P) (ring_mul
                (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P a)
                w0) (ring_mul (completion_fibre (k,m) h P)
                (completion_fibre_hom (k,m) h P c) w1) IN ring_carrier
                (completion_fibre (k,m) h P) /\
                ring_add (completion_fibre (k,m) h P) (ring_mul
                    (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h
                    P a) w0) (ring_mul (completion_fibre (k,m) h P)
                    (completion_fibre_hom (k,m) h P c) w1) Q1 =
                    adic_completion_field_hom (ring_of_integers
                    k,ring_of_integers m) h P Q1 a /\
                ring_add (completion_fibre (k,m) h P) (ring_mul
                    (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h
                    P a) w0) (ring_mul (completion_fibre (k,m) h P)
                    (completion_fibre_hom (k,m) h P c) w1) Q2 =
                    adic_completion_field_hom (ring_of_integers
                    k,ring_of_integers m) h P Q2 c`
    (LABEL_TAC "cf") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
           (m:B ring)) (h:A->B) P Q1 a IN ring_carrier (fraction_ring
           (adic_completion_ring (ring_of_integers m) Q1)) /\
        adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P
            Q1 c IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q1)) /\
        adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P
            Q2 a IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q2)) /\
        adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P
            Q2 c IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q2))`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `fraction_ring (adic_completion_ring (ring_of_integers (k:A
            ring)) P)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [WFIB_UNLABELLED_TAC SIMP_TAC [RING_ADD; RING_MUL];
        WFIB_UNLABELLED_TAC SIMP_TAC
         [WFIB_FIBRE_COMPONENT; RING_MUL_RID; RING_MUL_RZERO;
          RING_ADD_RZERO];
        WFIB_UNLABELLED_TAC SIMP_TAC
         [WFIB_FIBRE_COMPONENT; RING_MUL_RID; RING_MUL_RZERO;
          RING_ADD_LZERO]];
      ALL_TAC] THEN
    MATCH_MP_TAC WFIB_INTEGRAL_BASIS_2_INTRO THEN
    MAP_EVERY EXISTS_TAC
        [`w0:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
        `w1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
         DISCH_TAC THEN
      WFIB_LABEL_MP_TAC "co"
          [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] [] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
          `a:((num->A->bool)#(num->A->bool)->bool)` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
          `c:((num->A->bool)#(num->A->bool)->bool)` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      WFIB_LABEL_MP_TAC "cf" [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] [] THEN STRIP_TAC THEN
      USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
      WFIB_LABEL_MP_TAC "cf" [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] [] THEN
      ASM_REWRITE_TAC[] THEN
      WFIB_UNLABELLED_TAC SIMP_TAC [WFIB_FIBRE_COMPONENT] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM))) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers
           (k:A ring)) P)`; `fraction_ring (adic_completion_ring
           (ring_of_integers (m:B ring)) Q1)`; `adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (m:B ring)) (h:A->B) P
           Q1`; `a:((num->A->bool)#(num->A->bool)->bool)`]
          RING_MONOMORPHISM_EQ_0);
        MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers
            (k:A ring)) P)`; `fraction_ring (adic_completion_ring
            (ring_of_integers (m:B ring)) Q2)`; `adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (m:B ring)) (h:A->B)
            P Q2`; `c:((num->A->bool)#(num->A->bool)->bool)`]
          RING_MONOMORPHISM_EQ_0)] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
      WFIB_LABEL_MP_TAC "cf" [`a:((num->A->bool)#(num->A->bool)->bool)`;
          `c:((num->A->bool)#(num->A->bool)->bool)`] [] THEN STRIP_TAC THEN
      WFIB_LABEL_MP_TAC "nt"
       [`ring_add (completion_fibre (k:A ring,m:B ring) (h:A->B) P) (ring_mul
           (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P a) w0)
           (ring_mul (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h
           P c) w1)`;
        `a:((num->A->bool)#(num->A->bool)->bool)`;
            `c:((num->A->bool)#(num->A->bool)->bool)`] [] THEN
      STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; FORALL_IN_INSERT; NOT_IN_EMPTY]]]);;

(* ------------------------------------------------------------------------- *)
(* W6: the product topology; the ball of index j is the ball of index 0      *)
(* times an element of K_P; the balls are compact and open and a base of     *)
(* neighbourhoods of 0.                                                      *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_TOPOLOGY = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> topological_ring (completion_fibre (k,m) h P) (product_topology
            (prime_fibre (k,m) h P) (\Q. adic_completion_field_topology
            (ring_of_integers m) Q)) /\
            second_countable (product_topology (prime_fibre (k,m) h P) (\Q.
                adic_completion_field_topology (ring_of_integers m) Q)) /\
            compact_in (product_topology (prime_fibre (k,m) h P) (\Q.
                adic_completion_field_topology (ring_of_integers m) Q))
                (cartesian_product (prime_fibre (k,m) h P) (\Q. IMAGE
                (ring_fractionate (adic_completion_ring (ring_of_integers m) Q)
                {a | ring_regular (adic_completion_ring (ring_of_integers m) Q)
                a}) (ring_carrier (adic_completion_ring (ring_of_integers m)
                Q)))) /\
            open_in (product_topology (prime_fibre (k,m) h P) (\Q.
                adic_completion_field_topology (ring_of_integers m) Q))
                (cartesian_product (prime_fibre (k,m) h P) (\Q. IMAGE
                (ring_fractionate (adic_completion_ring (ring_of_integers m) Q)
                {a | ring_regular (adic_completion_ring (ring_of_integers m) Q)
                a}) (ring_carrier (adic_completion_ring (ring_of_integers m)
                Q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,m:B ring) (h:A->B) P
        ==> topological_ring (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q)) (adic_completion_field_topology
            (ring_of_integers m) Q) /\ second_countable
            (adic_completion_field_topology (ring_of_integers m) Q) /\
            compact_in (adic_completion_field_topology (ring_of_integers m) Q)
                (IMAGE (ring_fractionate (adic_completion_ring
                (ring_of_integers m) Q) {a | ring_regular (adic_completion_ring
                (ring_of_integers m) Q) a}) (ring_carrier (adic_completion_ring
                (ring_of_integers m) Q))) /\ open_in
                (adic_completion_field_topology (ring_of_integers m) Q) (IMAGE
                (ring_fractionate (adic_completion_ring (ring_of_integers m) Q)
                {a | ring_regular (adic_completion_ring (ring_of_integers m) Q)
                a}) (ring_carrier (adic_completion_ring (ring_of_integers m)
                Q)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_COMPLETION_EXTENSION) [3] THEN
    WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
      [12; 14; 15; 16] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN
    MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; WFIB_FINITE_PRIME_FIBRE];
    REWRITE_TAC[COMPACT_IN_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[OPEN_IN_CARTESIAN_PRODUCT_GEN] THEN DISJ2_TAC THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; WFIB_FINITE_PRIME_FIBRE]]);;

let WFIB_FIBRE_BALL_SCALE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P p0 psi mu (j:int).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k}) /\
        p0 IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ &0 < adic_completion_abs
            (ring_of_integers k) P p0
        ==> ?c. c IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ ~(c = ring_0 (fraction_ring
            (adic_completion_ring (ring_of_integers k) P))) /\
                adic_completion_abs (ring_of_integers k) P c =
                    adic_completion_abs (ring_of_integers k) P p0 zpow j /\
                ring_unit (completion_fibre (k,m) h P) (completion_fibre_hom
                    (k,m) h P c) /\
                weil_ball (fraction_ring (adic_completion_ring
                    (ring_of_integers k) P),completion_fibre (k,m) h
                    P,completion_fibre_hom (k,m) h P,adic_completion_abs
                    (ring_of_integers k) P,p0,psi,mu) j = IMAGE (ring_mul
                    (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h
                    P c)) (cartesian_product (prime_fibre (k,m) h P) (\Q. IMAGE
                    (ring_fractionate (adic_completion_ring (ring_of_integers
                    m) Q) {a | ring_regular (adic_completion_ring
                    (ring_of_integers m) Q) a}) (ring_carrier
                    (adic_completion_ring (ring_of_integers m) Q))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [5; 7] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_FIBRE_INTEGRAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `w:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)` (ASSUME_TAC o
      CONJUNCT1)) THEN
  MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers (k:A
      ring)) P)`; `adic_completion_abs (ring_of_integers (k:A ring)) P`;
      `p0:((num->A->bool)#(num->A->bool)->bool)`; `j:int`]
    WFIB_ABSOLUTE_VALUE_ZPOW_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:((num->A->bool)#(num->A->bool)->bool)` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `fraction_ring (adic_completion_ring (ring_of_integers (k:A
        ring)) P)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[FIELD_UNIT];
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `p0:((num->A->bool)#(num->A->bool)->bool)`;
                       `psi:((num->A->bool)#(num->A->bool)->bool)->complex`;
                   `mu:((B->bool)->(num->B->bool)#(num->B->bool)->bool)
                       measure_space`] WFIB_FIBRE_BALL_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC WFIB_WEIL_BALL_SCALE THEN
    EXISTS_TAC `w:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
        ASM_REWRITE_TAC[]]);;

let WFIB_FIBRE_BALLS = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P p0 psi mu.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k}) /\
        p0 IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ &0 < adic_completion_abs
            (ring_of_integers k) P p0 /\ adic_completion_abs (ring_of_integers
            k) P p0 < &1
        ==> (!j. compact_in (product_topology (prime_fibre (k,m) h P) (\Q.
            adic_completion_field_topology (ring_of_integers m) Q)) (weil_ball
            (fraction_ring (adic_completion_ring (ring_of_integers k)
            P),completion_fibre (k,m) h P,completion_fibre_hom (k,m) h
            P,adic_completion_abs (ring_of_integers k) P,p0,psi,mu) j) /\
                 open_in (product_topology (prime_fibre (k,m) h P) (\Q.
                     adic_completion_field_topology (ring_of_integers m) Q))
                     (weil_ball (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P),completion_fibre (k,m) h
                     P,completion_fibre_hom (k,m) h P,adic_completion_abs
                     (ring_of_integers k) P,p0,psi,mu) j)) /\
            (!u. open_in (product_topology (prime_fibre (k,m) h P) (\Q.
                adic_completion_field_topology (ring_of_integers m) Q)) u /\
                ring_0 (completion_fibre (k,m) h P) IN u
                 ==> ?j. weil_ball (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P),completion_fibre (k,m) h
                     P,completion_fibre_hom (k,m) h P,adic_completion_abs
                     (ring_of_integers k) P,p0,psi,mu) j SUBSET u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_FIBRE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j:int. ?c. c IN ring_carrier (fraction_ring (adic_completion_ring
       (ring_of_integers (k:A ring)) P)) /\ ~(c = ring_0 (fraction_ring
       (adic_completion_ring (ring_of_integers k) P))) /\
                adic_completion_abs (ring_of_integers k) P c =
                    adic_completion_abs (ring_of_integers k) P p0 zpow j /\
                ring_unit (completion_fibre (k,m:B ring) (h:A->B) P)
                    (completion_fibre_hom (k,m) h P c) /\
                weil_ball (fraction_ring (adic_completion_ring
                    (ring_of_integers k) P),completion_fibre (k,m) h
                    P,completion_fibre_hom (k,m) h P,adic_completion_abs
                    (ring_of_integers k) P,p0,psi,mu) j = IMAGE (ring_mul
                    (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h
                    P c)) (cartesian_product (prime_fibre (k,m) h P) (\Q. IMAGE
                    (ring_fractionate (adic_completion_ring (ring_of_integers
                    m) Q) {a | ring_regular (adic_completion_ring
                    (ring_of_integers m) Q) a}) (ring_carrier
                    (adic_completion_ring (ring_of_integers m) Q))))`
  (LABEL_TAC "sc") THENL
   [GEN_TAC THEN MATCH_MP_TAC WFIB_FIBRE_BALL_SCALE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:int` THEN
    USE_THEN "sc" (MP_TAC o SPEC `j:int`) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:((num->A->bool)#(num->A->bool)->bool)`
        STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `homeomorphic_map (product_topology (prime_fibre (k:A ring,m:B ring)
         (h:A->B) P) (\Q. adic_completion_field_topology (ring_of_integers m)
         Q),product_topology (prime_fibre (k,m) h P) (\Q.
         adic_completion_field_topology (ring_of_integers m) Q)) (ring_mul
         (completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P c))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC WFIB_RING_MUL_UNIT_HOMEOMORPHIC_MAP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `product_topology
         (prime_fibre (k:A ring,m:B ring) (h:A->B) P) (\Q.
         adic_completion_field_topology (ring_of_integers m) Q)` THEN
      ASM_SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      MP_TAC(ISPECL [`ring_mul (completion_fibre (k:A ring,m:B ring) (h:A->B)
          P) (completion_fibre_hom (k,m) h P c)`; `product_topology
          (prime_fibre (k:A ring,m:B ring) (h:A->B) P) (\Q.
          adic_completion_field_topology (ring_of_integers m) Q)`;
          `product_topology (prime_fibre (k:A ring,m:B ring) (h:A->B) P) (\Q.
          adic_completion_field_topology (ring_of_integers m) Q)`;
                     `cartesian_product (prime_fibre (k:A ring,m:B ring)
                         (h:A->B) P) (\Q. IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers m) Q) {a |
                         ring_regular (adic_completion_ring (ring_of_integers
                         m) Q) a}) (ring_carrier (adic_completion_ring
                         (ring_of_integers m) Q)))`] HOMEOMORPHIC_MAP_OPENNESS)
                         THEN
      ASM_SIMP_TAC[OPEN_IN_SUBSET]];
    ALL_TAC] THEN
  X_GEN_TAC `u:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool` THEN
      STRIP_TAC THEN
  MP_TAC(SPEC `ring_0 (completion_fibre (k:A ring,m:B ring) (h:A->B) P)`
      (GEN_REWRITE_RULE I [OPEN_IN_PRODUCT_TOPOLOGY_ALT]
   (ASSUME `open_in (product_topology (prime_fibre (k:A ring,m:B ring) (h:A->B)
       P) (\Q. adic_completion_field_topology (ring_of_integers m) Q))
       (u:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool)`))) THEN
  ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
      -> bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vo")
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "v0"))
       ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,m:B ring) (h:A->B) P
        ==> ?n. !y. y IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers m) Q)) /\ adic_completion_abs (ring_of_integers
            m) Q y <= adic_completion_abs (ring_of_integers k) P p0 pow n
                    ==> y IN
                        (v:(B->bool)->((num->B->bool)#(num->B->bool)->bool) ->
                        bool) Q`
  MP_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_COMPLETION_EXTENSION) [3] THEN
    WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
      [5; 7; 8] THEN
    WFIB_LABEL_MP_TAC "vo" [`Q:B->bool`] [] THEN
    WFIB_LABEL_MP_TAC "v0" [`Q:B->bool`] [] THEN
    WFIB_UNLABELLED_TAC SIMP_TAC [WFIB_FIBRE_COMPONENT] THEN DISCH_TAC THEN
    REWRITE_TAC[OPEN_IN_MTOPOLOGY] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_0 (fraction_ring (adic_completion_ring
        (ring_of_integers (m:B ring)) Q))` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`adic_completion_abs (ring_of_integers (k:A ring)) P p0`;
        `e:real`] REAL_ARCH_POW_INV) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    X_GEN_TAC `y:((num->B->bool)#(num->B->bool)->bool)` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_SIMP_TAC[WFIB_ABSOLUTE_VALUE_BALL_0; IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:(B->bool)->num` (LABEL_TAC "nn")) THEN
  MP_TAC(ISPECL [`nn:(B->bool)->num`; `prime_fibre (k:A ring,m:B ring) (h:A->B)
      P`] UPPER_BOUND_FINITE_SET) THEN
  ASM_SIMP_TAC[WFIB_FINITE_PRIME_FIBRE] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `&N:int` THEN
  USE_THEN "sc" (MP_TAC o SPEC `&N:int`) THEN
  REWRITE_TAC[REAL_ZPOW_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:((num->A->bool)#(num->A->bool)->bool)`
      STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `cartesian_product (prime_fibre (k:A ring,m:B ring) (h:A->B) P)
      (v:(B->bool)->((num->B->bool)#(num->B->bool)->bool) -> bool)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_FIBRE_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN STRIP_TAC
      THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [7] THEN
  SUBGOAL_THEN `ring_mul (completion_fibre (k:A ring,m:B ring) (h:A->B) P)
      (completion_fibre_hom (k,m) h P c) y IN ring_carrier (completion_fibre
      (k,m) h P)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ring_mul (completion_fibre (k:A ring,m:B ring) (h:A->B) P)
       (completion_fibre_hom (k,m) h P c) y IN ring_carrier (completion_fibre
       (k,m) h P)` THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [3; 9; 13] THEN
  WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
    [7] THEN
  WFIB_LABEL_MP_TAC "nn" [`Q:B->bool`] [] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[WFIB_FIBRE_COMPONENT] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
       (m:B ring)) (h:A->B) P Q c IN ring_carrier (fraction_ring
       (adic_completion_ring (ring_of_integers m) Q)) /\
       (y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q IN ring_carrier
       (fraction_ring (adic_completion_ring (ring_of_integers m) Q))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MATCH_MP_TAC WFIB_FIBRE_COMPONENT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`;
                 `c:((num->A->bool)#(num->A->bool)->bool)`]
                     WFIB_COMPLETION_ABS_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(adic_completion_abs (ring_of_integers (k:A ring)) P p0 pow N) pow
       (ramification_index (ring_of_integers k,ring_of_integers (m:B ring))
       (h:A->B) Q * residue_degree (ring_of_integers k,ring_of_integers m) h Q)
       <= adic_completion_abs (ring_of_integers k) P p0 pow N /\
    adic_completion_abs (ring_of_integers k) P p0 pow N <= adic_completion_abs
        (ring_of_integers k) P p0 pow nn (Q:B->bool) /\
    &0 <= (adic_completion_abs (ring_of_integers k) P p0 pow N) pow
        (ramification_index (ring_of_integers k,ring_of_integers m) h Q *
        residue_degree (ring_of_integers k,ring_of_integers m) h Q) /\
    &0 <= adic_completion_abs (ring_of_integers m) Q
        ((y:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q) /\
        adic_completion_abs (ring_of_integers m) Q (y Q) <= &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE; REAL_LT_IMP_LE;
                   ARITH_RULE `1 <= n <=> ~(n = 0)`];
      MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
      REWRITE_TAC[ADIC_COMPLETION_ABS_POS];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(adic_completion_abs (ring_of_integers (k:A ring)) P p0 pow N)
      pow (ramification_index (ring_of_integers k,ring_of_integers (m:B ring))
      (h:A->B) Q * residue_degree (ring_of_integers k,ring_of_integers m) h Q)
      * &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* W7: multiplication by a unit t of the fibre scales a Haar measure by      *)
(* the absolute value of the norm of t.                                      *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_HAAR_SCALE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P mu t s.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        haar_measure (ring_additive_group (completion_fibre (k,m) h P))
            (product_topology (prime_fibre (k,m) h P) (\Q.
            adic_completion_field_topology (ring_of_integers m) Q)) mu /\
        ring_unit (completion_fibre (k,m) h P) t /\ s IN measure_finite mu
        ==> IMAGE (ring_mul (completion_fibre (k,m) h P) t) s IN measure_finite
            mu /\
            measure_value mu (IMAGE (ring_mul (completion_fibre (k,m) h P) t)
                s) =
            adic_completion_abs (ring_of_integers k) P (algebra_norm
                (fraction_ring (adic_completion_ring (ring_of_integers k)
                P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P)
                t) * measure_value mu s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_FIBRE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`ring_additive_group (completion_fibre (k:A ring,m:B ring) (h:A->B) P)`;
       `product_topology (prime_fibre (k:A ring,m:B ring) (h:A->B) P) (\Q.
       adic_completion_field_topology (ring_of_integers m) Q)`;
       `mu:((B->bool)->(num->B->bool)#(num->B->bool)->bool) measure_space`;
    `ring_mul (completion_fibre (k:A ring,m:B ring) (h:A->B) P) t`;
        `s:((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool`]
        WFIB_HAAR_MODULUS_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC WFIB_RING_MUL_UNIT_HOMEOMORPHIC_MAP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `haar_modulus (ring_additive_group (completion_fibre (k:A ring,m:B ring)
       (h:A->B) P)) (product_topology (prime_fibre (k,m) h P) (\Q.
       adic_completion_field_topology (ring_of_integers m) Q)) (ring_mul
       (completion_fibre (k,m) h P) t) =
    adic_completion_abs (ring_of_integers k) P (algebra_norm (fraction_ring
        (adic_completion_ring (ring_of_integers k) P),completion_fibre (k,m) h
        P) (completion_fibre_hom (k,m) h P) t)`
   (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `t IN ring_carrier (completion_fibre (k:A ring,m:B ring)
      (h:A->B) P)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[WFIB_FIBRE_ABS_NORM] THEN
  MP_TAC(ISPECL
   [`prime_fibre (k:A ring,m:B ring) (h:A->B) P`; `\Q:B->bool. fraction_ring
       (adic_completion_ring (ring_of_integers (m:B ring)) Q)`; `\Q:B->bool.
       adic_completion_field_topology (ring_of_integers (m:B ring)) Q`;
       `t:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   WFIB_HAAR_MODULUS_PRODUCT_RING) THEN
  REWRITE_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[WFIB_FINITE_PRIME_FIBRE] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_COMPLETION_EXTENSION) [3] THEN
    WFIB_USE_TAC (ISPECL [`m:B ring`; `Q:B->bool`] WFIB_COMPLETION_ENV)
      [12; 14] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC WFIB_COMPLETION_HAAR_EXISTS THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `Q:B->bool` THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC WFIB_COMPLETION_HAAR_MODULUS THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_COMPLETION_EXTENSION) [3; 11] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_unit (completion_fibre (k:A ring,m:B ring) (h:A->B) P) t`
      THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; RING_UNIT_PRODUCT_RING;
              IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2) THEN
  ASM_SIMP_TAC[FIELD_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* W5: the polar form of the norm is nondegenerate.                          *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_POLAR_NONDEGENERATE = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P p0 psi mu x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k}) /\ x IN ring_carrier (completion_fibre (k,m) h
            P) /\
        (!y. y IN ring_carrier (completion_fibre (k,m) h P)
             ==> weil_polar (fraction_ring (adic_completion_ring
                 (ring_of_integers k) P),completion_fibre (k,m) h
                 P,completion_fibre_hom (k,m) h P,adic_completion_abs
                 (ring_of_integers k) P,p0,psi,mu) x y = ring_0 (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))
        ==> x = ring_0 (completion_fibre (k,m) h P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_polar] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "pol" o check (is_forall o concl)) THEN
  WFIB_USE_TAC (ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_ENV)
    [5] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_PRIME_FIBRE_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `(Q:B->bool) IN prime_fibre (k:A ring,m:B ring) (h:A->B) P`
       ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
        WFIB_COMPLETION_EXTENSION) [13; 18] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->num->B->bool`
     (ASSUME_TAC o CONJUNCT2)) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`] WFIB_FIBRE_FIELD_NORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q IN
        ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers
        (m:B ring)) Q))` ASSUME_TAC THENL
     [MATCH_MP_TAC WFIB_FIBRE_COMPONENT_IN_CARRIER THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `P:A->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    WFIB_LABEL_MP_TAC "pol"
        [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] [] THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`; `ring_add (completion_fibre (k:A ring,m:B ring)
                       (h:A->B) P) x x`]
      WFIB_FIBRE_FIELD_NORM_TRACE) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q:B->bool`;
                       `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
                       WFIB_FIBRE_FIELD_NORM_TRACE) THEN
    WFIB_UNLABELLED_TAC SIMP_TAC [RING_ADD; WFIB_FIBRE_COMPONENT] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ABBREV_TAC `c = ring_add (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P)) (ring_1 (fraction_ring
        (adic_completion_ring (ring_of_integers k) P))) (ring_1 (fraction_ring
        (adic_completion_ring (ring_of_integers k) P)))` THEN
    SUBGOAL_THEN `c IN ring_carrier (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P))` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN SIMP_TAC[RING_ADD; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN `~(c = ring_0 (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P)))` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] WFIB_COMPLETION_CHAR_0) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q c IN ring_carrier
        (fraction_ring (adic_completion_ring (ring_of_integers m) Q))`
        ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fraction_ring (adic_completion_ring (ring_of_integers (k:A
          ring)) P)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add (fraction_ring (adic_completion_ring (ring_of_integers (m:B
         ring)) Q)) ((x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q) (x
         Q) = ring_mul (fraction_ring (adic_completion_ring (ring_of_integers
         m) Q)) (adic_completion_field_hom (ring_of_integers (k:A
         ring),ring_of_integers m) (h:A->B) P Q c) (x Q)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `adic_completion_field_hom (ring_of_integers (k:A
         ring),ring_of_integers (m:B ring)) (h:A->B) P Q c = ring_add
         (fraction_ring (adic_completion_ring (ring_of_integers m) Q)) (ring_1
         (fraction_ring (adic_completion_ring (ring_of_integers m) Q))) (ring_1
         (fraction_ring (adic_completion_ring (ring_of_integers m) Q)))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers
           (k:A ring)) P)`; `fraction_ring (adic_completion_ring
           (ring_of_integers (m:B ring)) Q)`; `adic_completion_field_hom
           (ring_of_integers (k:A ring),ring_of_integers (m:B ring)) (h:A->B) P
           Q`] RING_HOMOMORPHISM_ADD) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`ring_1 (fraction_ring (adic_completion_ring
            (ring_of_integers (k:A ring)) P))`; `ring_1 (fraction_ring
            (adic_completion_ring (ring_of_integers (k:A ring)) P))`]) THEN
        MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers
            (k:A ring)) P)`; `fraction_ring (adic_completion_ring
            (ring_of_integers (m:B ring)) Q)`; `adic_completion_field_hom
            (ring_of_integers (k:A ring),ring_of_integers (m:B ring)) (h:A->B)
            P Q`] RING_HOMOMORPHISM_1) THEN
        ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[];
        WFIB_UNLABELLED_TAC SIMP_TAC
         [RING_ADD_RDISTRIB; RING_MUL_LID; RING_1]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q`; `fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) P)`; `fraction_ring
        (adic_completion_ring (ring_of_integers (m:B ring)) Q)`;
        `adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q c`;
        `(x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q`]
      ALGEBRA_NORM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (m:B ring)) (h:A->B) P Q`; `fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) P)`; `fraction_ring
        (adic_completion_ring (ring_of_integers (m:B ring)) Q)`;
        `(ramification_index (ring_of_integers (k:A ring),ring_of_integers (m:B
        ring)) (h:A->B) Q * residue_degree (ring_of_integers k,ring_of_integers
        m) h Q)`;
                   `ring_fractionate (adic_completion_ring (ring_of_integers
                       (m:B ring)) Q) {a | ring_regular (adic_completion_ring
                       (ring_of_integers m) Q) a} o (b:num->num->B->bool)`;
                       `c:((num->A->bool)#(num->A->bool)->bool)`]
      ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
    ASM_SIMP_TAC[RING_POW_2] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`fraction_ring (adic_completion_ring (ring_of_integers (k:A
        ring)) P)`; `algebra_norm (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P),fraction_ring (adic_completion_ring
        (ring_of_integers (m:B ring)) Q)) (adic_completion_field_hom
        (ring_of_integers k,ring_of_integers m) (h:A->B) P Q)
        ((x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)) Q)`]
      WFIB_RING_POLAR_DOUBLE) THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; ALGEBRA_TRACE_NORM_IN_CARRIER];
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `Q1:B->bool`; `Q2:B->bool`]
      WFIB_FIBRE_SPLIT_COORDINATES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let cs = CONJUNCTS th in
      LABEL_TAC "co" (el 0 cs) THEN LABEL_TAC "mk" (el 1 cs) THEN
      LABEL_TAC "nt" (el 2 cs) THEN LABEL_TAC "eq" (el 3 cs)) THEN
    SUBGOAL_THEN `(Q1:B->bool) IN prime_fibre (k:A ring,m:B ring) (h:A->B) P /\
        Q2 IN prime_fibre (k,m) h P` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT]; ALL_TAC] THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_STRIP_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
        WFIB_PRIME_FIBRE_MEMBER) THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q1:B->bool`]
        WFIB_COMPLETION_EXTENSION) [13] THEN
    WFIB_USE_TAC
     (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q2:B->bool`]
        WFIB_COMPLETION_EXTENSION) [13] THEN
    SUBGOAL_THEN
     `(!u v. u IN ring_carrier (fraction_ring (adic_completion_ring
         (ring_of_integers (k:A ring)) P)) /\ v IN ring_carrier (fraction_ring
         (adic_completion_ring (ring_of_integers k) P))
             ==> adic_completion_field_hom (ring_of_integers k,ring_of_integers
                 (m:B ring)) (h:A->B) P Q1 (ring_add (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)) u v) =
                 ring_add (fraction_ring (adic_completion_ring
                     (ring_of_integers m) Q1)) (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers m) h P Q1 u)
                     (adic_completion_field_hom (ring_of_integers
                     k,ring_of_integers m) h P Q1 v)) /\
      (!u v. u IN ring_carrier (fraction_ring (adic_completion_ring
          (ring_of_integers k) P)) /\ v IN ring_carrier (fraction_ring
          (adic_completion_ring (ring_of_integers k) P))
             ==> adic_completion_field_hom (ring_of_integers k,ring_of_integers
                 m) h P Q2 (ring_add (fraction_ring (adic_completion_ring
                 (ring_of_integers k) P)) u v) =
                 ring_add (fraction_ring (adic_completion_ring
                     (ring_of_integers m) Q2)) (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers m) h P Q2 u)
                     (adic_completion_field_hom (ring_of_integers
                     k,ring_of_integers m) h P Q2 v))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_ADD THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    WFIB_LABEL_MP_TAC "co"
        [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] [] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:((num->A->bool)#(num->A->bool)->bool)`
     (X_CHOOSE_THEN `a2:((num->A->bool)#(num->A->bool)->bool)`
         STRIP_ASSUME_TAC)) THEN
    USE_THEN "mk" (MP_TAC o SPECL [`ring_1 (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P))`; `ring_0 (fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) P))`]) THEN
    USE_THEN "mk" (MP_TAC o SPECL [`ring_0 (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P))`; `ring_1 (fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) P))`]) THEN
    REWRITE_TAC[RING_0; RING_1] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `y2:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC)
        THEN
    DISCH_THEN(X_CHOOSE_THEN
        `y1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` STRIP_ASSUME_TAC)
        THEN
    WFIB_LABEL_MP_TAC "nt"
        [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
        `a1:((num->A->bool)#(num->A->bool)->bool)`;
        `a2:((num->A->bool)#(num->A->bool)->bool)`] [] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    WFIB_LABEL_MP_TAC "nt"
        [`y1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`; `ring_1
        (fraction_ring (adic_completion_ring (ring_of_integers (k:A ring))
        P))`; `ring_0 (fraction_ring (adic_completion_ring (ring_of_integers
        (k:A ring)) P))`]
      [RING_0; RING_1] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    WFIB_LABEL_MP_TAC "nt"
        [`y2:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`; `ring_0
        (fraction_ring (adic_completion_ring (ring_of_integers (k:A ring))
        P))`; `ring_1 (fraction_ring (adic_completion_ring (ring_of_integers
        (k:A ring)) P))`]
      [RING_0; RING_1] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `a2 = ring_0 (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P))` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN
       `ring_add (completion_fibre (k:A ring,m:B ring) (h:A->B) P) x y1 IN
           ring_carrier (completion_fibre (k,m) h P) /\
        ring_add (fraction_ring (adic_completion_ring (ring_of_integers k) P))
            a1 (ring_1 (fraction_ring (adic_completion_ring (ring_of_integers
            k) P))) IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\
        ring_add (fraction_ring (adic_completion_ring (ring_of_integers k) P))
            a2 (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers
            k) P))) IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\
        ring_add (completion_fibre (k,m) h P) x y1 Q1 =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h
            P Q1 (ring_add (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) a1 (ring_1 (fraction_ring
            (adic_completion_ring (ring_of_integers k) P)))) /\
        ring_add (completion_fibre (k,m) h P) x y1 Q2 =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h
            P Q2 (ring_add (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) a2 (ring_0 (fraction_ring
            (adic_completion_ring (ring_of_integers k) P))))`
      STRIP_ASSUME_TAC THENL
       [WFIB_UNLABELLED_TAC SIMP_TAC
         [RING_ADD; RING_0; RING_1; WFIB_FIBRE_COMPONENT];
        ALL_TAC] THEN
      WFIB_LABEL_MP_TAC "nt"
       [`ring_add (completion_fibre (k:A ring,m:B ring) (h:A->B) P) x y1`;
           `ring_add (fraction_ring (adic_completion_ring (ring_of_integers
           (k:A ring)) P)) a1 (ring_1 (fraction_ring (adic_completion_ring
           (ring_of_integers k) P)))`;
        `ring_add (fraction_ring (adic_completion_ring (ring_of_integers (k:A
            ring)) P)) a2 (ring_0 (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)))`] [] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      WFIB_LABEL_MP_TAC "pol"
          [`y1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] [] THEN
          ASM_REWRITE_TAC[] THEN
      WFIB_UNLABELLED_TAC SIMP_TAC [WFIB_RING_POLAR_SPLIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `a1 = ring_0 (fraction_ring (adic_completion_ring
        (ring_of_integers (k:A ring)) P))` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN
       `ring_add (completion_fibre (k:A ring,m:B ring) (h:A->B) P) x y2 IN
           ring_carrier (completion_fibre (k,m) h P) /\
        ring_add (fraction_ring (adic_completion_ring (ring_of_integers k) P))
            a1 (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers
            k) P))) IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\
        ring_add (fraction_ring (adic_completion_ring (ring_of_integers k) P))
            (ring_0 (fraction_ring (adic_completion_ring (ring_of_integers k)
            P))) (ring_1 (fraction_ring (adic_completion_ring (ring_of_integers
            k) P))) IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\
        ring_add (completion_fibre (k,m) h P) x y2 Q1 =
            adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h
            P Q1 (ring_add (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) a1 (ring_0 (fraction_ring
            (adic_completion_ring (ring_of_integers k) P)))) /\
        ring_add (completion_fibre (k,m) h P) x y2 Q2 =
        adic_completion_field_hom (ring_of_integers k,ring_of_integers m) h P
            Q2 (ring_add (fraction_ring (adic_completion_ring (ring_of_integers
            k) P)) (ring_0 (fraction_ring (adic_completion_ring
            (ring_of_integers k) P))) (ring_1 (fraction_ring
            (adic_completion_ring (ring_of_integers k) P))))`
      STRIP_ASSUME_TAC THENL
       [WFIB_UNLABELLED_TAC SIMP_TAC
         [RING_ADD; RING_0; RING_1; WFIB_FIBRE_COMPONENT];
        ALL_TAC] THEN
      WFIB_LABEL_MP_TAC "nt"
       [`ring_add (completion_fibre (k:A ring,m:B ring) (h:A->B) P) x y2`;
           `ring_add (fraction_ring (adic_completion_ring (ring_of_integers
           (k:A ring)) P)) a1 (ring_0 (fraction_ring (adic_completion_ring
           (ring_of_integers k) P)))`;
        `ring_add (fraction_ring (adic_completion_ring (ring_of_integers (k:A
            ring)) P)) (ring_0 (fraction_ring (adic_completion_ring
            (ring_of_integers k) P))) (ring_1 (fraction_ring
            (adic_completion_ring (ring_of_integers k) P)))`] [] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      WFIB_LABEL_MP_TAC "pol"
          [`y2:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] [] THEN
          ASM_REWRITE_TAC[] THEN
      WFIB_UNLABELLED_TAC SIMP_TAC [WFIB_RING_POLAR_SPLIT; RING_0];
      ALL_TAC] THEN
    USE_THEN "eq" MATCH_MP_TAC THEN
    WFIB_UNLABELLED_TAC SIMP_TAC [RING_0; WFIB_FIBRE_COMPONENT] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* W8: the units of K_P near 1 are norms; split, or a field with norm        *)
(* index 2.                                                                  *)
(* ------------------------------------------------------------------------- *)

let WFIB_FIBRE_NORMS_NEAR_1 = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P p0.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k}) /\
        p0 IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ adic_completion_abs (ring_of_integers
            k) P p0 < &1
        ==> ?n. !u. u IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\
                    adic_completion_abs (ring_of_integers k) P (ring_sub
                        (fraction_ring (adic_completion_ring (ring_of_integers
                        k) P)) u (ring_1 (fraction_ring (adic_completion_ring
                        (ring_of_integers k) P)))) <= adic_completion_abs
                        (ring_of_integers k) P p0 pow n
                    ==> ?t. ring_unit (completion_fibre (k,m) h P) t /\
                        algebra_norm (fraction_ring (adic_completion_ring
                        (ring_of_integers k) P),completion_fibre (k,m) h P)
                        (completion_fibre_hom (k,m) h P) t = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `p0:((num->A->bool)#(num->A->bool)->bool)`]
    WFIB_COMPLETION_SQUARES) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `u:((num->A->bool)#(num->A->bool)->bool)` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:((num->A->bool)#(num->A->bool)->bool)`) THEN
      ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:((num->A->bool)#(num->A->bool)->bool)`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_FIBRE_INTEGRAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `w:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)` (ASSUME_TAC o
      CONJUNCT1)) THEN
  SUBGOAL_THEN `a IN ring_carrier (fraction_ring (adic_completion_ring
      (ring_of_integers (k:A ring)) P))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `completion_fibre_hom (k:A ring,m:B ring) (h:A->B) P a` THEN
      CONJ_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`completion_fibre_hom (k:A ring,m:B ring) (h:A->B) P`;
      `fraction_ring (adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `completion_fibre (k:A ring,m:B ring) (h:A->B) P`; `2`;
      `w:num->((B->bool)->(num->B->bool)#(num->B->bool)->bool)`;
      `a:((num->A->bool)#(num->A->bool)->bool)`]
    ALGEBRA_TRACE_NORM_BASE_FREE_BASIS) THEN
  ASM_SIMP_TAC[RING_POW_2]);;

let WFIB_FIBRE_SPLIT_OR_FIELD = prove
 (`!(k:A ring) (m:B ring) (h:A->B) P p0 psi mu.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) h /\
            extension_degree (k,m) h = 2 /\ prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k}) /\ galois_extension (k,m) h /\
        p0 IN ring_carrier (fraction_ring (adic_completion_ring
            (ring_of_integers k) P)) /\ adic_completion_abs (ring_of_integers
            k) P p0 < &1
        ==> (?e. e IN ring_carrier (completion_fibre (k,m) h P) /\ ring_mul
            (completion_fibre (k,m) h P) e e = e /\
                 ~(e = ring_0 (completion_fibre (k,m) h P)) /\ ~(e = ring_1
                     (completion_fibre (k,m) h P))) \/
            (!x. x IN ring_carrier (completion_fibre (k,m) h P) /\ algebra_norm
                (fraction_ring (adic_completion_ring (ring_of_integers k)
                P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P)
                x = ring_0 (fraction_ring (adic_completion_ring
                (ring_of_integers k) P))
                 ==> x = ring_0 (completion_fibre (k,m) h P)) /\
            (!x. x IN ring_carrier (completion_fibre (k,m) h P) /\
                adic_completion_abs (ring_of_integers k) P (algebra_norm
                (fraction_ring (adic_completion_ring (ring_of_integers k)
                P),completion_fibre (k,m) h P) (completion_fibre_hom (k,m) h P)
                x) <= &1
                 ==> x IN weil_ball (fraction_ring (adic_completion_ring
                     (ring_of_integers k) P),completion_fibre (k,m) h
                     P,completion_fibre_hom (k,m) h P,adic_completion_abs
                     (ring_of_integers k) P,p0,psi,mu) (&0)) /\
            (!a b. ring_unit (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) a /\ ring_unit (fraction_ring
                (adic_completion_ring (ring_of_integers k) P)) b /\
                   ~(?t. ring_unit (completion_fibre (k,m) h P) t /\
                       algebra_norm (fraction_ring (adic_completion_ring
                       (ring_of_integers k) P),completion_fibre (k,m) h P)
                       (completion_fibre_hom (k,m) h P) t = a) /\
                   ~(?t. ring_unit (completion_fibre (k,m) h P) t /\
                       algebra_norm (fraction_ring (adic_completion_ring
                       (ring_of_integers k) P),completion_fibre (k,m) h P)
                       (completion_fibre_hom (k,m) h P) t = b)
                   ==> ?t. ring_unit (completion_fibre (k,m) h P) t /\
                           algebra_norm (fraction_ring (adic_completion_ring
                               (ring_of_integers k) P),completion_fibre (k,m) h
                               P) (completion_fibre_hom (k,m) h P) t = ring_mul
                               (fraction_ring (adic_completion_ring
                               (ring_of_integers k) P)) a b) /\
            (?n. !u. u IN ring_carrier (fraction_ring (adic_completion_ring
                (ring_of_integers k) P)) /\
                     adic_completion_abs (ring_of_integers k) P (ring_sub
                         (fraction_ring (adic_completion_ring (ring_of_integers
                         k) P)) u (ring_1 (fraction_ring (adic_completion_ring
                         (ring_of_integers k) P)))) <= adic_completion_abs
                         (ring_of_integers k) P p0 pow n
                     ==> ?t. ring_unit (completion_fibre (k,m) h P) t /\
                         algebra_norm (fraction_ring (adic_completion_ring
                         (ring_of_integers k) P),completion_fibre (k,m) h P)
                         (completion_fibre_hom (k,m) h P) t = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
    WFIB_PRIME_FIBRE_CASES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [DISJ2_TAC;
    DISJ1_TAC THEN MATCH_MP_TAC WFIB_FIBRE_SPLIT_IDEMPOTENT THEN
    MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(Q:B->bool) IN prime_fibre (k:A ring,m:B ring) (h:A->B) P`
      ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  WFIB_USE_STRIP_TAC
   (ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
      WFIB_PRIME_FIBRE_MEMBER) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    WFIB_FIBRE_FIELD_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "abs")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nu"))) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
        STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`;
                   `p0:((num->A->bool)#(num->A->bool)->bool)`;
                       `psi:((num->A->bool)#(num->A->bool)->bool)->complex`;
                   `mu:((B->bool)->(num->B->bool)#(num->B->bool)->bool)
                       measure_space`] WFIB_FIBRE_BALL_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:B ring`; `h:A->B`; `P:A->bool`]
      WFIB_FIBRE_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING; FORALL_UNWIND_THM2] THEN
    WFIB_LABEL_MP_TAC "abs"
        [`x:((B->bool)->(num->B->bool)#(num->B->bool)->bool)`] [] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    USE_THEN "nu" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY X_GEN_TAC [`a:((num->A->bool)#(num->A->bool)->bool)`;
        `b:((num->A->bool)#(num->A->bool)->bool)`] THEN STRIP_TAC THEN
    MATCH_MP_TAC WFIB_COMPLETION_NORM_INDEX THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC WFIB_FIBRE_NORMS_NEAR_1 THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The statement.                                                            *)
(* ========================================================================= *)

let WEIL_DATUM_COMPLETION_FIBRE = prove
 (`!(k:A ring) (m:A ring) P p0 mu.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ p0 IN ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
       adic_completion_abs (ring_of_integers k) P p0 = inv(&(ideal_norm
       (ring_of_integers k) P)) /\ haar_measure (ring_additive_group
       (completion_fibre (k,m) I P)) (product_topology (prime_fibre (k,m) I P)
       (\Q. adic_completion_field_topology (ring_of_integers m) Q)) mu
   ==> weil_datum (fraction_ring(adic_completion_ring (ring_of_integers k)
       P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
       P,adic_completion_abs (ring_of_integers k) P,p0,standard_local_character
       k P,mu) (additive_character_level (fraction_ring(adic_completion_ring
       (ring_of_integers k) P),adic_completion_abs (ring_of_integers k) P,p0)
       (standard_local_character k P)) (product_topology (prime_fibre (k,m) I
       P) (\Q. adic_completion_field_topology (ring_of_integers m) Q)) /\
       &0 <= additive_character_level (fraction_ring(adic_completion_ring
           (ring_of_integers k) P),adic_completion_abs (ring_of_integers k)
           P,p0) (standard_local_character k P) /\
       weil_ball (fraction_ring(adic_completion_ring (ring_of_integers k)
           P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
           P,adic_completion_abs (ring_of_integers k)
           P,p0,standard_local_character k P,mu) (&0) = cartesian_product
           (prime_fibre (k,m) I P) (\Q. IMAGE (ring_fractionate
           (adic_completion_ring (ring_of_integers m) Q) {a | ring_regular
           (adic_completion_ring (ring_of_integers m) Q) a})
           (ring_carrier(adic_completion_ring (ring_of_integers m) Q))) /\
       {x | x IN weil_ball (fraction_ring(adic_completion_ring
           (ring_of_integers k) P),completion_fibre (k,m) I
           P,completion_fibre_hom (k,m) I P,adic_completion_abs
           (ring_of_integers k) P,p0,standard_local_character k P,mu) (&0) /\
           adic_completion_abs (ring_of_integers k) P (algebra_norm
           (fraction_ring(adic_completion_ring (ring_of_integers k)
           P),completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P) x) =
           &1} = semilocal_integral_units (k,m) I P /\
       (!x. x IN ring_carrier (completion_fibre (k,m) I P)
            ==> algebra_norm (fraction_ring(adic_completion_ring
                (ring_of_integers k) P),completion_fibre (k,m) I P)
                (completion_fibre_hom (k,m) I P) x =
                ring_product (fraction_ring(adic_completion_ring
                    (ring_of_integers k) P)) (prime_fibre (k,m) I P)
                  (\Q. algebra_norm (fraction_ring(adic_completion_ring
                      (ring_of_integers k)
                      P),fraction_ring(adic_completion_ring (ring_of_integers
                      m) Q))
                         (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers m) I P Q) (x Q)) /\
                algebra_trace (fraction_ring(adic_completion_ring
                    (ring_of_integers k) P),completion_fibre (k,m) I P)
                    (completion_fibre_hom (k,m) I P) x =
                ring_sum (fraction_ring(adic_completion_ring (ring_of_integers
                    k) P)) (prime_fibre (k,m) I P)
                  (\Q. algebra_trace (fraction_ring(adic_completion_ring
                      (ring_of_integers k)
                      P),fraction_ring(adic_completion_ring (ring_of_integers
                      m) Q))
                         (adic_completion_field_hom (ring_of_integers
                             k,ring_of_integers m) I P Q) (x Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] NUMBER_FIELD_QUADRATIC_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `P:A->bool`;
       `p0:((num->A->bool)#(num->A->bool)->bool)`] WFIB_COMPLETION_DATUM)
   [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11] THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `P:A->bool`;
       `p0:((num->A->bool)#(num->A->bool)->bool)`]
      WFIB_STANDARD_LOCAL_CHARACTER_LEVEL_POS) [0] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    is_var(rand(lhs(concl th))) &&
    fst(dest_var(rand(lhs(concl th)))) = "p0")) THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) [0] THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
       `p0:((num->A->bool)#(num->A->bool)->bool)`;
            `standard_local_character (k:A ring) P`;
            `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                measure_space`] WFIB_FIBRE_BALL_0) [0] THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
       `p0:((num->A->bool)#(num->A->bool)->bool)`;
            `standard_local_character (k:A ring) P`;
            `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                measure_space`] WFIB_FIBRE_UNITS) [0] THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
       `p0:((num->A->bool)#(num->A->bool)->bool)`;
            `standard_local_character (k:A ring) P`;
            `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                measure_space`] WFIB_FIBRE_BALLS) [0; 1] THEN
  WFIB_USE_TAC
   (ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
       `p0:((num->A->bool)#(num->A->bool)->bool)`;
            `standard_local_character (k:A ring) P`;
            `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                measure_space`] WFIB_FIBRE_SPLIT_OR_FIELD) [0] THEN
  REWRITE_TAC[weil_datum] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC WFIB_FIBRE_INTEGRAL_BASIS THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        STRIP_TAC THEN
    MATCH_MP_TAC WFIB_FIBRE_POLAR_NONDEGENERATE THEN
    MAP_EVERY EXISTS_TAC
     [`p0:((num->A->bool)#(num->A->bool)->bool)`; `standard_local_character
         (k:A ring) P`;
      `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`] THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC WFIB_FIBRE_HAAR_SCALE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
        DISCH_TAC THEN
    MATCH_MP_TAC WFIB_FIBRE_NORM_TRACE THEN ASM_REWRITE_TAC[]]);;

the_interface := weilfibre_saved_interface;;
