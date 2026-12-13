(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the concrete *)
(* theta kernel datum of FLT/thetakernel.ml, the analysis of its             *)
(* evaluation ev: the finite part is a Schwartz-Bruhat function, ev v is     *)
(* summable over the field and continuous, it has a Gaussian times           *)
(* Schwartz-Bruhat majorant on compact sets of pairs, it is continuous in    *)
(* the pair, and it is an adelic pure tensor.                                *)
(*                                                                           *)
(* Setting: k and m number fields on one type A, m of degree 2 over k (the   *)
(* inclusion is I), k without real embedding, chi a Hecke character of m of  *)
(* finite order. Notation of this header: S = theta_weil_space (k,m), act =  *)
(* theta_weil_act (k,m), ev = theta_weil_ev (k,m); a vector v of S is a pair *)
(* (par,fam) of Gaussian parameters par v = (b,al,be) at the infinite places *)
(* v of k and of functions fam P on the completion fibre at the nonzero      *)
(* primes P of k; ev (par,fam) x = (the product over the places of the       *)
(* Gaussians at the components of FST x) * (the product over the primes of   *)
(* fam P at the components of SND x over P). The pairs are theta_pairs (k,m) *)
(* with the subspace topology of PT = prod_topology (general_linear_topology *)
(* (adele_ring k) (adele_topology k)) (idele_topology m).                    *)
(*                                                                           *)
(* The statements:                                                           *)
(* THETA_WEIL_FAM_SCHWARTZ_BRUHAT                                            *)
(*     For (par,fam) in S the finite part y |-> theta_weil_fam_ev (k,m) fam  *)
(*     (0,y) is schwartz_bruhat on the finite adeles of m (locally constant  *)
(*     with compact closure of the support).                                 *)
(* THETA_WEIL_K6_SUMMABLE                                                    *)
(*     Clause K6, first half: for v in S the function x |-> ev v (the        *)
(*     principal adele of x) is family_summable over m, and ev v is          *)
(*     continuous on the adeles of m.                                        *)
(* THETA_WEIL_K8                                                             *)
(*     Clause K8: for v in S and an adele x of m the map p |-> ev (act p v)  *)
(*     x is continuous on the pairs.                                         *)
(* THETA_WEIL_K7                                                             *)
(*     Clause K7: for a compact set C of pairs and v in S there are a0, c0   *)
(*     and H with c0 > 0, H >= 0, (\y. Cx(H y)) schwartz_bruhat on the       *)
(*     finite adeles of m, and norm(ev (act p v) x) <= a0 * exp(--c0 * (the  *)
(*     sum over the embeddings g of m of norm(FST x g) pow 2)) * H(SND x)    *)
(*     for p in C and x an adele of m.                                       *)
(* THETA_WEIL_EV_PURE_TENSOR                                                 *)
(*     For v in S, ev v is an adelic_pure_tensor m: a mixed_schwartz         *)
(*     function of mixed_space_map m (FST x) times a schwartz_bruhat         *)
(*     function of SND x.                                                    *)
(*                                                                           *)
(* Further theorems:                                                         *)
(* TBND_FAM_EV_LOCALLY_CONSTANT, TBND_FAM_EV_COMPACT_SUPPORT                 *)
(*     The two halves of the first statement.                                *)
(* TBND_PAR_EV_NORM, TBND_PAR_EV_BOUND, TBND_EV_BOUND                        *)
(*     The norm of the Gaussian part is the product over the places v of     *)
(*     sqrt(al be) exp(--(2 pi (al |z(E1 v)|^2 + be |z(E2 v)|^2))); if e <=  *)
(*     al, be at every place then norm(ev (par,fam) x) <= (the product of    *)
(*     the sqrt(al be)) * exp(--(pi e) * (the sum over the embeddings g of m *)
(*     of norm(FST x g) pow 2)) * (the norm of the finite part at SND x).    *)
(* TBND_EV_CONTINUOUS, TBND_EV_SUMMABLE, TBND_EV_ACT_CONTINUOUS,             *)
(* TBND_EV_ACT_MAJORANT                                                      *)
(*     The two halves of K6 (first half), K8 and K7 for a pair (par,fam).    *)
(* TBND_FAM_STABILIZER, TBND_FAM_ACT_LOCALLY_CONSTANT                        *)
(*     For (par,fam) in S an open set of PT contains the unit pair and its   *)
(*     pairs q fix the family: theta_weil_fam_act (k,m) q fam = fam; so      *)
(*     every pair p0 has an open neighbourhood in PT on whose pairs p the    *)
(*     family theta_weil_fam_act (k,m) p fam is that of p0.                  *)
(* TBND_PAR_ACT_CONTINUOUS                                                   *)
(*     The three components of the parameter theta_weil_par_act (k,m) p par  *)
(*     v at a place v are continuous in the pair p.                          *)
(* TBND_PLACES_OVER, TBND_PAR_EV_SHAPE                                       *)
(*     Every infinite place of m is the place of theta_weil_emb1 (k,m) v or  *)
(*     of theta_weil_emb2 (k,m) v for a place v of k; the Gaussian part as a *)
(*     constant times the function of WEIL_ARCH_SCHWARTZ in the coordinates  *)
(*     z(infinite_place_embedding m w), w a place of m.                      *)
(*                                                                           *)
(* Route. Finite part: for a finite adele y of m only finitely many primes P *)
(* of k have fam P <> the indicator of the integers or y not integral over P *)
(* (THETA_WEIL_COMPONENTS_INTEGRAL and the definition of S). Near a point    *)
(* the factors at these primes are constant (WEIL_SCHWARTZ_BRUHAT; the       *)
(* restriction of a finite adele of m to the fibre over P is continuous),    *)
(* and the adeles that are integral over all other primes form an open box;  *)
(* the support lies in a compact box. Summability: TBND_EV_BOUND (WEIL_ARCH_ *)
(* BOUND, THETA_WEIL_EMBEDDINGS) and the lattice sums of FLT/thetasum.       *)
(* ml (THSM_GAUSSIAN_LATTICE_USUMMABLE). K8: the parameters are continuous   *)
(* in p (WEIL_ARCH_ACT_CONTINUOUS, _GAUSS_CONTINUOUS; the entries of an      *)
(* adelic matrix and the components of an idele at an embedding are          *)
(* continuous on PT); the family is locally constant in p: the pairs (g,h)   *)
(* with g congruent to 1 at finitely many primes (WEIL_REP_SMOOTH) and       *)
(* integral at the others (TACT_PAIR_IND_AT), h near 1 respectively a        *)
(* unit there, form an open set that fixes the family; translate it by the   *)
(* inverse of p0 and use THETA_WEIL_K1. K7: a compact set of pairs meets     *)
(* finitely many of these neighbourhoods, so finitely many families occur,   *)
(* H = the sum of the norms of their finite parts; al, be are continuous and *)
(* positive, so bounded below, and the product of the sqrt(al be) is bounded *)
(* above. Pure tensor: the value of an infinite adele z at an embedding g is *)
(* z or cnj z at the chosen embedding of the place of g, so the product of   *)
(* the Gaussians is the function of WEIL_ARCH_SCHWARTZ with coefficients     *)
(* that are sums over the places of k; its weights are positive because      *)
(* every place of m lies over a place of k (the sum identity of THETA_WEIL_  *)
(* EMBEDDINGS at the indicator adele of a place); the constant goes to the   *)
(* finite part.                                                              *)
(*                                                                           *)
(* The first sections hold general lemmas (no theta notion). Theorems of     *)
(* the other files that are used: those of FLT/thetaplaces.ml and            *)
(* thetainfinite.ml; of thetaaction.ml THETA_WEIL_K1, TACT_PAIR_IND_AT; of   *)
(* weilfourier.ml WEIL_SCHWARTZ_BRUHAT; of weilrep.ml WEIL_REP_SMOOTH; of    *)
(* weilarch.ml WEIL_ARCH_BOUND, _ACT_CONTINUOUS,                             *)
(* _GAUSS_CONTINUOUS, _SCHWARTZ. Loading: the nine needs lines below in      *)
(* this order (thetasum.ml first: its chain has 100/fourier.ml, which        *)
(* loads only early); the file sets its numeral priorities and puts the      *)
(* interface back at its end.                                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetabounds_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilrep.ml";;
type_invention_error := false;;
needs "FLT/weilvectors.ml";;
type_invention_error := false;;
needs "FLT/weilarch.ml";;
type_invention_error := false;;
needs "FLT/thetaplaces.ml";;
type_invention_error := false;;
needs "FLT/thetainfinite.ml";;
type_invention_error := false;;
needs "FLT/thetaaction.ml";;
type_invention_error := thetabounds_saved_tie;;

let thetabounds_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The types of an adele, of a finite adele (an element of a completion      *)
(* fibre has the same type) and of an element of a completion of a field on  *)
(* the type A (abbreviations for this file only: removed at the end).        *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("tbnd_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("tbnd_fin",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;
new_type_abbrev("tbnd_loc",`:(num->A->bool)#(num->A->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: unordered sums, locally constant maps.                    *)
(* ------------------------------------------------------------------------- *)

let TBND_USUMMABLE_COMPARISON = prove
 (`!(s:A->bool) (f:A->real^N) (g:A->real^M) a.
        family_summable s g /\ (!x. x IN s ==> norm(f x) <= a * norm(g x))
        ==> family_summable s f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `b:real`) ASSUME_TAC) THEN
  EXISTS_TAC `abs a * b` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum t (\x:A. a * norm((g:A->real^M) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
    ASM_SIMP_TAC[SUM_POS_LE; NORM_POS_LE]]);;

let TBND_LOCALLY_CONSTANT = prove
 (`!(top:A topology) (f:A->B).
        (!s. open_in top {x | x IN topspace top /\ f x IN s}) <=>
        (!x. x IN topspace top
             ==> ?u. open_in top u /\ x IN u /\ !y. y IN u ==> f y = f x)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXISTS_TAC `{y:A | y IN topspace top /\ (f:A->B) y IN {f x}}` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN SIMP_TAC[];
    X_GEN_TAC `s:B->bool` THEN ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    ASM_MESON_TAC[SUBSET]]);;

let TBND_LOCALLY_CONSTANT_FINITE_IMAGE = prove
 (`!(top:A topology) (f:A->B) c.
        compact_in top c /\
        (!x. x IN c
             ==> ?u. open_in top u /\ x IN u /\
                     !y. y IN u /\ y IN c ==> f y = f x)
        ==> FINITE(IMAGE f c)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_IMAGE_COMPACT_IN_DISCRETE_TOPOLOGY THEN
  MAP_EVERY EXISTS_TAC [`subtopology top (c:A->bool)`; `(:B)`] THEN
  ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL] THEN
  REWRITE_TAC[CONTINUOUS_MAP_INTO_DISCRETE_TOPOLOGY; IN_UNIV] THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; OPEN_IN_SUBTOPOLOGY] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u INTER c:A->bool` THEN
  ASM_REWRITE_TAC[IN_INTER] THEN ASM_MESON_TAC[]);;

let TBND_LOCALLY_CONSTANT_FINITE = prove
 (`!(top:A topology) (f:K->A->B) s x.
        FINITE s /\ x IN topspace top /\
        (!i. i IN s
             ==> ?u. open_in top u /\ x IN u /\
                     !y. y IN u ==> f i y = f i x)
        ==> ?w. open_in top w /\ x IN w /\
                !i y. i IN s /\ y IN w ==> f i y = f i x`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `topspace top:A->bool` THEN
    ASM_REWRITE_TAC[OPEN_IN_TOPSPACE; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u INTER w:A->bool` THEN REWRITE_TAC[IN_INTER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]);;

let TBND_OPEN_IN_CONJ = prove
 (`!(top:A topology) P Q.
        open_in top {x | x IN topspace top /\ P x} /\
        open_in top {x | x IN topspace top /\ Q x}
        ==> open_in top {x | x IN topspace top /\ P x /\ Q x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | x IN topspace top /\ P x /\ Q x} =
    {x | x IN topspace top /\ P x} INTER {x | x IN topspace top /\ Q x}`
  SUBST1_TAC THENL [SET_TAC[]; ASM_SIMP_TAC[OPEN_IN_INTER]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: Schwartz-Bruhat functions.                                *)
(* ------------------------------------------------------------------------- *)

let TBND_SCHWARTZ_BRUHAT_COMPOSE = prove
 (`!(top:A topology) (h:A->complex) (g:complex->complex).
        schwartz_bruhat top h /\ g(Cx(&0)) = Cx(&0)
        ==> schwartz_bruhat top (\x. g(h x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `{z:complex | (g:complex->complex) z IN s}`) THEN
    REWRITE_TAC[IN_ELIM_THM];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `(top:A topology) closure_of
                {x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))}` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MONO THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let TBND_SCHWARTZ_BRUHAT_ADD = prove
 (`!(top:A topology) (f:A->complex) g.
        schwartz_bruhat top f /\ schwartz_bruhat top g
        ==> schwartz_bruhat top (\x. f x + g x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[schwartz_bruhat; TBND_LOCALLY_CONSTANT] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "f") ASSUME_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "g") ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REMOVE_THEN "f" (MP_TAC o SPEC `x:A`) THEN
    REMOVE_THEN "g" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u INTER v:A->bool` THEN REWRITE_TAC[IN_INTER] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC
     `(top:A topology) closure_of
        {x | x IN topspace top /\ ~((f:A->complex) x = Cx(&0))} UNION
      top closure_of
        {x | x IN topspace top /\ ~((g:A->complex) x = Cx(&0))}` THEN
    ASM_SIMP_TAC[COMPACT_IN_UNION; CLOSED_IN_CLOSURE_OF] THEN
    REWRITE_TAC[GSYM CLOSURE_OF_UNION] THEN
    MATCH_MP_TAC CLOSURE_OF_MONO THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(f:A->complex) x = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN SIMP_TAC[]]);;

let TBND_SCHWARTZ_BRUHAT_VSUM = prove
 (`!(top:A topology) (f:K->A->complex) s.
        FINITE s /\ (!i. i IN s ==> schwartz_bruhat top (f i))
        ==> schwartz_bruhat top (\x. vsum s (\i. f i x))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT; COMPLEX_VEC_0;
           SCHWARTZ_BRUHAT_ZERO] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `s:K->bool`] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`top:A topology`; `(f:K->A->complex) j`;
    `\x:A. vsum s (\i:K. (f:K->A->complex) i x)`]
   TBND_SCHWARTZ_BRUHAT_ADD) THEN
  ASM_SIMP_TAC[ETA_AX]);;

let TBND_SCHWARTZ_BRUHAT_CONTINUOUS = prove
 (`!(top:A topology) (f:A->complex).
        schwartz_bruhat top f ==> continuous_map (top,euclidean) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: products, compact sets (corollaries of theorems of        *)
(* Multivariate/complex_algebra.ml and Multivariate/metric.ml).              *)
(* ------------------------------------------------------------------------- *)

let TBND_CPRODUCT_EQ_0_SUPPORT = prove
 (`!(s:K->bool) (f:K->complex) a.
        FINITE {x | x IN s /\ ~(f x = Cx(&1))} /\ a IN s /\ f a = Cx(&0)
        ==> cproduct s f = Cx(&0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CPRODUCT_EQ_0_GEN] THEN
  EXISTS_TAC `a:K` THEN ASM_REWRITE_TAC[]);;

let TBND_COMPACT_BOUNDED_ABOVE = prove
 (`!(top:A topology) (f:A->real) c.
        compact_in top c /\
        continuous_map (subtopology top c,euclideanreal) f
        ==> ?b. !x. x IN c ==> f x <= b`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `c:A->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `f:A->real`; `c:A->bool`]
    CONTINUOUS_MAP_ATTAINS_SUP) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let TBND_COMPACT_POSITIVE_LOWER_BOUND = prove
 (`!(top:A topology) (f:A->real) c.
        compact_in top c /\
        continuous_map (subtopology top c,euclideanreal) f /\
        (!x. x IN c ==> &0 < f x)
        ==> ?e. &0 < e /\ !x. x IN c ==> e <= f x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `c:A->bool = {}` THENL
   [EXISTS_TAC `&1:real` THEN ASM_REWRITE_TAC[NOT_IN_EMPTY; REAL_LT_01];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `f:A->real`; `c:A->bool`]
    CONTINUOUS_MAP_ATTAINS_INF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(f:A->real) a` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: restricted products.                                      *)
(* ------------------------------------------------------------------------- *)

let TBND_CONTINUOUS_MAP_RESTRICTION = prove
 (`!k (tops:K->A topology) u s.
        (!i. i IN k ==> open_in (tops i) (u i)) /\ s SUBSET k
        ==> continuous_map
             (restricted_product_topology k tops u,product_topology s tops)
             (RESTRICTION s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RESTRICTED_PRODUCT_PROJECTION THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[]);;

let TBND_RESTRICTED_PRODUCT_FIBRE_BOX = prove
 (`!k (tops:K->A topology) u (fbr:J->K->bool) jj t.
        (!i. i IN k ==> open_in (tops i) (u i)) /\
        FINITE t /\ t SUBSET jj /\
        (!j. j IN jj ==> FINITE(fbr j) /\ fbr j SUBSET k) /\
        (!i. i IN k ==> ?j. j IN jj /\ i IN fbr j) /\
        (!j j' i. j IN jj /\ j' IN jj /\ i IN fbr j /\ i IN fbr j'
                  ==> j = j')
        ==> open_in (restricted_product_topology k tops u)
             {y | y IN topspace(restricted_product_topology k tops u) /\
                  !j. j IN jj /\ ~(j IN t)
                      ==> !i. i IN fbr j ==> y i IN u i}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {i:K | ?j:J. j IN t /\ i IN fbr j}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM UNIONS_IMAGE; FINITE_UNIONS] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y:K->A | y IN topspace(restricted_product_topology k tops u) /\
              !j:J. j IN jj /\ ~(j IN t)
                    ==> !i. i IN fbr j ==> y i IN u i} =
    cartesian_product k
     (\i. if ?j. j IN t /\ i IN fbr j then topspace(tops i) else u i)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_TOPSPACE];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:K->A` THEN
  REWRITE_TAC[IN_ELIM_THM; TOPSPACE_RESTRICTED_PRODUCT_TOPOLOGY;
              IN_CARTESIAN_PRODUCT] THEN
  ASM_CASES_TAC `EXTENSIONAL k (y:K->A)` THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    DISCH_THEN(LABEL_TAC "box") THEN
    SUBGOAL_THEN
     `!i:K. i IN k /\ ~(?j:J. j IN t /\ i IN fbr j) ==> (y:K->A) i IN u i`
    (LABEL_TAC "out") THENL
     [X_GEN_TAC `i:K` THEN STRIP_TAC THEN
      REMOVE_THEN "box" (MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REMOVE_THEN "box" (MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_SMT_TAC[OPEN_IN_SUBSET; SUBSET];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      X_GEN_TAC `j:J` THEN STRIP_TAC THEN X_GEN_TAC `i:K` THEN
      DISCH_TAC THEN USE_THEN "out" MATCH_MP_TAC THEN
      ASM_MESON_TAC[SUBSET]]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the primes of an extension over a prime of the base.      *)
(* ------------------------------------------------------------------------- *)

let TBND_PRIME_FIBRE = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> FINITE(prime_fibre (k,m) I P) /\
            prime_fibre (k,m) I P SUBSET
            {Q | prime_ideal (ring_of_integers m) Q /\
                 ~(Q = {ring_0(ring_of_integers m)})}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  REWRITE_TAC[prime_fibre; SUBSET; IN_ELIM_THM] THEN SMT_TAC[]);;

let TBND_PRIME_BELOW = prove
 (`!(k:A ring) (m:A ring) Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers m) Q /\
        ~(Q = {ring_0(ring_of_integers m)})
        ==> ?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                Q IN prime_fibre (k,m) I P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `Q:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; prime_fibre; IN_ELIM_THM] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[]);;

let TBND_PRIME_FIBRE_UNIQUE = prove
 (`!(k:A ring) (m:A ring) P P' Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k}) /\
        Q IN prime_fibre (k,m) I P /\ Q IN prime_fibre (k,m) I P'
        ==> P = P'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P':A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: balls of a completion are open.                           *)
(* ------------------------------------------------------------------------- *)

let TBND_ADIC_BALL_OPEN = prove
 (`!(k:A ring) P c n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        c IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> open_in (adic_completion_field_topology (ring_of_integers k) P)
             {y | y IN ring_carrier
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) P)) /\
                  adic_completion_abs (ring_of_integers k) P
                   (ring_sub
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)) y c) <=
                  inv(&(ideal_norm (ring_of_integers k) P)) pow n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0 (ring_of_integers (k:A ring))})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC `r = ring_of_integers (k:A ring)` THEN
  ABBREV_TAC `kp = fraction_ring(adic_completion_ring (r:A ring) P)` THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `y:tbnd_loc` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `y:tbnd_loc`; `&n:int`]
    ADIC_COMPLETION_FIELD_VALUATION_BALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC (rand(concl th))) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
  X_GEN_TAC `z:tbnd_loc` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub kp (z:tbnd_loc) c =
    ring_sub kp (ring_sub kp y c) (ring_sub kp y z)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_RULE
     `ring_sub (r:B ring) (ring_sub r y c) (ring_sub r y z) =
      ring_sub r z c`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_abs r P (ring_sub kp (y:tbnd_loc) z) <=
    inv(&(ideal_norm (r:A ring) P)) pow n`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `ring_sub kp (y:tbnd_loc) z = ring_0 kp` THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "kp" THEN
      REWRITE_TAC[ADIC_COMPLETION_ABS_0] THEN MATCH_MP_TAC REAL_POW_LE THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `ring_sub kp (y:tbnd_loc) z`]
      ADIC_COMPLETION_ABS_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_POW_INV; GSYM(CONJUNCT2 REAL_ZPOW_POW)] THEN
    MATCH_MP_TAC REAL_ZPOW_MONO THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE; INT_LE_NEG2;
                    ARITH_RULE `1 <= n <=> ~(n = 0)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `ring_sub kp (y:tbnd_loc) c`;
                 `ring_sub kp (y:tbnd_loc) z`] ADIC_COMPLETION_ABS_SUB_LE) THEN
  ASM_SIMP_TAC[RING_SUB] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the components of adeles, ideles and adelic matrices are  *)
(* continuous.                                                               *)
(* ------------------------------------------------------------------------- *)

let TBND_ADELE_COMPONENT_CONTINUOUS = prove
 (`!(k:A ring) g.
        g IN complex_embeddings k
        ==> continuous_map (adele_topology k,euclidean)
                           (\x:tbnd_adele. FST x g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:tbnd_adele. FST x (g:A->complex)) = (\z. z g) o FST`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[adele_topology; CONTINUOUS_MAP_FST;
               CONTINUOUS_MAP_INFINITE_ADELE_EVAL]);;

let TBND_PAIRS_ENTRY_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) i j.
        number_field k /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (idele_topology m),
              adele_topology k)
             (\p:tbnd_adele^2^2#tbnd_adele. (FST p)$i$j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:tbnd_adele^2^2#tbnd_adele. (FST p)$i$j) = (\g. g$i$j) o FST`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
    (tbnd_adele^2^2)topology` THEN
  REWRITE_TAC[CONTINUOUS_MAP_FST] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
                 `i:num`; `j:num`]
    (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_ENTRY)) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; DIMINDEX_2]);;

let TBND_PAIRS_ENTRY_COMPONENT_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) g i j.
        number_field k /\ g IN complex_embeddings k /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (idele_topology m),
              euclidean)
             (\p:tbnd_adele^2^2#tbnd_adele. FST((FST p)$i$j) g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:tbnd_adele^2^2#tbnd_adele. FST((FST p)$i$j) (g:A->complex)) =
    (\x:tbnd_adele. FST x g) o (\p. (FST p)$i$j)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[TBND_ADELE_COMPONENT_CONTINUOUS;
               TBND_PAIRS_ENTRY_CONTINUOUS]);;

let TBND_PAIRS_ENTRY_FINITE_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) i j.
        number_field k /\ 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (idele_topology m),
              finite_adele_topology (ring_of_integers k))
             (\p:tbnd_adele^2^2#tbnd_adele. SND((FST p)$i$j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:tbnd_adele^2^2#tbnd_adele. SND((FST p)$i$j)) =
    SND o (\p. (FST p)$i$j)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[TBND_PAIRS_ENTRY_CONTINUOUS] THEN
  REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND]);;

let TBND_PAIRS_IDELE_COMPONENT_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) g.
        number_field m /\ g IN complex_embeddings m
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (idele_topology m),
              euclidean)
             (\p:tbnd_adele^2^2#tbnd_adele. FST(SND p) g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:tbnd_adele^2^2#tbnd_adele. FST(SND p) (g:A->complex)) =
    (\x:tbnd_adele. FST x g) o SND`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (m:A ring)` THEN
  REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
  SUBGOAL_THEN
   `(\x:tbnd_adele. FST x (g:A->complex)) = (\x. FST x g) o (\x. x)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `adele_topology (m:A ring)` THEN
  ASM_SIMP_TAC[TBND_ADELE_COMPONENT_CONTINUOUS;
               CONTINUOUS_MAP_IDELE_INCLUSION]);;

let TBND_PAIRS_IDELE_FINITE_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring).
        continuous_map
         (prod_topology
           (general_linear_topology (adele_ring k) (adele_topology k))
           (idele_topology m),
          finite_idele_topology (ring_of_integers m))
         (\p:tbnd_adele^2^2#tbnd_adele. SND(SND p))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\p:tbnd_adele^2^2#tbnd_adele. SND(SND p)) = SND o SND`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (m:A ring)` THEN
  REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
  REWRITE_TAC[idele_topology; CONTINUOUS_MAP_SND]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the Weil datum (the clauses used here; 0 is in every      *)
(* ball).                                                                    *)
(* ------------------------------------------------------------------------- *)

let TBND_WEIL_DATUM_CLAUSES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> nonarchimedean_absolute_value k nv /\ &0 < nv p0 /\
            ring_homomorphism (k,l) h /\
            (?w. free_basis (k,l) h 2 w) /\
            topological_group (ring_additive_group l) top /\
            (!j. compact_in top (weil_ball (k,l,h,nv,p0,psi,mu) j) /\
                 open_in top (weil_ball (k,l,h,nv,p0,psi,mu) j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[weil_datum; haar_measure] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let TBND_WEIL_BALL_0 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top.
        weil_datum (k,l,h,nv,p0,psi,mu) n top
        ==> !j. ring_0 l IN weil_ball (k,l,h,nv,p0,psi,mu) j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TBND_WEIL_DATUM_CLAUSES) THEN
  GEN_TAC THEN REWRITE_TAC[weil_ball; IN_ELIM_THM; RING_0] THEN
  SUBGOAL_THEN
   `algebra_norm (k,l) (h:A->B) (ring_0 l) = ring_0 k /\
    algebra_trace (k,l) (h:A->B) (ring_0 l) = ring_0 k`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[ALGEBRA_TRACE_0] THEN
    MATCH_MP_TAC ALGEBRA_NORM_0_FREE_BASIS THEN
    MAP_EVERY EXISTS_TAC [`2`; `w:num->B`] THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP ABSOLUTE_VALUE_0) THEN
  ASM_SIMP_TAC[REAL_ZPOW_LE; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The datum at a prime: the topology of the fibre and its balls.            *)
(* ------------------------------------------------------------------------- *)

let TBND_LOCAL_FACTS = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> topological_group
             (ring_additive_group (completion_fibre (k,m) I P))
             (product_topology (prime_fibre (k,m) I P)
               (\Q. adic_completion_field_topology (ring_of_integers m) Q)) /\
            (!j. compact_in
                  (product_topology (prime_fibre (k,m) I P)
                    (\Q. adic_completion_field_topology
                           (ring_of_integers m) Q))
                  (weil_ball (theta_weil_local (k,m) P) j) /\
                 open_in
                  (product_topology (prime_fibre (k,m) I P)
                    (\Q. adic_completion_field_topology
                           (ring_of_integers m) Q))
                  (weil_ball (theta_weil_local (k,m) P) j)) /\
            (!j. ring_0 (completion_fibre (k,m) I P) IN
                 weil_ball (theta_weil_local (k,m) P) j) /\
            ring_1 (completion_fibre (k,m) I P) IN
            weil_ball (theta_weil_local (k,m) P) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TBND_WEIL_BALL_0 o
    REWRITE_RULE[theta_weil_local]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TBND_WEIL_DATUM_CLAUSES o
    REWRITE_RULE[theta_weil_local]) THEN
  REWRITE_TAC[GSYM theta_weil_local] THEN STRIP_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  SIMP_TAC[IN_SUBRING_1; SUBRING_ADIC_COMPLETION_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The group of pairs: membership, translation by the inverse of a pair.     *)
(* ------------------------------------------------------------------------- *)

let TBND_IN_PAIRS = prove
 (`!(k:A ring) (m:A ring) (g:tbnd_adele^2^2) h.
        (g,h) IN theta_pairs (k,m) <=>
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (adele_ring m) h /\
        idelic_norm (k,m) I h = ring_matrix_det (adele_ring k) g`,
  REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM]);;

let TBND_GENERAL_LINEAR_GROUP_INV_MUL = prove
 (`!(r:A ring) (g:A^N^N) g'.
        g IN group_carrier(general_linear_group r) /\
        g' IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r (ring_matrix_inv r g) g' IN
            group_carrier(general_linear_group r) /\
            ring_matrix_mul r g (ring_matrix_mul r (ring_matrix_inv r g) g') =
            g' /\
            ring_matrix_mul r (ring_matrix_inv r g) g = ring_matrix_1 r /\
            ring_matrix_det r (ring_matrix_mul r (ring_matrix_inv r g) g') =
            ring_mul r (ring_inv r (ring_matrix_det r g))
                       (ring_matrix_det r g')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                 `g:A^N^N`; `g':A^N^N`] GROUP_MUL_RINV_CANCEL) THEN
  MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                 `g:A^N^N`] GROUP_MUL_LINV) THEN
  MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                 `g:A^N^N`] GROUP_INV) THEN
  ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_GENERAL_LINEAR_GROUP] THEN
  UNDISCH_TAC `(g:A^N^N) IN group_carrier(general_linear_group r)` THEN
  UNDISCH_TAC `(g':A^N^N) IN group_carrier(general_linear_group r)` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_INV; RING_MATRIX_DET_INV]);;

let TBND_RING_UNIT_1_SUBRING = prove
 (`!(r:A ring) s. ring_unit (subring_generated r s) (ring_1 r)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `subring_generated (r:A ring) s` RING_UNIT_1) THEN
  REWRITE_TAC[SUBRING_GENERATED]);;

let TBND_RING_UNIT_INV_MUL = prove
 (`!(r:A ring) a b.
        ring_unit r a /\ ring_unit r b
        ==> ring_unit r (ring_mul r (ring_inv r a) b) /\
            ring_mul r a (ring_mul r (ring_inv r a) b) = b /\
            ring_mul r (ring_inv r a) a = ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_LINV] THEN
  MP_TAC(ISPECL [`unit_group (r:A ring)`; `a:A`; `b:A`]
    GROUP_MUL_RINV_CANCEL) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]);;

let TBND_PAIRS_TRANSLATE = prove
 (`!(k:A ring) (m:A ring) (g0:tbnd_adele^2^2) h0 g h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        (g0,h0) IN theta_pairs (k,m) /\ (g,h) IN theta_pairs (k,m)
        ==> (ring_matrix_mul (adele_ring k)
               (ring_matrix_inv (adele_ring k) g0) g,
             ring_mul (adele_ring m) (ring_inv (adele_ring m) h0) h) IN
            theta_pairs (k,m) /\
            theta_pair_mul (k,m) (g0,h0)
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_inv (adele_ring k) g0) g,
              ring_mul (adele_ring m) (ring_inv (adele_ring m) h0) h) =
            (g,h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TBND_IN_PAIRS; theta_pair_mul; PAIR_EQ] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; `g0:tbnd_adele^2^2`;
                 `g:tbnd_adele^2^2`] TBND_GENERAL_LINEAR_GROUP_INV_MUL) THEN
  MP_TAC(ISPECL [`adele_ring (m:A ring)`; `h0:tbnd_adele`; `h:tbnd_adele`]
    TBND_RING_UNIT_INV_MUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_INV]);;

let TBND_PAIRS_TRANSLATE_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) (g0:tbnd_adele^2^2) (h0:tbnd_adele).
        number_field k /\ number_field m /\
        g0 IN group_carrier(general_linear_group(adele_ring k)) /\
        ring_unit (adele_ring m) h0
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (idele_topology m),
              prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (idele_topology m))
             (\p. ring_matrix_mul (adele_ring k)
                    (ring_matrix_inv (adele_ring k) g0) (FST p),
                  ring_mul (adele_ring m) (ring_inv (adele_ring m) h0)
                           (SND p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group (adele_ring (k:A ring)):(tbnd_adele^2^2)group`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
       (tbnd_adele^2^2)topology`;
      `prod_topology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
         (tbnd_adele^2^2)topology)
        (idele_topology (m:A ring))`;
      `\p:tbnd_adele^2^2#tbnd_adele.
          ring_matrix_inv (adele_ring (k:A ring)) (g0:tbnd_adele^2^2)`;
      `FST:tbnd_adele^2^2#tbnd_adele->tbnd_adele^2^2`]
     CONTINUOUS_MAP_GROUP_MUL) THEN
    REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP; CONTINUOUS_MAP_FST] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
      ASM_SIMP_TAC[GSYM topological_ring; TOPOLOGICAL_RING_ADELE_RING];
      REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
      DISJ2_TAC THEN
      MP_TAC(ISPECL
       [`general_linear_group (adele_ring (k:A ring)):
         (tbnd_adele^2^2)group`; `g0:tbnd_adele^2^2`] GROUP_INV) THEN
      ASM_REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP]];
    MP_TAC(ISPECL
     [`unit_group (adele_ring (m:A ring))`;
      `idele_topology (m:A ring)`;
      `prod_topology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
         (tbnd_adele^2^2)topology)
        (idele_topology (m:A ring))`;
      `\p:tbnd_adele^2^2#tbnd_adele.
          ring_inv (adele_ring (m:A ring)) (h0:tbnd_adele)`;
      `SND:tbnd_adele^2^2#tbnd_adele->tbnd_adele`]
     CONTINUOUS_MAP_GROUP_MUL) THEN
    REWRITE_TAC[CONJUNCT2 UNIT_GROUP; CONTINUOUS_MAP_SND] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_IDELE_TOPOLOGY;
                 IN_ELIM_THM; RING_UNIT_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The space S, the finite part of ev, the indicator at a prime.             *)
(* ------------------------------------------------------------------------- *)

let TBND_IN_SPACE = prove
 (`!(k:A ring) (m:A ring) par fam.
        (par,fam) IN theta_weil_space (k,m) <=>
        (!v. v IN infinite_places k
             ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v))) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> weil_schwartz (theta_weil_local (k,m) P) (fam P)) /\
        FINITE {P | prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\
                    ~(fam P = theta_weil_ind (k,m) P)}`,
  REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM]);;

let TBND_FAM_EV = prove
 (`!(k:A ring) (m:A ring) fam (x:tbnd_adele).
        theta_weil_fam_ev (k,m) fam x =
        cproduct {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
                 (\P. fam P (RESTRICTION (prime_fibre (k,m) I P) (SND x)))`,
  REWRITE_TAC[theta_weil_fam_ev; semilocal_idele]);;

let TBND_FAM_EV_SND = prove
 (`!(k:A ring) (m:A ring) fam (x:tbnd_adele) z.
        theta_weil_fam_ev (k,m) fam (z,SND x) =
        theta_weil_fam_ev (k,m) fam x`,
  REWRITE_TAC[TBND_FAM_EV; SND]);;

let TBND_IND = prove
 (`!(k:A ring) (m:A ring) P (x:tbnd_fin).
        (x IN weil_ball (theta_weil_local (k,m) P) (&0)
         ==> theta_weil_ind (k,m) P x = Cx(&1)) /\
        (~(theta_weil_ind (k,m) P x = Cx(&0))
         ==> x IN weil_ball (theta_weil_local (k,m) P) (&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_ind] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let TBND_LOCAL_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) (m:A ring) P f.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        weil_schwartz (theta_weil_local (k,m) P) f
        ==> schwartz_bruhat
             (product_topology (prime_fibre (k,m) I P)
               (\Q. adic_completion_field_topology (ring_of_integers m) Q))
             f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `f:tbnd_fin->complex` o
    MATCH_MP (INST_TYPE [`:tbnd_loc`,`:A`; `:tbnd_fin`,`:B`]
                WEIL_SCHWARTZ_BRUHAT) o
    REWRITE_RULE[theta_weil_local]) THEN
  REWRITE_TAC[GSYM theta_weil_local] THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let TBND_LOCAL_INTEGRAL = prove
 (`!(k:A ring) (m:A ring) P (y:tbnd_fin).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> (RESTRICTION (prime_fibre (k,m) I P) y IN
             weil_ball (theta_weil_local (k,m) P) (&0) <=>
             !Q. Q IN prime_fibre (k,m) I P
                 ==> y Q IN
                     IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers m) Q)
                             {a | ring_regular
                                   (adic_completion_ring
                                     (ring_of_integers m) Q) a})
                           (ring_carrier
                             (adic_completion_ring (ring_of_integers m) Q)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* The restriction of a finite adele of m to the fibre over a prime of k is  *)
(* continuous.                                                               *)
(* ------------------------------------------------------------------------- *)

let TBND_INTEGERS_OPEN = prove
 (`!(m:A ring) Q.
        number_field m /\
        Q IN {Q | prime_ideal (ring_of_integers m) Q /\
                  ~(Q = {ring_0(ring_of_integers m)})}
        ==> open_in (adic_completion_field_topology (ring_of_integers m) Q)
             (IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers m) Q)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers m) Q) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers m) Q))) /\
            compact_in (adic_completion_field_topology (ring_of_integers m) Q)
             (IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers m) Q)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers m) Q) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers m) Q))) /\
            topspace(adic_completion_field_topology (ring_of_integers m) Q) =
            ring_carrier
             (fraction_ring(adic_completion_ring (ring_of_integers m) Q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (m:A ring)`; `Q:A->bool`]
    ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
  MP_TAC(ISPEC `m:A ring` RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; topological_ring]);;

let TBND_FIBRE_RESTRICTION_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> continuous_map
             (finite_adele_topology (ring_of_integers m),
              product_topology (prime_fibre (k,m) I P)
               (\Q. adic_completion_field_topology (ring_of_integers m) Q))
             (RESTRICTION (prime_fibre (k,m) I P))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_topology; ETA_AX] THEN
  MATCH_MP_TAC TBND_CONTINUOUS_MAP_RESTRICTION THEN
  ASM_SIMP_TAC[TBND_PRIME_FIBRE; TBND_INTEGERS_OPEN]);;

(* ------------------------------------------------------------------------- *)
(* For a finite adele y of m all but finitely many factors of the finite     *)
(* part of ev are 1; a factor 0 makes the product 0.                         *)
(* ------------------------------------------------------------------------- *)

let TBND_FAM_EV_FACTORS = prove
 (`!(k:A ring) (m:A ring) par fam (y:tbnd_fin).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (par,fam) IN theta_weil_space (k,m) /\
        y IN ring_carrier(finite_adele_ring(ring_of_integers m))
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~(fam P = theta_weil_ind (k,m) P /\
                          RESTRICTION (prime_fibre (k,m) I P) y IN
                          weil_ball (theta_weil_local (k,m) P) (&0))}`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_SPACE]) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_COMPONENTS_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(ring_0(infinite_adele_ring (m:A ring)),(y:tbnd_fin))` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; semilocal_idele;
                  SND] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(fam P = theta_weil_ind (k,m) P)} UNION
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(RESTRICTION (prime_fibre (k,m) I P) (y:tbnd_fin) IN
           weil_ball (theta_weil_local (k,m) P) (&0))}` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[]);;

let TBND_FAM_EV_EQ_0 = prove
 (`!(k:A ring) (m:A ring) par fam (y:tbnd_fin) z P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (par,fam) IN theta_weil_space (k,m) /\
        y IN ring_carrier(finite_adele_ring(ring_of_integers m)) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        fam P (RESTRICTION (prime_fibre (k,m) I P) y) = Cx(&0)
        ==> theta_weil_fam_ev (k,m) fam (z,y) = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TBND_FAM_EV; SND] THEN
  MATCH_MP_TAC TBND_CPRODUCT_EQ_0_SUPPORT THEN EXISTS_TAC `P:A->bool` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                `par:(A->real)->complex#real#real`;
                `fam:(A->bool)->tbnd_fin->complex`; `y:tbnd_fin`]
    TBND_FAM_EV_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SMT_TAC[TBND_IND]);;

(* ------------------------------------------------------------------------- *)
(* The finite part of ev is locally constant.                                *)
(* ------------------------------------------------------------------------- *)

let TBND_FAM_EV_LOCALLY_CONSTANT = prove
 (`!(k:A ring) (m:A ring) par fam (x:tbnd_fin).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (par,fam) IN theta_weil_space (k,m) /\
        x IN topspace(finite_adele_topology (ring_of_integers m))
        ==> ?u. open_in (finite_adele_topology (ring_of_integers m)) u /\
                x IN u /\
                !y. y IN u
                    ==> theta_weil_fam_ev (k,m) fam
                          (ring_0 (infinite_adele_ring m),y) =
                        theta_weil_fam_ev (k,m) fam
                          (ring_0 (infinite_adele_ring m),x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain (ring_of_integers (m:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:tbnd_fin) IN ring_carrier(finite_adele_ring(ring_of_integers m))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                `par:(A->real)->complex#real#real`;
                `fam:(A->bool)->tbnd_fin->complex`; `x:tbnd_fin`]
    TBND_FAM_EV_FACTORS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}) /\
             ~(fam P = theta_weil_ind (k,m) P /\
               RESTRICTION (prime_fibre (k,m) I P) (x:tbnd_fin) IN
               weil_ball (theta_weil_local (k,m) P) (&0))}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!P. P IN t
         ==> prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k})) /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(P IN t)
         ==> fam P = theta_weil_ind (k,m) P /\
             RESTRICTION (prime_fibre (k,m) I P) (x:tbnd_fin) IN
             weil_ball (theta_weil_local (k,m) P) (&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_SPACE]) THEN
  (* the neighbourhood for the primes of t *)
  MP_TAC(ISPECL
   [`finite_adele_topology (ring_of_integers (m:A ring))`;
    `\(P:A->bool) (y:tbnd_fin).
        (fam:(A->bool)->tbnd_fin->complex) P
          (RESTRICTION (prime_fibre ((k:A ring),(m:A ring)) I P) y)`;
    `t:(A->bool)->bool`; `x:tbnd_fin`] TBND_LOCALLY_CONSTANT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      TBND_FIBRE_RESTRICTION_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                  `(fam:(A->bool)->tbnd_fin->complex) P`]
      TBND_LOCAL_SCHWARTZ_BRUHAT) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[schwartz_bruhat; TBND_LOCALLY_CONSTANT] THEN
    DISCH_THEN(MP_TAC o SPEC
     `RESTRICTION (prime_fibre ((k:A ring),(m:A ring)) I P) (x:tbnd_fin)` o
     CONJUNCT1) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:tbnd_fin->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `{y:tbnd_fin |
        y IN topspace(finite_adele_topology (ring_of_integers (m:A ring))) /\
        RESTRICTION (prime_fibre ((k:A ring),m) I P) y IN v}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC
       `product_topology (prime_fibre ((k:A ring),(m:A ring)) I P)
          (\Q. adic_completion_field_topology (ring_of_integers m) Q)` THEN
      CONV_TAC(LAND_CONV(RAND_CONV ETA_CONV)) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:tbnd_fin->bool` STRIP_ASSUME_TAC) THEN
  (* the box of the adeles that are integral outside the fibres of t *)
  MP_TAC(ISPECL
   [`{Q | prime_ideal (ring_of_integers (m:A ring)) Q /\
          ~(Q = {ring_0(ring_of_integers m)})}`;
    `adic_completion_field_topology (ring_of_integers (m:A ring))`;
    `\Q. IMAGE (ring_fractionate
                 (adic_completion_ring (ring_of_integers (m:A ring)) Q)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers m) Q) a})
               (ring_carrier(adic_completion_ring (ring_of_integers m) Q))`;
    `\P. prime_fibre ((k:A ring),(m:A ring)) I P`;
    `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})}`;
    `t:(A->bool)->bool`] TBND_RESTRICTED_PRODUCT_FIBRE_BOX) THEN
  REWRITE_TAC[GSYM finite_adele_topology] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[TBND_INTEGERS_OPEN] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
      ASM_SIMP_TAC[TBND_PRIME_FIBRE];
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
      MATCH_MP_TAC TBND_PRIME_BELOW THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`P1:A->bool`; `P2:A->bool`; `Q:A->bool`] THEN
      STRIP_TAC THEN MATCH_MP_TAC TBND_PRIME_FIBRE_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A ring`; `Q:A->bool`] THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC] THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC
   (mk_binop `(INTER):(tbnd_fin->bool)->(tbnd_fin->bool)->tbnd_fin->bool`
      `w:tbnd_fin->bool` (rand(concl th)))) THEN
  ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`P:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `x:tbnd_fin`]
      TBND_LOCAL_INTEGRAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:tbnd_fin` THEN STRIP_TAC THEN
  REWRITE_TAC[TBND_FAM_EV; SND] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(P:A->bool) IN t` THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`P:A->bool`; `y:tbnd_fin`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fam:(A->bool)->tbnd_fin->complex) P = theta_weil_ind (k,m) P /\
    RESTRICTION (prime_fibre ((k:A ring),(m:A ring)) I P) (x:tbnd_fin) IN
    weil_ball (theta_weil_local (k,m) P) (&0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (prime_fibre ((k:A ring),(m:A ring)) I P) (y:tbnd_fin) IN
    weil_ball (theta_weil_local (k,m) P) (&0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `y:tbnd_fin`]
      TBND_LOCAL_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[TBND_IND]]);;

(* ------------------------------------------------------------------------- *)
(* The support of the finite part of ev lies in a compact box.               *)
(* ------------------------------------------------------------------------- *)

let TBND_FAM_EV_COMPACT_SUPPORT = prove
 (`!(k:A ring) (m:A ring) par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (par,fam) IN theta_weil_space (k,m)
        ==> compact_in (finite_adele_topology (ring_of_integers m))
             (finite_adele_topology (ring_of_integers m) closure_of
              {y | y IN topspace(finite_adele_topology
                                  (ring_of_integers m)) /\
                   ~(theta_weil_fam_ev (k,m) fam
                       (ring_0 (infinite_adele_ring m),y) = Cx(&0))})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain (ring_of_integers (m:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_SPACE]) THEN
  ABBREV_TAC
   `s0 = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              ~((fam:(A->bool)->tbnd_fin->complex) P =
                theta_weil_ind (k,m) P)}` THEN
  SUBGOAL_THEN
   `(!P. P IN s0
         ==> prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k})) /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(P IN s0)
         ==> (fam:(A->bool)->tbnd_fin->complex) P = theta_weil_ind (k,m) P)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s0" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = \P. (product_topology (prime_fibre ((k:A ring),(m:A ring)) I P)
              (\Q. adic_completion_field_topology (ring_of_integers m) Q))
            closure_of
            {z | z IN topspace
                       (product_topology (prime_fibre (k,m) I P)
                         (\Q. adic_completion_field_topology
                                (ring_of_integers m) Q)) /\
                 ~((fam:(A->bool)->tbnd_fin->complex) P z = Cx(&0))}` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> compact_in
             (product_topology (prime_fibre (k,(m:A ring)) I P)
               (\Q. adic_completion_field_topology (ring_of_integers m) Q))
             ((c:(A->bool)->tbnd_fin->bool) P) /\
            !y. y IN topspace(finite_adele_topology (ring_of_integers m)) /\
                ~((fam:(A->bool)->tbnd_fin->complex) P
                    (RESTRICTION (prime_fibre (k,m) I P) y) = Cx(&0))
                ==> RESTRICTION (prime_fibre (k,m) I P) y IN c P`
  (LABEL_TAC "c") THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN EXPAND_TAC "c" THEN
    BETA_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                  `(fam:(A->bool)->tbnd_fin->complex) P`]
      TBND_LOCAL_SCHWARTZ_BRUHAT) THEN
    ASM_SIMP_TAC[schwartz_bruhat] THEN DISCH_THEN(K ALL_TAC) THEN
    X_GEN_TAC `y:tbnd_fin` THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[CLOSURE_OF_SUBSET; SUBSET]
     `!top s (x:B). s SUBSET topspace top /\ x IN s
                    ==> x IN top closure_of s`) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      TBND_FIBRE_RESTRICTION_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = \Q. if ?P. P IN s0 /\ Q IN prime_fibre ((k:A ring),(m:A ring)) I P
            then UNIONS (IMAGE (\P. IMAGE (\z:tbnd_fin. z Q)
                                         ((c:(A->bool)->tbnd_fin->bool) P))
                               {P | P IN s0 /\ Q IN prime_fibre (k,m) I P})
            else IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers m) Q)
                         {a | ring_regular
                               (adic_completion_ring
                                 (ring_of_integers m) Q) a})
                       (ring_carrier
                         (adic_completion_ring (ring_of_integers m) Q))` THEN
  SUBGOAL_THEN
   `compact_in (finite_adele_topology (ring_of_integers (m:A ring)))
     (cartesian_product
       {Q | prime_ideal (ring_of_integers m) Q /\
            ~(Q = {ring_0(ring_of_integers m)})}
       (w:(A->bool)->tbnd_loc->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[finite_adele_topology] THEN
    MATCH_MP_TAC COMPACT_IN_RESTRICTED_PRODUCT_TOPOLOGY THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TBND_INTEGERS_OPEN];
      X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN EXPAND_TAC "w" THEN
      BETA_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[TBND_INTEGERS_OPEN] THEN
      MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC
       `product_topology (prime_fibre ((k:A ring),(m:A ring)) I P)
          (\Q. adic_completion_field_topology (ring_of_integers m) Q)` THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`\Q. adic_completion_field_topology (ring_of_integers (m:A ring)) Q`;
        `prime_fibre ((k:A ring),(m:A ring)) I P`; `Q:A->bool`]
       CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `UNIONS (IMAGE (\P. prime_fibre ((k:A ring),(m:A ring)) I P) s0)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[FINITE_IMAGE; TBND_PRIME_FIBRE];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIONS_IMAGE] THEN
        X_GEN_TAC `Q:A->bool` THEN EXPAND_TAC "w" THEN BETA_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[SUBSET_REFL]]];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `cartesian_product
     {Q | prime_ideal (ring_of_integers (m:A ring)) Q /\
          ~(Q = {ring_0(ring_of_integers m)})}
     (w:(A->bool)->tbnd_loc->bool)` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN
  ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN;
               HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:tbnd_fin` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:tbnd_fin) IN ring_carrier(finite_adele_ring(ring_of_integers m))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> ~((fam:(A->bool)->tbnd_fin->complex) P
               (RESTRICTION (prime_fibre (k,(m:A ring)) I P) y) = Cx(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(theta_weil_fam_ev ((k:A ring),(m:A ring)) fam
          (ring_0 (infinite_adele_ring m),(y:tbnd_fin)) = Cx(&0))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC TBND_FAM_EV_EQ_0 THEN
    MAP_EVERY EXISTS_TAC
     [`par:(A->real)->complex#real#real`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(y:tbnd_fin) IN
      ring_carrier(finite_adele_ring(ring_of_integers (m:A ring)))` THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  EXPAND_TAC "w" THEN BETA_TAC THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `P:A->bool` THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `RESTRICTION (prime_fibre ((k:A ring),(m:A ring)) I P) (y:tbnd_fin)` THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    REMOVE_THEN "c" (MP_TAC o SPEC `P:A->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `Q:A->bool`] TBND_PRIME_BELOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(fam:(A->bool)->tbnd_fin->complex) P = theta_weil_ind (k,m) P`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION (prime_fibre ((k:A ring),(m:A ring)) I P) (y:tbnd_fin) IN
    weil_ball (theta_weil_local (k,m) P) (&0)`
  MP_TAC THENL [ASM_SMT_TAC[TBND_IND]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `y:tbnd_fin`]
    TBND_LOCAL_INTEGRAL) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Statement a.                                                              *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_FAM_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) (m:A ring) par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (par,fam) IN theta_weil_space (k,m)
        ==> schwartz_bruhat (finite_adele_topology (ring_of_integers m))
              (\y. theta_weil_fam_ev (k,m) fam
                     (ring_0 (infinite_adele_ring m),y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[schwartz_bruhat; TBND_LOCALLY_CONSTANT] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:tbnd_fin` THEN DISCH_TAC THEN
    MATCH_MP_TAC TBND_FAM_EV_LOCALLY_CONSTANT THEN
    EXISTS_TAC `par:(A->real)->complex#real#real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TBND_FAM_EV_COMPACT_SUPPORT THEN
    EXISTS_TAC `par:(A->real)->complex#real#real` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian part: its norm, a bound by one Gaussian, continuity.         *)
(* ------------------------------------------------------------------------- *)

let TBND_ADELE_CARRIER = prove
 (`!(k:A ring) (x:tbnd_adele).
        x IN ring_carrier(adele_ring k) <=>
        FST x IN ring_carrier(infinite_adele_ring k) /\
        SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))`,
  REWRITE_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS]);;

let TBND_PAR_EV_NORM = prove
 (`!(k:A ring) (m:A ring) par z.
        FINITE(infinite_places k) /\
        (!v. v IN infinite_places k
             ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v)))
        ==> norm(theta_weil_par_ev (k,m) par z) =
            product (infinite_places k)
             (\v. sqrt(FST(SND(par v)) * SND(SND(par v))) *
                  exp(--(&2 * pi *
                         (FST(SND(par v)) *
                          norm(z(theta_weil_emb1 (k,m) v)) pow 2 +
                          SND(SND(par v)) *
                          norm(z(theta_weil_emb2 (k,m) v)) pow 2))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[theta_weil_par_ev; NORM_CPRODUCT] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `FST((par:(A->real)->complex#real#real) v)`;
    `FST(SND((par:(A->real)->complex#real#real) v))`;
    `SND(SND((par:(A->real)->complex#real#real) v))`;
    `((z:(A->complex)->complex) (theta_weil_emb1 ((k:A ring),(m:A ring)) v),
      z (theta_weil_emb2 (k,m) v))`]
   WEIL_ARCH_BOUND) THEN
  ASM_SIMP_TAC[PAIR; FST; SND]);;

let TBND_PAR_EV_BOUND = prove
 (`!(k:A ring) (m:A ring) par e z.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        &0 < e /\
        (!v. v IN infinite_places k
             ==> e <= FST(SND(par v)) /\ e <= SND(SND(par v))) /\
        z IN ring_carrier(infinite_adele_ring m)
        ==> norm(theta_weil_par_ev (k,m) par z) <=
            product (infinite_places k)
                    (\v. sqrt(FST(SND(par v)) * SND(SND(par v)))) *
            exp(--(pi * e) *
                sum (complex_embeddings m) (\g. norm(z g) pow 2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  DISCH_THEN(MP_TAC o SPEC `z:(A->complex)->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> &0 < FST(SND((par:(A->real)->complex#real#real) v)) /\
            &0 < SND(SND(par v))`
  ASSUME_TAC THENL [ASM_SMT_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `exp(--(pi * e) *
        sum (complex_embeddings (m:A ring))
            (\g. norm((z:(A->complex)->complex) g) pow 2)) =
    product (infinite_places (k:A ring))
     (\v. exp(--(&2 * pi * e) *
              (norm(z(theta_weil_emb1 (k,m) v)) pow 2 +
               norm(z(theta_weil_emb2 (k,m) v)) pow 2)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_EXP_SUM] THEN AP_TERM_TAC THEN
    REWRITE_TAC[SUM_LMUL] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[TBND_PAR_EV_NORM] THEN
  ASM_SIMP_TAC[GSYM PRODUCT_MUL] THEN MATCH_MP_TAC PRODUCT_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `e <= FST(SND((par:(A->real)->complex#real#real) v)) /\
    e <= SND(SND(par v)) /\ &0 < FST(SND(par v)) /\ &0 < SND(SND(par v))`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`FST(SND((par:(A->real)->complex#real#real) v))`,`a:real`) THEN
  SPEC_TAC(`SND(SND((par:(A->real)->complex#real#real) v))`,`b:real`) THEN
  MP_TAC(ISPEC
   `(z:(A->complex)->complex) (theta_weil_emb1 ((k:A ring),(m:A ring)) v)`
   NORM_POS_LE) THEN
  MP_TAC(ISPEC
   `(z:(A->complex)->complex) (theta_weil_emb2 ((k:A ring),(m:A ring)) v)`
   NORM_POS_LE) THEN
  SPEC_TAC(`norm((z:(A->complex)->complex)
                 (theta_weil_emb1 ((k:A ring),(m:A ring)) v))`,`n1:real`) THEN
  SPEC_TAC(`norm((z:(A->complex)->complex)
                 (theta_weil_emb2 ((k:A ring),(m:A ring)) v))`,`n2:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt(a * b)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  MP_TAC(SPECL [`e:real`; `a:real`; `n1 pow 2`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`e:real`; `b:real`; `n2 pow 2`] REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL
   [`pi`; `(a * n1 pow 2 + b * n2 pow 2) - e * (n1 pow 2 + n2 pow 2)`]
   REAL_LE_MUL) THEN
  REWRITE_TAC[PI_POS_LE] THEN ASM_REAL_ARITH_TAC);;

let TBND_PAR_EV_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) par.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (!v. v IN infinite_places k
             ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v)))
        ==> continuous_map (adele_topology m,euclidean)
             (\x:tbnd_adele. theta_weil_par_ev (k,m) par (FST x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_weil_par_ev] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_CPRODUCT THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_topology (m:A ring)`; `&1`;
    `\x:tbnd_adele. FST((par:(A->real)->complex#real#real) v)`;
    `\x:tbnd_adele. FST(SND((par:(A->real)->complex#real#real) v))`;
    `\x:tbnd_adele. SND(SND((par:(A->real)->complex#real#real) v))`;
    `\x:tbnd_adele. FST x (theta_weil_emb1 ((k:A ring),(m:A ring)) v)`;
    `\x:tbnd_adele. FST x (theta_weil_emb2 ((k:A ring),(m:A ring)) v)`]
   WEIL_ARCH_GAUSS_CONTINUOUS) THEN
  REWRITE_TAC[PAIR; CONTINUOUS_MAP_REAL_CONST; CONTINUOUS_MAP_CONST;
              TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[TBND_ADELE_COMPONENT_CONTINUOUS]);;

(* ------------------------------------------------------------------------- *)
(* The bound of ev by a Gaussian times the norm of the finite part.          *)
(* ------------------------------------------------------------------------- *)

let TBND_EV_BOUND = prove
 (`!(k:A ring) (m:A ring) par fam e (x:tbnd_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        &0 < e /\
        (!v. v IN infinite_places k
             ==> e <= FST(SND(par v)) /\ e <= SND(SND(par v))) /\
        x IN ring_carrier(adele_ring m)
        ==> norm(theta_weil_ev (k,m) (par,fam) x) <=
            product (infinite_places k)
                    (\v. sqrt(FST(SND(par v)) * SND(SND(par v)))) *
            exp(--(pi * e) *
                sum (complex_embeddings m) (\g. norm(FST x g) pow 2)) *
            norm(theta_weil_fam_ev (k,m) fam
                   (ring_0 (infinite_adele_ring m),SND x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[theta_weil_ev; COMPLEX_NORM_MUL; TBND_FAM_EV_SND] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN MATCH_MP_TAC TBND_PAR_EV_BOUND THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TBND_ADELE_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Statement b: ev v is continuous on the adeles of m and summable over m.   *)
(* ------------------------------------------------------------------------- *)

let TBND_EV_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (par,fam) IN theta_weil_space (k,m)
        ==> continuous_map (adele_topology m,euclidean)
                           (theta_weil_ev (k,m) (par,fam))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `theta_weil_ev ((k:A ring),(m:A ring)) (par,fam) =
    (\x:tbnd_adele.
        theta_weil_par_ev (k,m) par (FST x) *
        (\y. theta_weil_fam_ev (k,m) fam
               (ring_0 (infinite_adele_ring m),y)) (SND x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; theta_weil_ev; TBND_FAM_EV_SND]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC TBND_PAR_EV_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[TBND_IN_SPACE];
    GEN_REWRITE_TAC RAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `finite_adele_topology (ring_of_integers (m:A ring))` THEN
    REWRITE_TAC[adele_topology; CONTINUOUS_MAP_SND] THEN
    MATCH_MP_TAC TBND_SCHWARTZ_BRUHAT_CONTINUOUS THEN
    MATCH_MP_TAC THETA_WEIL_FAM_SCHWARTZ_BRUHAT THEN
    EXISTS_TAC `par:(A->real)->complex#real#real` THEN ASM_REWRITE_TAC[]]);;

let TBND_EV_SUMMABLE = prove
 (`!(k:A ring) (m:A ring) par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        (par,fam) IN theta_weil_space (k,m)
        ==> family_summable (ring_carrier m)
             (\x. theta_weil_ev (k,m) (par,fam) (adele_map m x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_SPACE]) THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v:A->real. FST(SND((par:(A->real)->complex#real#real) v))`;
    `infinite_places (k:A ring)`]
   LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  MP_TAC(ISPECL
   [`\v:A->real. SND(SND((par:(A->real)->complex#real#real) v))`;
    `infinite_places (k:A ring)`]
   LOWER_BOUND_FINITE_SET_REAL_POS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e = min e1 e2` THEN
  SUBGOAL_THEN
   `&0 < e /\
    !v. v IN infinite_places (k:A ring)
        ==> e <= FST(SND((par:(A->real)->complex#real#real) v)) /\
            e <= SND(SND(par v))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `v:A->real`)) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "e" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                `par:(A->real)->complex#real#real`;
                `fam:(A->bool)->tbnd_fin->complex`]
    THETA_WEIL_FAM_SCHWARTZ_BRUHAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`finite_adele_topology (ring_of_integers (m:A ring))`;
    `\y:tbnd_fin. theta_weil_fam_ev ((k:A ring),(m:A ring)) fam
                    (ring_0 (infinite_adele_ring m),y)`;
    `\z:complex. Cx(norm z)`] TBND_SCHWARTZ_BRUHAT_COMPOSE) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:A ring`; `pi * e`;
    `\y:tbnd_fin. norm(theta_weil_fam_ev ((k:A ring),(m:A ring)) fam
                        (ring_0 (infinite_adele_ring m),y))`]
   THSM_GAUSSIAN_LATTICE_USUMMABLE) THEN
  ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_MUL; PI_POS] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:2`,`:M`] TBND_USUMMABLE_COMPARISON) THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC (rand(concl th))) THEN
  EXISTS_TAC
   `product (infinite_places (k:A ring))
      (\v. sqrt(FST(SND((par:(A->real)->complex#real#real) v)) *
                SND(SND(par v))))` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_EXP; REAL_ABS_NORM] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                `par:(A->real)->complex#real#real`;
                `fam:(A->bool)->tbnd_fin->complex`; `e:real`;
                `adele_map (m:A ring) x`] TBND_EV_BOUND) THEN
  ASM_REWRITE_TAC[THSM_ADELE_MAP_SUM_NORM; THSM_ADELE_MAP_COMPONENTS] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `m:A ring` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let THETA_WEIL_K6_SUMMABLE = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> (!v. v IN (theta_weil_space (k,m))
                 ==> family_summable (ring_carrier m)
                       (\x. (theta_weil_ev (k,m)) v (adele_map m x)) /\
                     continuous_map (adele_topology m,euclidean)
                       ((theta_weil_ev (k,m)) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC TBND_EV_SUMMABLE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TBND_EV_CONTINUOUS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* TBND_HEAD_ASSUM name ttac: apply ttac to the first assumption whose       *)
(* conclusion is an application of the constant name.                        *)
(* ------------------------------------------------------------------------- *)

let (TBND_HEAD_ASSUM:string->thm_tactic->tactic) =
  fun name ttac (asl,w) ->
    let th = snd(find (fun (_,th) ->
      try fst(dest_const(fst(strip_comb(concl th)))) = name
      with Failure _ -> false) asl) in
    ttac th (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The action of the pairs on a family, at a prime.                          *)
(* ------------------------------------------------------------------------- *)

let TBND_FAM_ACT = prove
 (`!(k:A ring) (m:A ring) (p:tbnd_adele^2^2#tbnd_adele) fam P.
        theta_weil_fam_act (k,m) p fam P =
        if prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        then weil_pair (theta_weil_local (k,m) P)
               (ring_matrix_map (\a. SND a P) (FST p),
                RESTRICTION (prime_fibre (k,m) I P) (SND(SND p)))
               (fam P)
        else fam P`,
  REWRITE_TAC[FORALL_PAIR_THM; theta_weil_fam_act; theta_weil_act_at;
              semilocal_idele; FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The local statement at a prime: a Schwartz function is fixed by the pairs *)
(* near 1 (the indicator of the integers at a good prime is fixed by the     *)
(* integral pairs: TACT_PAIR_IND_AT of FLT/thetaaction.ml).                  *)
(* ------------------------------------------------------------------------- *)

let TBND_LOCAL_SMOOTH = prove
 (`!(k:A ring) (m:A ring) P f.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        weil_schwartz (theta_weil_local (k,m) P) f
        ==> ?n. !(g:tbnd_loc^2^2) t.
                  g IN group_carrier
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) P))) /\
                  (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                         ==> adic_completion_abs (ring_of_integers k) P
                              (ring_sub
                                (fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers k) P))
                                (g$i$j)
                                (if i = j
                                 then ring_1
                                       (fraction_ring
                                         (adic_completion_ring
                                           (ring_of_integers k) P))
                                 else ring_0
                                       (fraction_ring
                                         (adic_completion_ring
                                           (ring_of_integers k) P)))) <=
                             inv(&(ideal_norm (ring_of_integers k) P))
                             pow n) /\
                  t IN weil_ball (theta_weil_local (k,m) P) (&0) /\
                  ring_sub (completion_fibre (k,m) I P) t
                           (ring_1 (completion_fibre (k,m) I P)) IN
                  weil_ball (theta_weil_local (k,m) P) (&n) /\
                  ring_matrix_det
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)) g =
                  algebra_norm
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P),
                    completion_fibre (k,m) I P)
                   (completion_fibre_hom (k,m) I P) t
                  ==> weil_pair (theta_weil_local (k,m) P) (g,t) f = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TBND_HEAD_ASSUM "weil_datum" (fun dat ->
   TBND_HEAD_ASSUM "weil_selfdual" (fun sd ->
    TBND_HEAD_ASSUM "weil_schwartz" (fun sch ->
     MP_TAC(MATCH_MP
      (INST_TYPE [`:tbnd_loc`,`:A`; `:tbnd_fin`,`:B`] WEIL_REP_SMOOTH)
      (REWRITE_RULE[theta_weil_local] (CONJ dat (CONJ sd sch))))))) THEN
  REWRITE_TAC[GSYM theta_weil_local] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2));;

(* ------------------------------------------------------------------------- *)
(* Open sets: a box of finite adeles of k around a point at finitely many    *)
(* primes, the units near 1 of a fibre, a box of finite ideles of m.         *)
(* ------------------------------------------------------------------------- *)

let TBND_ENTRY_BOX_OPEN = prove
 (`!(k:A ring) sx (nn:(A->bool)->num) (c:(A->bool)->tbnd_loc).
        number_field k /\ FINITE sx /\
        (!P. P IN sx
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 c P IN ring_carrier
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) P)))
        ==> open_in (finite_adele_topology (ring_of_integers k))
             (cartesian_product
               {P | prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0(ring_of_integers k)})}
               (\P. if P IN sx
                    then {y | y IN ring_carrier
                                   (fraction_ring
                                     (adic_completion_ring
                                       (ring_of_integers k) P)) /\
                              adic_completion_abs (ring_of_integers k) P
                               (ring_sub
                                 (fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers k) P)) y (c P)) <=
                              inv(&(ideal_norm (ring_of_integers k) P)) pow
                              nn P}
                    else IMAGE (ring_fractionate
                                 (adic_completion_ring (ring_of_integers k) P)
                                 {a | ring_regular
                                       (adic_completion_ring
                                         (ring_of_integers k) P) a})
                               (ring_carrier
                                 (adic_completion_ring
                                   (ring_of_integers k) P))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_topology] THEN
  MATCH_MP_TAC OPEN_IN_RESTRICTED_PRODUCT_CARTESIAN_PRODUCT THEN
  CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[TBND_INTEGERS_OPEN] THEN
    MATCH_MP_TAC TBND_ADIC_BALL_OPEN THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `sx:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let TBND_LOCAL_UNIT_BALL_OPEN = prove
 (`!(k:A ring) (m:A ring) P j.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> open_in
             (product_topology (prime_fibre (k,m) I P)
               (\Q. adic_completion_field_topology (ring_of_integers m) Q))
             {t | t IN weil_ball (theta_weil_local (k,m) P) (&0) /\
                  ring_sub (completion_fibre (k,m) I P) t
                           (ring_1 (completion_fibre (k,m) I P)) IN
                  weil_ball (theta_weil_local (k,m) P) j} /\
            ring_1 (completion_fibre (k,m) I P) IN
            {t | t IN weil_ball (theta_weil_local (k,m) P) (&0) /\
                 ring_sub (completion_fibre (k,m) I P) t
                          (ring_1 (completion_fibre (k,m) I P)) IN
                 weil_ball (theta_weil_local (k,m) P) j}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TBND_LOCAL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `fbr = completion_fibre ((k:A ring),(m:A ring)) I P` THEN
  ABBREV_TAC
   `top = product_topology (prime_fibre ((k:A ring),(m:A ring)) I P)
            (\Q. adic_completion_field_topology (ring_of_integers m) Q)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB_REFL; RING_1]] THEN
  SUBGOAL_THEN
   `{t:tbnd_fin | t IN weil_ball (theta_weil_local ((k:A ring),m) P) (&0) /\
                  ring_sub fbr t (ring_1 fbr) IN
                  weil_ball (theta_weil_local (k,m) P) j} =
    weil_ball (theta_weil_local (k,m) P) (&0) INTER
    {t | t IN topspace top /\
         (\t. ring_add fbr t (ring_neg fbr (ring_1 fbr))) t IN
         weil_ball (theta_weil_local (k,m) P) j}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_sub; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `t:tbnd_fin` THEN
    SUBGOAL_THEN
     `weil_ball (theta_weil_local ((k:A ring),(m:A ring)) P) (&0) SUBSET
      topspace (top:tbnd_fin topology)`
    MP_TAC THENL [ASM_MESON_TAC[OPEN_IN_SUBSET]; SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_IN_INTER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
  EXISTS_TAC `top:tbnd_fin topology` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
  MP_TAC(ISPECL
   [`ring_additive_group (fbr:tbnd_fin ring)`; `top:tbnd_fin topology`;
    `ring_neg fbr (ring_1 (fbr:tbnd_fin ring))`]
   TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[RING_NEG; RING_1]);;

let TBND_FIBRE_IDELE_RESTRICTION_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> continuous_map
             (finite_idele_topology (ring_of_integers m),
              product_topology (prime_fibre (k,m) I P)
               (\Q. adic_completion_field_topology (ring_of_integers m) Q))
             (RESTRICTION (prime_fibre (k,m) I P))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (prime_fibre ((k:A ring),(m:A ring)) I P) =
    RESTRICTION (prime_fibre (k,m) I P) o (\x:tbnd_fin. x)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF; ETA_AX]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `finite_adele_topology (ring_of_integers (m:A ring))` THEN
  ASM_SIMP_TAC[TBND_FIBRE_RESTRICTION_CONTINUOUS;
               CONTINUOUS_MAP_FINITE_IDELE_INCLUSION;
               DEDEKIND_RING_OF_INTEGERS]);;

let TBND_IDELE_UNIT_BOX_OPEN = prove
 (`!(k:A ring) (m:A ring) sx.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        FINITE sx /\
        (!P. P IN sx
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
        ==> open_in (finite_idele_topology (ring_of_integers m))
             {y | y IN topspace(finite_idele_topology (ring_of_integers m)) /\
                  !P. P IN {P | prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k})} /\
                      ~(P IN sx)
                      ==> !Q. Q IN prime_fibre (k,m) I P
                              ==> y Q IN
                                  {z | ring_unit
                                        (subring_generated
                                          (fraction_ring
                                            (adic_completion_ring
                                              (ring_of_integers m) Q))
                                          (IMAGE (ring_fractionate
                                                   (adic_completion_ring
                                                     (ring_of_integers m) Q)
                                                   {a | ring_regular
                                                         (adic_completion_ring
                                                           (ring_of_integers m)
                                                           Q) a})
                                                 (ring_carrier
                                                   (adic_completion_ring
                                                     (ring_of_integers m)
                                                     Q)))) z}}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{Q | prime_ideal (ring_of_integers (m:A ring)) Q /\
          ~(Q = {ring_0(ring_of_integers m)})}`;
    `\Q. subtopology
          (adic_completion_field_topology (ring_of_integers (m:A ring)) Q)
          {x | ring_unit
                (fraction_ring(adic_completion_ring (ring_of_integers m) Q))
                x}`;
    `\Q. {z | ring_unit
              (subring_generated
                (fraction_ring
                  (adic_completion_ring (ring_of_integers (m:A ring)) Q))
                (IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers m) Q)
                         {a | ring_regular
                               (adic_completion_ring
                                 (ring_of_integers m) Q) a})
                       (ring_carrier
                         (adic_completion_ring (ring_of_integers m) Q)))) z}`;
    `\P. prime_fibre ((k:A ring),(m:A ring)) I P`;
    `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})}`;
    `sx:(A->bool)->bool`] TBND_RESTRICTED_PRODUCT_FIBRE_BOX) THEN
  REWRITE_TAC[GSYM finite_idele_topology] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (m:A ring)`; `Q:A->bool`]
      ADIC_COMPLETION_INTEGRAL_UNITS) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM];
    ASM_SIMP_TAC[TBND_PRIME_FIBRE];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
      MATCH_MP_TAC TBND_PRIME_BELOW THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`P1:A->bool`; `P2:A->bool`; `Q:A->bool`] THEN
    STRIP_TAC THEN MATCH_MP_TAC TBND_PRIME_FIBRE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A ring`; `Q:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The stabilizer of a family: an open set of PT that contains the unit      *)
(* pair and whose pairs fix the family.                                      *)
(* ------------------------------------------------------------------------- *)

let TBND_FAM_STABILIZER = prove
 (`!(k:A ring) (m:A ring) par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (par,fam) IN theta_weil_space (k,m)
        ==> ?u. open_in
                 (prod_topology
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   (idele_topology m)) u /\
                (ring_matrix_1 (adele_ring k),ring_1 (adele_ring m)) IN u /\
                !q. q IN u /\ q IN theta_pairs (k,m)
                    ==> theta_weil_fam_act (k,m) q fam = fam`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_SPACE]) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN
   `dedekind_domain (ring_of_integers (k:A ring)) /\
    dedekind_domain (ring_of_integers (m:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `sx = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              ~(P IN theta_weil_good (k,m) /\
                (fam:(A->bool)->tbnd_fin->complex) P =
                theta_weil_ind (k,m) P)}` THEN
  SUBGOAL_THEN
   `FINITE(sx:(A->bool)->bool) /\
    (!P. P IN sx
         ==> prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k})) /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(P IN sx)
         ==> P IN theta_weil_good (k,m) /\
             (fam:(A->bool)->tbnd_fin->complex) P = theta_weil_ind (k,m) P)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sx" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}) /\ ~(P IN theta_weil_good (k,m))} UNION
        {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~((fam:(A->bool)->tbnd_fin->complex) P =
               theta_weil_ind (k,m) P)}` THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN EXPAND_TAC "sx" THEN SET_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  (* the exponents of smoothness *)
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (GEN `P:A->bool`
   (SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
           `(fam:(A->bool)->tbnd_fin->complex) P`] TBND_LOCAL_SMOOTH))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:(A->bool)->num` (LABEL_TAC "smooth")) THEN
  (* the boxes *)
  ABBREV_TAC
   `bx = \(i:num) (j:num).
          cartesian_product
           {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                ~(P = {ring_0(ring_of_integers k)})}
           (\P. if P IN sx
                then {y | y IN ring_carrier
                               (fraction_ring
                                 (adic_completion_ring
                                   (ring_of_integers k) P)) /\
                          adic_completion_abs (ring_of_integers k) P
                           (ring_sub
                             (fraction_ring
                               (adic_completion_ring
                                 (ring_of_integers k) P)) y
                             (if i = j
                              then ring_1
                                    (fraction_ring
                                      (adic_completion_ring
                                        (ring_of_integers k) P))
                              else ring_0
                                    (fraction_ring
                                      (adic_completion_ring
                                        (ring_of_integers k) P)))) <=
                          inv(&(ideal_norm (ring_of_integers k) P)) pow
                          (nn:(A->bool)->num) P}
                else IMAGE (ring_fractionate
                             (adic_completion_ring (ring_of_integers k) P)
                             {a | ring_regular
                                   (adic_completion_ring
                                     (ring_of_integers k) P) a})
                           (ring_carrier
                             (adic_completion_ring
                               (ring_of_integers k) P)))` THEN
  SUBGOAL_THEN
   `!i j. open_in (finite_adele_topology (ring_of_integers (k:A ring)))
                  ((bx:num->num->tbnd_fin->bool) i j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "bx" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `sx:(A->bool)->bool`; `nn:(A->bool)->num`;
      `\P:A->bool.
         if (i:num) = j
         then ring_1
               (fraction_ring
                 (adic_completion_ring (ring_of_integers (k:A ring)) P))
         else ring_0
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P))`]
     TBND_ENTRY_BOX_OPEN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `bh = {y:tbnd_fin |
           y IN topspace(finite_idele_topology
                          (ring_of_integers (m:A ring))) /\
           (!P. P IN sx
                ==> RESTRICTION (prime_fibre ((k:A ring),m) I P) y IN
                    {t | t IN weil_ball (theta_weil_local (k,m) P) (&0) /\
                         ring_sub (completion_fibre (k,m) I P) t
                                  (ring_1 (completion_fibre (k,m) I P)) IN
                         weil_ball (theta_weil_local (k,m) P)
                                   (&((nn:(A->bool)->num) P))}) /\
           (!P. P IN {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})} /\
                ~(P IN sx)
                ==> !Q. Q IN prime_fibre (k,m) I P
                        ==> y Q IN
                            {z | ring_unit
                                  (subring_generated
                                    (fraction_ring
                                      (adic_completion_ring
                                        (ring_of_integers m) Q))
                                    (IMAGE (ring_fractionate
                                             (adic_completion_ring
                                               (ring_of_integers m) Q)
                                             {a | ring_regular
                                                   (adic_completion_ring
                                                     (ring_of_integers m)
                                                     Q) a})
                                           (ring_carrier
                                             (adic_completion_ring
                                               (ring_of_integers m)
                                               Q)))) z})}` THEN
  SUBGOAL_THEN
   `open_in (finite_idele_topology (ring_of_integers (m:A ring)))
            (bh:tbnd_fin->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "bh" THEN MATCH_MP_TAC TBND_OPEN_IN_CONJ THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_FORALL_IN THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC
       `product_topology (prime_fibre ((k:A ring),(m:A ring)) I P)
          (\Q. adic_completion_field_topology (ring_of_integers m) Q)` THEN
      CONV_TAC(LAND_CONV(RAND_CONV ETA_CONV)) THEN
      ASM_SIMP_TAC[TBND_FIBRE_IDELE_RESTRICTION_CONTINUOUS;
                   TBND_LOCAL_UNIT_BALL_OPEN];
      MATCH_MP_TAC TBND_IDELE_UNIT_BOX_OPEN THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `{p:tbnd_adele^2^2#tbnd_adele |
      p IN topspace
            (prod_topology
              (general_linear_topology (adele_ring (k:A ring))
                                       (adele_topology k))
              (idele_topology (m:A ring))) /\
      (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
             ==> SND((FST p)$i$j) IN (bx:num->num->tbnd_fin->bool) i j) /\
      SND(SND p) IN (bh:tbnd_fin->bool)}` THEN
  REPEAT CONJ_TAC THENL
   [(* open *)
    REWRITE_TAC[FORALL_1_2_2] THEN
    REPEAT(MATCH_MP_TAC TBND_OPEN_IN_CONJ THEN CONJ_TAC) THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THENL
     [EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))`;
      EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))`;
      EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))`;
      EXISTS_TAC `finite_adele_topology (ring_of_integers (k:A ring))`;
      EXISTS_TAC `finite_idele_topology (ring_of_integers (m:A ring))`] THEN
    ASM_SIMP_TAC[TBND_PAIRS_ENTRY_FINITE_CONTINUOUS;
                 TBND_PAIRS_IDELE_FINITE_CONTINUOUS; ARITH];
    (* the unit pair *)
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; FST; SND;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY;
                 RING_UNIT_1] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC
       `general_linear_group (adele_ring (k:A ring)):(tbnd_adele^2^2)group`
       GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2] THEN
      EXPAND_TAC "bx" THEN
      REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[SND; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN COND_CASES_TAC THEN
      SIMP_TAC[IN_ELIM_THM; RING_0; RING_1; RING_SUB_REFL;
               ADIC_COMPLETION_ABS_0; REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS;
               IN_SUBRING_0; IN_SUBRING_1; SUBRING_ADIC_COMPLETION_INTEGERS];
      EXPAND_TAC "bh" THEN
      ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_FINITE_IDELE_TOPOLOGY] THEN
      REWRITE_TAC[adele_ring; PROD_RING; SND; RING_UNIT_1] THEN
      REWRITE_TAC[GSYM adele_ring] THEN CONJ_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
          THETA_WEIL_COMPONENTS_FINITE) THEN
        ASM_SIMP_TAC[] THEN
        DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
        REWRITE_TAC[semilocal_idele; adele_ring; PROD_RING; SND] THEN
        DISCH_THEN SUBST1_TAC THEN
        MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                      `&((nn:(A->bool)->num) P):int`]
          TBND_LOCAL_UNIT_BALL_OPEN) THEN
        ASM_SIMP_TAC[IN_ELIM_THM];
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN X_GEN_TAC `Q:A->bool` THEN
        DISCH_TAC THEN
        MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
          TBND_PRIME_FIBRE) THEN
        ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `Q:A->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL; TBND_RING_UNIT_1_SUBRING]]];
    ALL_TAC] THEN
  (* the pairs of the set fix the family *)
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_THM; FST; SND; TBND_IN_PAIRS] THEN
  MAP_EVERY X_GEN_TAC [`g:tbnd_adele^2^2`; `h:tbnd_adele`] THEN
  STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[TBND_FAM_ACT; FST; SND] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `g:tbnd_adele^2^2` (el 0 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `h:tbnd_adele` (el 2 (CONJUNCTS th)))) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; semilocal_idele] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> SND((g:tbnd_adele^2^2)$i$j) IN
              ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
              (ring_matrix_map (\a:tbnd_adele. SND a (P:A->bool)) g:
               tbnd_loc^2^2)$i$j = SND(g$i$j) P`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`] o check
     (fun th -> is_forall(concl th) &&
                free_in `bx:num->num->tbnd_fin->bool` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET o SPECL [`i:num`; `j:num`])
    THEN ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(P:A->bool) IN sx` THENL
   [REMOVE_THEN "smooth" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`] o check
       (fun th -> is_forall(concl th) &&
                  free_in `bx:num->num->tbnd_fin->bool` (concl th) &&
                  not(free_in
                       `open_in:(tbnd_fin)topology->(tbnd_fin->bool)->bool`
                       (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "bx" THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_ELIM_THM] THEN SIMP_TAC[];
      UNDISCH_TAC `SND(h:tbnd_adele) IN (bh:tbnd_fin->bool)` THEN
      EXPAND_TAC "bh" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:A->bool) IN theta_weil_good (k,m) /\
    (fam:(A->bool)->tbnd_fin->complex) P = theta_weil_ind (k,m) P`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TACT_PAIR_IND_AT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC ADIC_COMPLETION_ABS_FINITE_ADELE_LE_1 THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[RING_OF_INTEGERS] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
        NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`] o check
     (fun th -> is_forall(concl th) &&
                free_in `bx:num->num->tbnd_fin->bool` (concl th) &&
                not(free_in
                     `open_in:(tbnd_fin)topology->(tbnd_fin->bool)->bool`
                     (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "bx" THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; IN_ELIM_THM];
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_LOCAL_DATUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o el 8 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[semilocal_integral_units; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `SND(h:tbnd_adele) IN (bh:tbnd_fin->bool)` THEN
    EXPAND_TAC "bh" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `Q:A->bool`) THEN
    ASM_REWRITE_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* The family of act p v is locally constant in the pair p.                  *)
(* ------------------------------------------------------------------------- *)

let TBND_ACT_IN_SPACE = prove
 (`!(k:A ring) (m:A ring) chi par fam (p:tbnd_adele^2^2#tbnd_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        (par,fam) IN theta_weil_space (k,m) /\ p IN theta_pairs (k,m)
        ==> (theta_weil_par_act (k,m) p par,theta_weil_fam_act (k,m) p fam)
            IN theta_weil_space (k,m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                `chi:tbnd_adele->complex`] THETA_WEIL_K1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p:tbnd_adele^2^2#tbnd_adele`;
    `(par:(A->real)->complex#real#real),
     (fam:(A->bool)->tbnd_fin->complex)`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[theta_weil_act]);;

let TBND_FAM_ACT_LOCALLY_CONSTANT = prove
 (`!(k:A ring) (m:A ring) chi par fam (p0:tbnd_adele^2^2#tbnd_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        (par,fam) IN theta_weil_space (k,m) /\ p0 IN theta_pairs (k,m)
        ==> ?u. open_in
                 (prod_topology
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   (idele_topology m)) u /\
                p0 IN u /\
                !p. p IN u /\ p IN theta_pairs (k,m)
                    ==> theta_weil_fam_act (k,m) p fam =
                        theta_weil_fam_act (k,m) p0 fam`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `m:A ring`; `chi:tbnd_adele->complex`;
    `par:(A->real)->complex#real#real`;
    `fam:(A->bool)->tbnd_fin->complex`;
    `p0:tbnd_adele^2^2#tbnd_adele`] THEN
  SUBGOAL_THEN `?g0 h0. p0 = (g0:tbnd_adele^2^2),(h0:tbnd_adele)`
   (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)
  THENL [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                `par:(A->real)->complex#real#real`;
                `fam:(A->bool)->tbnd_fin->complex`] TBND_FAM_STABILIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:tbnd_adele^2^2#tbnd_adele->bool`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_PAIRS]) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `g0:tbnd_adele^2^2`;
                `h0:tbnd_adele`] TBND_PAIRS_TRANSLATE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC
   `{p:tbnd_adele^2^2#tbnd_adele |
      p IN topspace
            (prod_topology
              (general_linear_topology (adele_ring (k:A ring))
                                       (adele_topology k))
              (idele_topology (m:A ring))) /\
      (\p. ring_matrix_mul (adele_ring k)
             (ring_matrix_inv (adele_ring k) (g0:tbnd_adele^2^2)) (FST p),
           ring_mul (adele_ring m) (ring_inv (adele_ring m) (h0:tbnd_adele))
                    (SND p)) p IN w}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC
     `prod_topology
       (general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
        (tbnd_adele^2^2)topology)
       (idele_topology (m:A ring))` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; FST; SND;
                 TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_IDELE_TOPOLOGY] THEN
    MP_TAC(ISPECL [`adele_ring (k:A ring)`; `g0:tbnd_adele^2^2`;
                   `g0:tbnd_adele^2^2`] TBND_GENERAL_LINEAR_GROUP_INV_MUL) THEN
    MP_TAC(ISPECL [`adele_ring (m:A ring)`; `h0:tbnd_adele`;
                   `h0:tbnd_adele`] TBND_RING_UNIT_INV_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`g:tbnd_adele^2^2`; `h:tbnd_adele`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `g0:tbnd_adele^2^2`;
                `h0:tbnd_adele`; `g:tbnd_adele^2^2`; `h:tbnd_adele`]
    TBND_PAIRS_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `q = (ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_inv (adele_ring k) (g0:tbnd_adele^2^2))
           (g:tbnd_adele^2^2),
         ring_mul (adele_ring (m:A ring))
           (ring_inv (adele_ring m) (h0:tbnd_adele)) (h:tbnd_adele))` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                `chi:tbnd_adele->complex`] THETA_WEIL_K1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(g0:tbnd_adele^2^2),(h0:tbnd_adele)`;
    `q:tbnd_adele^2^2#tbnd_adele`;
    `(par:(A->real)->complex#real#real),
     (fam:(A->bool)->tbnd_fin->complex)`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[theta_weil_act; PAIR_EQ] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The parameters of act p v are continuous in the pair p.                   *)
(* ------------------------------------------------------------------------- *)

let TBND_PAR_ACT = prove
 (`!(k:A ring) (m:A ring) (p:tbnd_adele^2^2#tbnd_adele) par v.
        theta_weil_par_act (k,m) p par v =
        if v IN infinite_places k
        then weil_arch_act
               (ring_mat2 (FST((FST p)$1$1) (infinite_place_embedding k v))
                          (FST((FST p)$1$2) (infinite_place_embedding k v))
                          (FST((FST p)$2$1) (infinite_place_embedding k v))
                          (FST((FST p)$2$2) (infinite_place_embedding k v)),
                (FST(SND p) (theta_weil_emb1 (k,m) v),
                 FST(SND p) (theta_weil_emb2 (k,m) v)))
               (FST(par v),FST(SND(par v)),SND(SND(par v)))
        else par v`,
  REWRITE_TAC[FORALL_PAIR_THM; theta_weil_par_act; RING_MATRIX_MAP_MAT2_EXPAND;
              PAIR; FST; SND]);;

let TBND_PAR_ACT_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) par v.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        v IN infinite_places k /\
        &0 < FST(SND(par v)) /\ &0 < SND(SND(par v))
        ==> continuous_map
             (subtopology
               (prod_topology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (idele_topology m))
               (theta_pairs (k,m)),
              euclidean)
             (\p. FST(theta_weil_par_act (k,m) p par v)) /\
            continuous_map
             (subtopology
               (prod_topology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (idele_topology m))
               (theta_pairs (k,m)),
              euclideanreal)
             (\p. FST(SND(theta_weil_par_act (k,m) p par v))) /\
            continuous_map
             (subtopology
               (prod_topology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (idele_topology m))
               (theta_pairs (k,m)),
              euclideanreal)
             (\p. SND(SND(theta_weil_par_act (k,m) p par v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[TBND_PAR_ACT] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subtopology
      (prod_topology
        (general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
         (tbnd_adele^2^2)topology)
        (idele_topology (m:A ring)))
      (theta_pairs (k,m))`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       FST((FST p)$1$1) (infinite_place_embedding (k:A ring) v)`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       FST((FST p)$1$2) (infinite_place_embedding (k:A ring) v)`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       FST((FST p)$2$1) (infinite_place_embedding (k:A ring) v)`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       FST((FST p)$2$2) (infinite_place_embedding (k:A ring) v)`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       FST(SND p) (theta_weil_emb1 ((k:A ring),(m:A ring)) v)`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       FST(SND p) (theta_weil_emb2 ((k:A ring),(m:A ring)) v)`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       FST((par:(A->real)->complex#real#real) v)`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       FST(SND((par:(A->real)->complex#real#real) v))`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       SND(SND((par:(A->real)->complex#real#real) v))`]
   WEIL_ARCH_ACT_CONTINUOUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_REAL_CONST; CONTINUOUS_MAP_CONST;
              TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      ASM_SIMP_TAC[TBND_PAIRS_ENTRY_COMPONENT_CONTINUOUS;
                   TBND_PAIRS_IDELE_COMPONENT_CONTINUOUS; ARITH] THEN
      NO_TAC) THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; TBND_IN_PAIRS; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`g:tbnd_adele^2^2`; `h:tbnd_adele`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_det complex_ring
     (ring_matrix_map
       (\a:tbnd_adele. FST a (infinite_place_embedding (k:A ring) v))
       (g:tbnd_adele^2^2)) =
    FST (h:tbnd_adele) (theta_weil_emb1 (k,(m:A ring)) v) *
    FST h (theta_weil_emb2 (k,m) v)`
  MP_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_THEN
     `idelic_norm ((k:A ring),(m:A ring)) I (h:tbnd_adele) =
      ring_matrix_det (adele_ring k) (g:tbnd_adele^2^2)`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    REWRITE_TAC[RING_MATRIX_MAP_MAT2_EXPAND; COMPLEX_RING_MATRIX_DET_MAT2]]);;

(* ------------------------------------------------------------------------- *)
(* Statement c (clause K8).                                                  *)
(* ------------------------------------------------------------------------- *)

let TBND_EV_ACT_CONTINUOUS = prove
 (`!(k:A ring) (m:A ring) chi par fam (x:tbnd_adele).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        (par,fam) IN theta_weil_space (k,m)
        ==> continuous_map
             (subtopology
               (prod_topology
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 (idele_topology m))
               (theta_pairs (k,m)),
              euclidean)
             (\p. theta_weil_ev (k,m) (theta_weil_act (k,m) p (par,fam)) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_weil_act; theta_weil_ev] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_SPACE]) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[theta_weil_par_ev] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_CPRODUCT THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                  `par:(A->real)->complex#real#real`; `v:A->real`]
      TBND_PAR_ACT_CONTINUOUS) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subtopology
        (prod_topology
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
           (tbnd_adele^2^2)topology)
          (idele_topology (m:A ring)))
        (theta_pairs (k,m))`;
      `&1`;
      `\p:tbnd_adele^2^2#tbnd_adele.
         FST(theta_weil_par_act ((k:A ring),(m:A ring)) p par v)`;
      `\p:tbnd_adele^2^2#tbnd_adele.
         FST(SND(theta_weil_par_act ((k:A ring),(m:A ring)) p par v))`;
      `\p:tbnd_adele^2^2#tbnd_adele.
         SND(SND(theta_weil_par_act ((k:A ring),(m:A ring)) p par v))`;
      `\p:tbnd_adele^2^2#tbnd_adele.
         FST (x:tbnd_adele) (theta_weil_emb1 ((k:A ring),(m:A ring)) v)`;
      `\p:tbnd_adele^2^2#tbnd_adele.
         FST (x:tbnd_adele) (theta_weil_emb2 ((k:A ring),(m:A ring)) v)`]
     WEIL_ARCH_GAUSS_CONTINUOUS) THEN
    REWRITE_TAC[PAIR; CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
    X_GEN_TAC `p:tbnd_adele^2^2#tbnd_adele` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:tbnd_adele->complex`;
                  `par:(A->real)->complex#real#real`;
                  `fam:(A->bool)->tbnd_fin->complex`;
                  `p:tbnd_adele^2^2#tbnd_adele`] TBND_ACT_IN_SPACE) THEN
    ASM_REWRITE_TAC[TBND_IN_SPACE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV; TOPSPACE_SUBTOPOLOGY;
              IN_INTER] THEN
  X_GEN_TAC `p0:tbnd_adele^2^2#tbnd_adele` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:tbnd_adele->complex`;
                `par:(A->real)->complex#real#real`;
                `fam:(A->bool)->tbnd_fin->complex`;
                `p0:tbnd_adele^2^2#tbnd_adele`]
    TBND_FAM_ACT_LOCALLY_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:tbnd_adele^2^2#tbnd_adele->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `(u:tbnd_adele^2^2#tbnd_adele->bool) INTER theta_pairs (k,m)` THEN
  ASM_REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
   [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `u:tbnd_adele^2^2#tbnd_adele->bool` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let THETA_WEIL_K8 = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> (!v x. v IN (theta_weil_space (k,m)) /\
                   x IN ring_carrier(adele_ring m)
                   ==> continuous_map
                        (subtopology
                          (prod_topology
                            (general_linear_topology (adele_ring k)
                                                     (adele_topology k))
                            (idele_topology m))
                          (theta_pairs (k,m)),
                         euclidean)
                        (\p. (theta_weil_ev (k,m))
                               ((theta_weil_act (k,m)) p v) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TBND_EV_ACT_CONTINUOUS THEN
  EXISTS_TAC `chi:tbnd_adele->complex` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Statement d (clause K7): the majorant on a compact set of pairs.          *)
(* ------------------------------------------------------------------------- *)

let TBND_EV_ACT_MAJORANT = prove
 (`!(k:A ring) (m:A ring) chi C par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        compact_in
         (prod_topology
           (general_linear_topology (adele_ring k) (adele_topology k))
           (idele_topology m)) C /\
        C SUBSET theta_pairs (k,m) /\
        (par,fam) IN theta_weil_space (k,m)
        ==> ?a0 c0 H.
              &0 < c0 /\ (!y. &0 <= H y) /\
              schwartz_bruhat (finite_adele_topology (ring_of_integers m))
                              (\y. Cx(H y)) /\
              !p x. p IN C /\ x IN ring_carrier(adele_ring m)
                    ==> norm(theta_weil_ev (k,m)
                               (theta_weil_act (k,m) p (par,fam)) x) <=
                        a0 * exp(--c0 * sum (complex_embeddings m)
                                            (\g. norm(FST x g) pow 2)) *
                        H(SND x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `pt = prod_topology
          (general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
           (tbnd_adele^2^2)topology)
          (idele_topology (m:A ring))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_SPACE]) THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN C
        ==> p IN theta_pairs ((k:A ring),(m:A ring)) /\
            (theta_weil_par_act (k,m) p par,theta_weil_fam_act (k,m) p fam)
            IN theta_weil_space (k,m)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:tbnd_adele^2^2#tbnd_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(p:tbnd_adele^2^2#tbnd_adele) IN theta_pairs ((k:A ring),(m:A ring))`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TBND_ACT_IN_SPACE THEN
    EXISTS_TAC `chi:tbnd_adele->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* finitely many families *)
  SUBGOAL_THEN
   `FINITE(IMAGE (\p:tbnd_adele^2^2#tbnd_adele.
                    theta_weil_fam_act ((k:A ring),(m:A ring)) p fam) C)`
  MP_TAC THENL
   [MATCH_MP_TAC TBND_LOCALLY_CONSTANT_FINITE_IMAGE THEN
    EXISTS_TAC `pt:(tbnd_adele^2^2#tbnd_adele)topology` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p0:tbnd_adele^2^2#tbnd_adele` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `chi:tbnd_adele->complex`;
                  `par:(A->real)->complex#real#real`;
                  `fam:(A->bool)->tbnd_fin->complex`;
                  `p0:tbnd_adele^2^2#tbnd_adele`]
      TBND_FAM_ACT_LOCALLY_CONSTANT) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `u:tbnd_adele^2^2#tbnd_adele->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `fs = IMAGE (\p:tbnd_adele^2^2#tbnd_adele.
                  theta_weil_fam_act ((k:A ring),(m:A ring)) p fam) C` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!fm. fm IN fs
         ==> schwartz_bruhat
              (finite_adele_topology (ring_of_integers (m:A ring)))
              (\y. Cx(norm(theta_weil_fam_ev ((k:A ring),m) fm
                             (ring_0 (infinite_adele_ring m),y))))`
  ASSUME_TAC THENL
   [EXPAND_TAC "fs" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:tbnd_adele^2^2#tbnd_adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`finite_adele_topology (ring_of_integers (m:A ring))`;
      `\y:tbnd_fin. theta_weil_fam_ev ((k:A ring),(m:A ring))
                      (theta_weil_fam_act (k,m) p fam)
                      (ring_0 (infinite_adele_ring m),y)`;
      `\z:complex. Cx(norm z)`] TBND_SCHWARTZ_BRUHAT_COMPOSE) THEN
    REWRITE_TAC[COMPLEX_NORM_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC THETA_WEIL_FAM_SCHWARTZ_BRUHAT THEN
    EXISTS_TAC
     `theta_weil_par_act ((k:A ring),(m:A ring))
        (p:tbnd_adele^2^2#tbnd_adele) par` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the parameters on the compact set *)
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> continuous_map (subtopology pt C,euclideanreal)
             (\p:tbnd_adele^2^2#tbnd_adele.
                FST(SND(theta_weil_par_act (k,(m:A ring)) p par v))) /\
            continuous_map (subtopology pt C,euclideanreal)
             (\p:tbnd_adele^2^2#tbnd_adele.
                SND(SND(theta_weil_par_act (k,(m:A ring)) p par v)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`;
                  `par:(A->real)->complex#real#real`; `v:A->real`]
      TBND_PAR_ACT_CONTINUOUS) THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v p. v IN infinite_places (k:A ring) /\ p IN C
          ==> &0 < FST(SND(theta_weil_par_act (k,(m:A ring))
                             (p:tbnd_adele^2^2#tbnd_adele) par v)) /\
              &0 < SND(SND(theta_weil_par_act (k,m) p par v))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:tbnd_adele^2^2#tbnd_adele` o check
     (fun th -> free_in `theta_weil_space ((k:A ring),(m:A ring))`
                        (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[TBND_IN_SPACE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. &0 < e /\
        !v p. v IN infinite_places (k:A ring) /\ p IN C
              ==> e <= FST(SND(theta_weil_par_act (k,(m:A ring))
                                 (p:tbnd_adele^2^2#tbnd_adele) par v)) /\
                  e <= SND(SND(theta_weil_par_act (k,m) p par v))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!v. v IN infinite_places (k:A ring)
          ==> ?e. &0 < e /\
                  !p. p IN C
                      ==> e <= FST(SND(theta_weil_par_act (k,(m:A ring))
                                   (p:tbnd_adele^2^2#tbnd_adele) par v)) /\
                          e <= SND(SND(theta_weil_par_act (k,m) p par v))`
    MP_TAC THENL
     [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`pt:(tbnd_adele^2^2#tbnd_adele)topology`;
        `\p:tbnd_adele^2^2#tbnd_adele.
           FST(SND(theta_weil_par_act ((k:A ring),(m:A ring)) p par v))`;
        `C:tbnd_adele^2^2#tbnd_adele->bool`]
       TBND_COMPACT_POSITIVE_LOWER_BOUND) THEN
      MP_TAC(ISPECL
       [`pt:(tbnd_adele^2^2#tbnd_adele)topology`;
        `\p:tbnd_adele^2^2#tbnd_adele.
           SND(SND(theta_weil_par_act ((k:A ring),(m:A ring)) p par v))`;
        `C:tbnd_adele^2^2#tbnd_adele->bool`]
       TBND_COMPACT_POSITIVE_LOWER_BOUND) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `min e1 e2` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `p:tbnd_adele^2^2#tbnd_adele` THEN DISCH_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `p:tbnd_adele^2^2#tbnd_adele` o
        check (fun th -> is_forall(concl th) &&
                         free_in `(<=):real->real->bool` (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `ef:(A->real)->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ef:(A->real)->real`; `infinite_places (k:A ring)`]
      LOWER_BOUND_FINITE_SET_REAL_POS) THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `e:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[REAL_LE_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pt:(tbnd_adele^2^2#tbnd_adele)topology`;
    `\p:tbnd_adele^2^2#tbnd_adele.
       product (infinite_places (k:A ring))
        (\v. sqrt(FST(SND(theta_weil_par_act (k,(m:A ring)) p par v)) *
                  SND(SND(theta_weil_par_act (k,m) p par v))))`;
    `C:tbnd_adele^2^2#tbnd_adele->bool`] TBND_COMPACT_BOUNDED_ABOVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SQRT THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b:real`)] THEN
  MAP_EVERY EXISTS_TAC
   [`abs b`; `pi * e`;
    `\y:tbnd_fin.
        sum fs (\fm. norm(theta_weil_fam_ev ((k:A ring),(m:A ring)) fm
                            (ring_0 (infinite_adele_ring m),y)))`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; SUM_POS_LE; NORM_POS_LE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM VSUM_CX] THEN
    MATCH_MP_TAC TBND_SCHWARTZ_BRUHAT_VSUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:tbnd_adele^2^2#tbnd_adele`; `x:tbnd_adele`] THEN
  STRIP_TAC THEN REWRITE_TAC[theta_weil_act] THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`;
    `theta_weil_par_act ((k:A ring),(m:A ring))
       (p:tbnd_adele^2^2#tbnd_adele) par`;
    `theta_weil_fam_act ((k:A ring),(m:A ring))
       (p:tbnd_adele^2^2#tbnd_adele) fam`;
    `e:real`; `x:tbnd_adele`] TBND_EV_BOUND) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x1 <= x2 ==> y <= x1 ==> y <= x2`) THEN
  SUBGOAL_THEN
   `norm(theta_weil_fam_ev ((k:A ring),(m:A ring))
           (theta_weil_fam_act (k,m) (p:tbnd_adele^2^2#tbnd_adele) fam)
           (ring_0 (infinite_adele_ring m),SND(x:tbnd_adele))) <=
    sum fs (\fm. norm(theta_weil_fam_ev (k,m) fm
                        (ring_0 (infinite_adele_ring m),SND x)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`{theta_weil_fam_act ((k:A ring),(m:A ring))
          (p:tbnd_adele^2^2#tbnd_adele) fam}`;
      `fs:((A->bool)->tbnd_fin->complex)->bool`;
      `\fm. norm(theta_weil_fam_ev ((k:A ring),(m:A ring)) fm
                   (ring_0 (infinite_adele_ring m),SND(x:tbnd_adele)))`]
     SUM_SUBSET_SIMPLE) THEN
    ASM_REWRITE_TAC[SUM_SING; NORM_POS_LE; SING_SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "fs" THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `p:tbnd_adele^2^2#tbnd_adele` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `product (infinite_places (k:A ring))
     (\v. sqrt(FST(SND(theta_weil_par_act (k,(m:A ring))
                        (p:tbnd_adele^2^2#tbnd_adele) par v)) *
               SND(SND(theta_weil_par_act (k,m) p par v)))) <= abs b`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `p:tbnd_adele^2^2#tbnd_adele` o check
     (fun th -> free_in `b:real` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; NORM_POS_LE];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]]);;

let THETA_WEIL_K7 = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> (!C v. compact_in
                    (prod_topology
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k))
                      (idele_topology m)) C /\
                   C SUBSET theta_pairs (k,m) /\
                   v IN (theta_weil_space (k,m))
                   ==> ?a0 c0 H.
                         &0 < c0 /\ (!y. &0 <= H y) /\
                         schwartz_bruhat
                           (finite_adele_topology (ring_of_integers m))
                           (\y. Cx(H y)) /\
                         !p x. p IN C /\ x IN ring_carrier(adele_ring m)
                               ==> norm((theta_weil_ev (k,m))
                                          ((theta_weil_act (k,m)) p v) x) <=
                                   a0 * exp(--c0 * sum (complex_embeddings m)
                                              (\g. norm(FST x g) pow 2)) *
                                   H(SND x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC
   `C:tbnd_adele^2^2#tbnd_adele->bool` THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TBND_EV_ACT_MAJORANT THEN
  EXISTS_TAC `chi:tbnd_adele->complex` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas for the pure tensor: sums of terms carried by two families *)
(* of points; an extension of a field without real embedding has none; the   *)
(* value of an infinite adele at an embedding.                               *)
(* ------------------------------------------------------------------------- *)

let TBND_SUM_SUM_DELTA = prove
 (`!(s:J->bool) (t:K->bool) (a:K->J) (b:K->J) (f:K->J->J->real).
        FINITE s /\ FINITE t /\ (!v. v IN t ==> a v IN s /\ b v IN s)
        ==> sum s (\w. sum s (\w'. sum t (\v. if w = a v /\ w' = b v
                                              then f v w w' else &0))) =
            sum t (\v. f v (a v) (b v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:J. sum s (\w':J. sum t (\v:K. if w = a v /\ w' = b v
                                    then f v w w' else &0)) =
          sum t (\v. if w = a v then f v w (b v) else &0)`
   (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `w:J` THEN
    MP_TAC(ISPECL
     [`\(w':J) (v:K). if w = (a:K->J) v /\ w' = b v
                      then (f:K->J->J->real) v w w' else &0`;
      `s:J->bool`; `t:K->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `w = (a:K->J) v` THEN ASM_REWRITE_TAC[SUM_0] THEN
    SUBGOAL_THEN
     `(\w':J. if w' = b v then f v (a v) w' else &0) =
      (\w'. if w' = (b:K->J) (v:K)
            then (f:K->J->J->real) v (a v) (b v) else &0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SUM_DELTA]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(w:J) (v:K). if w = (a:K->J) v
                   then (f:K->J->J->real) v w (b v) else &0`;
    `s:J->bool`; `t:K->bool`] SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\w:J. if w = a v then f v w (b v) else &0) =
    (\w. if w = (a:K->J) (v:K)
         then (f:K->J->J->real) v (a v) (b v) else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SUM_DELTA]]);;

let TBND_RE_VSUM_DELTA = prove
 (`!(t:K->bool) (p:K->bool) (cf:K->complex) z.
        FINITE t
        ==> Re(vsum t (\v. if p v then cf v else Cx(&0)) * z) =
            sum t (\v. if p v then Re(cf v * z) else &0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; RE_VSUM] THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; RE_CX]);;

let TBND_PHASE_SUM = prove
 (`!(s:J->bool) (t:K->bool) (a:K->J) (b:K->J) (cf:K->complex)
    (cf':K->complex) (u:J->complex).
        FINITE s /\ FINITE t /\ (!v. v IN t ==> a v IN s /\ b v IN s)
        ==> sum s (\w. sum s (\w'.
               Re(vsum t (\v. if w = a v /\ w' = b v then cf v else Cx(&0)) *
                  u w * u w') +
               Re(vsum t (\v. if w = a v /\ w' = b v then cf' v else Cx(&0)) *
                  u w * cnj(u w')))) =
            sum t (\v. Re(cf v * u(a v) * u(b v)) +
                       Re(cf' v * u(a v) * cnj(u(b v))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP TBND_RE_VSUM_DELTA (ASSUME `FINITE(t:K->bool)`);
              GSYM(MATCH_MP SUM_ADD (ASSUME `FINITE(t:K->bool)`))] THEN
  REWRITE_TAC[MESON[REAL_ADD_LID]
   `(if p then x else &0) + (if p then y else &0) =
    (if p then x + y else &0)`] THEN
  MP_TAC(ISPECL
   [`s:J->bool`; `t:K->bool`; `a:K->J`; `b:K->J`;
    `\(v:K) (w:J) (w':J).
        Re((cf:K->complex) v * (u:J->complex) w * u w') +
        Re((cf':K->complex) v * u w * cnj(u w'))`] TBND_SUM_SUM_DELTA) THEN
  ASM_REWRITE_TAC[]);;

let TBND_SUM_DELTA_MUL = prove
 (`!(s:J->bool) c p (n:J->real).
        sum s (\w. (if w = c then p else &0) * n w) =
        if c IN s then p * n c else &0`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:J->bool`; `\w:J. (p:real) * n w`; `c:J`]
    SUM_DELTA_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_LZERO]);;

let TBND_WEIGHT_SUM = prove
 (`!(s:J->bool) (t:K->bool) (a:K->J) (b:K->J) (p:K->real) (q:K->real)
    (n:J->real).
        FINITE s /\ FINITE t /\ (!v. v IN t ==> a v IN s /\ b v IN s)
        ==> sum s (\w. sum t (\v. (if w = a v then p v else &0) +
                                  (if w = b v then q v else &0)) * n w) =
            sum t (\v. p v * n(a v) + q v * n(b v))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
  MP_TAC(ISPECL
   [`\(w:J) (v:K). ((if w = (a:K->J) v then (p:K->real) v else &0) +
                    (if w = b v then (q:K->real) v else &0)) *
                   (n:J->real) w`;
    `s:J->bool`; `t:K->bool`] SUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_ADD_RDISTRIB; SUM_ADD; TBND_SUM_DELTA_MUL]);;

let TBND_REAL_EMBEDDINGS_EXTENSION = prove
 (`!(k:A ring) (m:A ring).
        ring_homomorphism (k,m) I /\ real_embeddings k = {}
        ==> real_embeddings m = {}`,
  MESON_TAC[REAL_EMBEDDINGS_EMPTY_EXTENSION]);;

let TBND_INFINITE_ADELE_AT_EMBEDDING = prove
 (`!(m:A ring) z g.
        z IN ring_carrier(infinite_adele_ring m) /\
        g IN complex_embeddings m
        ==> z g =
            if infinite_place_embedding m (\x. norm(g x)) = g
            then z(infinite_place_embedding m (\x. norm(g x)))
            else cnj(z(infinite_place_embedding m (\x. norm(g x))))`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A ring`; `g:A->complex`]
    INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INFINITE_ADELE_CNJ; CNJ_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* A Gaussian of the family in the coordinates u1, u2 (the values at the     *)
(* chosen embeddings of the two places; s1, s2 say whether the embedding E1, *)
(* E2 is the chosen one or its conjugate).                                   *)
(* ------------------------------------------------------------------------- *)

let TBND_ARCH_GAUSS_SHAPE = prove
 (`!p u1 u2 s1 s2.
        weil_arch_gauss (&1) p
          ((if s1 then u1 else cnj u1),(if s2 then u2 else cnj u2)) =
        Cx(sqrt(FST(SND p) * SND(SND p))) *
        cexp(ii * Cx(Re((if s1 <=> s2
                         then (if s1 then Cx(&4 * pi) * FST p
                               else Cx(&4 * pi) * cnj(FST p))
                         else Cx(&0)) * u1 * u2) +
                     Re((if s1 <=> s2 then Cx(&0)
                         else (if s1 then Cx(&4 * pi) * FST p
                               else Cx(&4 * pi) * cnj(FST p))) *
                        u1 * cnj u2))) *
        cexp(--Cx((&2 * pi * FST(SND p)) * norm u1 pow 2 +
                  (&2 * pi * SND(SND p)) * norm u2 pow 2))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`b:complex`; `al:real`; `be:real`] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weil_arch_gauss; weil_arch_psi; FST; SND; COMPLEX_ADD_CNJ] THEN
  AP_TERM_TAC THEN BINOP_TAC THEN AP_TERM_TAC THENL
   [SUBGOAL_THEN
     `&4 * pi *
      Re(b * (if s1 then u1 else cnj u1) * (if s2 then u2 else cnj u2)) =
      Re((if s1 <=> s2
          then (if s1 then Cx(&4 * pi) * b else Cx(&4 * pi) * cnj b)
          else Cx(&0)) * u1 * u2) +
      Re((if s1 <=> s2 then Cx(&0)
          else (if s1 then Cx(&4 * pi) * b else Cx(&4 * pi) * cnj b)) *
         u1 * cnj u2)`
    (SUBST1_TAC o SYM) THENL
     [MAP_EVERY ASM_CASES_TAC [`s1:bool`; `s2:bool`] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[complex_mul; cnj; CX_DEF; RE; IM] THEN
      CONV_TAC REAL_RING;
      REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING];
    SUBGOAL_THEN
     `norm(if s1 then u1 else cnj u1) = norm(u1:complex) /\
      norm(if s2 then u2 else cnj u2) = norm(u2:complex)`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_NORM_CNJ];
      AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Every infinite place of m is the place of E1 v or of E2 v for a place v   *)
(* of k (from the sum identity of THETA_WEIL_EMBEDDINGS at the indicator     *)
(* adele of the place).                                                      *)
(* ------------------------------------------------------------------------- *)

let TBND_PLACES_OVER = prove
 (`!(k:A ring) (m:A ring) w.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        w IN infinite_places m
        ==> ?v. v IN infinite_places k /\
                (w = (\x. norm(theta_weil_emb1 (k,m) v x)) \/
                 w = (\x. norm(theta_weil_emb2 (k,m) v x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  ABBREV_TAC
   `z = RESTRICTION (complex_embeddings (m:A ring))
          (\g. if w = (\x:A. norm((g:A->complex) x))
               then Cx(&1) else Cx(&0))` THEN
  DISCH_THEN(MP_TAC o SPEC `z:(A->complex)->complex`) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:A ring`; `s:A->complex`;
      `RESTRICTION (ring_carrier (m:A ring)) (cnj o (s:A->complex))`]
     COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM;
              TAUT `~(p /\ (q \/ r)) <=> p ==> ~q /\ ~r`] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < x /\ y = &0 ==> ~(x = &2 * y)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LT THEN
    ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; REAL_LE_POW_2] THEN
    UNDISCH_TAC `(w:A->real) IN infinite_places m` THEN
    REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:A->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g0:A->complex` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "z" THEN ASM_REWRITE_TAC[RESTRICTION; COMPLEX_NORM_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
      THETA_WEIL_COMPONENTS_INFINITE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "z" THEN ASM_SIMP_TAC[RESTRICTION; COMPLEX_NORM_0] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian part in the coordinates of the mixed space: a constant times *)
(* a phase with a real quadratic form times a Gaussian (the shape of         *)
(* WEIL_ARCH_SCHWARTZ). w1 v, w2 v are the places of E1 v, E2 v; s1 v, s2 v  *)
(* say whether E1 v, E2 v are the chosen embeddings of these places.         *)
(* ------------------------------------------------------------------------- *)

let TBND_PAR_EV_SHAPE = prove
 (`!(k:A ring) (m:A ring) par z (w1:(A->real)->A->real) w2 s1 s2.
        FINITE(infinite_places k) /\ FINITE(infinite_places m) /\
        (!v. v IN infinite_places k
             ==> w1 v IN infinite_places m /\ w2 v IN infinite_places m /\
                 z(theta_weil_emb1 (k,m) v) =
                 (if s1 v then z(infinite_place_embedding m (w1 v))
                  else cnj(z(infinite_place_embedding m (w1 v)))) /\
                 z(theta_weil_emb2 (k,m) v) =
                 (if s2 v then z(infinite_place_embedding m (w2 v))
                  else cnj(z(infinite_place_embedding m (w2 v)))))
        ==> theta_weil_par_ev (k,m) par z =
            Cx(product (infinite_places k)
                 (\v. sqrt(FST(SND(par v)) * SND(SND(par v))))) *
            cexp(ii *
                 Cx(sum (infinite_places m) (\w. sum (infinite_places m)
                  (\w'. Re(vsum (infinite_places k)
                            (\v. if w = w1 v /\ w' = w2 v
                                 then (if s1 v <=> s2 v
                                       then (if s1 v
                                             then Cx(&4 * pi) * FST(par v)
                                             else Cx(&4 * pi) *
                                                  cnj(FST(par v)))
                                       else Cx(&0))
                                 else Cx(&0)) *
                           z(infinite_place_embedding m w) *
                           z(infinite_place_embedding m w')) +
                        Re(vsum (infinite_places k)
                            (\v. if w = w1 v /\ w' = w2 v
                                 then (if s1 v <=> s2 v then Cx(&0)
                                       else (if s1 v
                                             then Cx(&4 * pi) * FST(par v)
                                             else Cx(&4 * pi) *
                                                  cnj(FST(par v))))
                                 else Cx(&0)) *
                           z(infinite_place_embedding m w) *
                           cnj(z(infinite_place_embedding m w'))))))) *
            cexp(--Cx(sum (infinite_places m)
                  (\w. sum (infinite_places k)
                        (\v. (if w = w1 v
                              then &2 * pi * FST(SND(par v)) else &0) +
                             (if w = w2 v
                              then &2 * pi * SND(SND(par v)) else &0)) *
                       norm(z(infinite_place_embedding m w)) pow 2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_places (m:A ring)`; `infinite_places (k:A ring)`;
    `w1:(A->real)->A->real`; `w2:(A->real)->A->real`;
    `\v:A->real.
        if (s1:(A->real)->bool) v <=> s2 v
        then (if s1 v
              then Cx(&4 * pi) * FST((par:(A->real)->complex#real#real) v)
              else Cx(&4 * pi) * cnj(FST(par v)))
        else Cx(&0)`;
    `\v:A->real.
        if (s1:(A->real)->bool) v <=> s2 v then Cx(&0)
        else (if s1 v
              then Cx(&4 * pi) * FST((par:(A->real)->complex#real#real) v)
              else Cx(&4 * pi) * cnj(FST(par v)))`;
    `\w:A->real. (z:(A->complex)->complex)
                 (infinite_place_embedding (m:A ring) w)`]
   TBND_PHASE_SUM) THEN
  MP_TAC(ISPECL
   [`infinite_places (m:A ring)`; `infinite_places (k:A ring)`;
    `w1:(A->real)->A->real`; `w2:(A->real)->A->real`;
    `\v:A->real. &2 * pi * FST(SND((par:(A->real)->complex#real#real) v))`;
    `\v:A->real. &2 * pi * SND(SND((par:(A->real)->complex#real#real) v))`;
    `\w:A->real. norm((z:(A->complex)->complex)
                      (infinite_place_embedding (m:A ring) w)) pow 2`]
   TBND_WEIGHT_SUM) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[theta_weil_par_ev] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `cproduct (infinite_places (k:A ring))
     (\v. weil_arch_gauss (&1) ((par:(A->real)->complex#real#real) v)
           ((if (s1:(A->real)->bool) v
             then (z:(A->complex)->complex)
                  (infinite_place_embedding (m:A ring)
                    ((w1:(A->real)->A->real) v))
             else cnj(z(infinite_place_embedding m (w1 v)))),
            (if (s2:(A->real)->bool) v
             then z(infinite_place_embedding m ((w2:(A->real)->A->real) v))
             else cnj(z(infinite_place_embedding m (w2 v))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:A->real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[TBND_ARCH_GAUSS_SHAPE] THEN
    ASM_SIMP_TAC[CPRODUCT_MUL; GSYM CX_PRODUCT; GSYM CEXP_VSUM;
                 VSUM_COMPLEX_LMUL; VSUM_CX; VSUM_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* Statement e: ev v is an adelic pure tensor.                               *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_EV_PURE_TENSOR = prove
 (`!(k:A ring) (m:A ring) v.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        v IN theta_weil_space (k,m)
        ==> adelic_pure_tensor m (theta_weil_ev (k,m) v)`,
  GEN_TAC THEN GEN_TAC THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`par:(A->real)->complex#real#real`;
    `fam:(A->bool)->tbnd_fin->complex`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TBND_IN_SPACE]) THEN
  SUBGOAL_THEN
   `FINITE(infinite_places (k:A ring)) /\
    FINITE(infinite_places (m:A ring)) /\
    ~(infinite_places (m:A ring) = {}) /\
    real_embeddings (m:A ring) = {}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES] THEN CONJ_TAC THENL
     [REWRITE_TAC[infinite_places; IMAGE_EQ_EMPTY] THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_NONEMPTY];
      MATCH_MP_TAC TBND_REAL_EMBEDDINGS_EXTENSION THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> &0 < &2 * pi * FST(SND((par:(A->real)->complex#real#real) v)) /\
            &0 < &2 * pi * SND(SND(par v))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  ABBREV_TAC
   `w1 = \v:A->real.
           (\x:A. norm(theta_weil_emb1 ((k:A ring),(m:A ring)) v x))` THEN
  ABBREV_TAC
   `w2 = \v:A->real.
           (\x:A. norm(theta_weil_emb2 ((k:A ring),(m:A ring)) v x))` THEN
  ABBREV_TAC
   `s1 = \v:A->real.
           infinite_place_embedding (m:A ring) ((w1:(A->real)->A->real) v) =
           theta_weil_emb1 (k,m) v` THEN
  ABBREV_TAC
   `s2 = \v:A->real.
           infinite_place_embedding (m:A ring) ((w2:(A->real)->A->real) v) =
           theta_weil_emb2 (k,m) v` THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places (k:A ring)
        ==> (w1:(A->real)->A->real) v IN infinite_places (m:A ring) /\
            (w2:(A->real)->A->real) v IN infinite_places m /\
            !z. z IN ring_carrier(infinite_adele_ring m)
                ==> z(theta_weil_emb1 (k,m) v) =
                    (if (s1:(A->real)->bool) v
                     then z(infinite_place_embedding m (w1 v))
                     else cnj(z(infinite_place_embedding m (w1 v)))) /\
                    z(theta_weil_emb2 (k,m) v) =
                    (if (s2:(A->real)->bool) v
                     then z(infinite_place_embedding m (w2 v))
                     else cnj(z(infinite_place_embedding m (w2 v))))`
  (LABEL_TAC "emb") THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
      THETA_WEIL_COMPONENTS_INFINITE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXPAND_TAC ["s1"; "s2"; "w1"; "w2"] THEN
    REWRITE_TAC[infinite_places; IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `theta_weil_emb1 ((k:A ring),(m:A ring)) v` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `theta_weil_emb2 ((k:A ring),(m:A ring)) v` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC TBND_INFINITE_ADELE_AT_EMBEDDING THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[adelic_pure_tensor] THEN
  EXISTS_TAC
   `\x:((A->real)->real)#((A->real)->complex).
      cexp(ii *
           Cx(sum (infinite_places (m:A ring)) (\w. sum (infinite_places m)
            (\w'. Re(vsum (infinite_places (k:A ring))
                      (\v. if w = (w1:(A->real)->A->real) v /\
                              w' = (w2:(A->real)->A->real) v
                           then (if (s1:(A->real)->bool) v <=>
                                    (s2:(A->real)->bool) v
                                 then (if s1 v
                                       then Cx(&4 * pi) *
                                            FST((par:(A->real)->
                                                 complex#real#real) v)
                                       else Cx(&4 * pi) * cnj(FST(par v)))
                                 else Cx(&0))
                           else Cx(&0)) *
                     SND x w * SND x w') +
                  Re(vsum (infinite_places k)
                      (\v. if w = w1 v /\ w' = w2 v
                           then (if s1 v <=> s2 v then Cx(&0)
                                 else (if s1 v
                                       then Cx(&4 * pi) * FST(par v)
                                       else Cx(&4 * pi) * cnj(FST(par v))))
                           else Cx(&0)) *
                     SND x w * cnj(SND x w')))))) *
      cexp(--Cx(sum (infinite_places m)
            (\w. sum (infinite_places k)
                  (\v. (if w = w1 v
                        then &2 * pi * FST(SND(par v)) else &0) +
                       (if w = w2 v
                        then &2 * pi * SND(SND(par v)) else &0)) *
                 norm(SND x w) pow 2)))` THEN
  EXISTS_TAC
   `\y:tbnd_fin.
      Cx(product (infinite_places (k:A ring))
           (\v. sqrt(FST(SND((par:(A->real)->complex#real#real) v)) *
                     SND(SND(par v))))) *
      theta_weil_fam_ev (k,(m:A ring)) fam
        (ring_0 (infinite_adele_ring m),y)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MIXED_SCHWARTZ_SHAPE; real_infinite_places;
                complex_infinite_places] THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES; DIFF_EMPTY] THEN
    MATCH_MP_TAC(INST_TYPE [`:A->real`,`:J`] WEIL_ARCH_SCHWARTZ) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_POS_LT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:A->real` o check
       (fun th -> free_in `pi` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`k:A ring`; `m:A ring`; `w:A->real`]
        TBND_PLACES_OVER) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `v:A->real` THEN
      SUBGOAL_THEN
       `(\x:A. norm(theta_weil_emb1 ((k:A ring),(m:A ring)) v x)) =
        (w1:(A->real)->A->real) v /\
        (\x:A. norm(theta_weil_emb2 ((k:A ring),(m:A ring)) v x)) =
        (w2:(A->real)->A->real) v`
       (fun th -> REWRITE_TAC[th]) THENL
       [MAP_EVERY EXPAND_TAC ["w1"; "w2"] THEN REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:A->real` o check
       (fun th -> free_in `pi` (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    MP_TAC(ISPECL
     [`finite_adele_topology (ring_of_integers (m:A ring))`;
      `\y:tbnd_fin. theta_weil_fam_ev ((k:A ring),(m:A ring)) fam
                      (ring_0 (infinite_adele_ring m),y)`;
      `\c:complex.
         Cx(product (infinite_places (k:A ring))
              (\v. sqrt(FST(SND((par:(A->real)->complex#real#real) v)) *
                        SND(SND(par v))))) * c`]
     TBND_SCHWARTZ_BRUHAT_COMPOSE) THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC THETA_WEIL_FAM_SCHWARTZ_BRUHAT THEN
    EXISTS_TAC `par:(A->real)->complex#real#real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:tbnd_adele` THEN DISCH_TAC THEN
  REWRITE_TAC[theta_weil_ev; TBND_FAM_EV_SND] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(p:complex) = a * w ==> p * f = w * a * f`) THEN
  REWRITE_TAC[mixed_space_map; SND; complex_infinite_places;
              real_infinite_places] THEN
  ASM_REWRITE_TAC[IMAGE_CLAUSES; DIFF_EMPTY] THEN SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `par:(A->real)->complex#real#real`;
    `FST(x:tbnd_adele)`; `w1:(A->real)->A->real`; `w2:(A->real)->A->real`;
    `s1:(A->real)->bool`; `s2:(A->real)->bool`] TBND_PAR_EV_SHAPE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    USE_THEN "emb" (MP_TAC o SPEC `v:A->real`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ETA_AX] THEN
    UNDISCH_TAC `(x:tbnd_adele) IN ring_carrier(adele_ring (m:A ring))` THEN
    SIMP_TAC[TBND_ADELE_CARRIER];
    DISCH_THEN(fun th -> SIMP_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed, the interface is put     *)
(* back.                                                                     *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "tbnd_adele";;
remove_type_abbrev "tbnd_fin";;
remove_type_abbrev "tbnd_loc";;
the_interface := thetabounds_saved_interface;;
