(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the concrete *)
(* theta kernel datum of FLT/thetakernel.ml, clauses K1 to K4 of             *)
(* theta_kernel_datum (FLT/thetadatum.ml): the action of the pairs on        *)
(* the space S of families, and the formulas for the unipotent, the torus    *)
(* and the central pairs.                                                    *)
(*                                                                           *)
(* Setting: k and m number fields on one type A, m of degree 2 over k (the   *)
(* inclusion is I), k without real embedding. S = theta_weil_space (k,m),    *)
(* act = theta_weil_act (k,m), ev = theta_weil_ev (k,m), eps =               *)
(* theta_weil_eps (k,m); a vector is a pair (par,fam): par v the parameter   *)
(* of a Gaussian at the infinite place v, fam P a Schwartz-Bruhat function   *)
(* on the completion fibre at the nonzero prime P. A pair is (g,h) with g in *)
(* GL2 of the adeles of k, h an idele of m and det g = Nm h (theta_pairs).   *)
(*                                                                           *)
(* Interface theorems (chi occurs only in the hypothesis):                   *)
(* THETA_WEIL_K1                                                             *)
(*     act p v is in S for a pair p and v in S, and act (p p') v =           *)
(*     act p (act p' v).                                                     *)
(* THETA_WEIL_K2                                                             *)
(*     ev (act ([1 b; 0 1],1) v) x = psi(b * Nm x) * ev v x for an adele b   *)
(*     of k (psi = standard_adelic_character k).                             *)
(* THETA_WEIL_K3                                                             *)
(*     ev (act ([Nm h, 0; 0 1],h) v) x = sqrt(idele_norm m h) * ev v (x h)   *)
(*     for an idele h of m.                                                  *)
(* THETA_WEIL_K4                                                             *)
(*     ev (act (scalar z,j z) v) x = eps z * ev v x for an idele z of k (j   *)
(*     = adele_transport (k,m) I).                                           *)
(* The same in the variables g, h, par, fam and without chi:                 *)
(* TACT_ACT_SPACE, TACT_ACT_MUL, TACT_EV_UNIPOTENT, TACT_EV_TORUS,           *)
(* TACT_EV_SCALAR.                                                           *)
(*                                                                           *)
(* Route. Every clause is the product over the places of a local statement.  *)
(* At a nonzero prime P the components of a pair are a local pair            *)
(* (TPLC_PAIR_COMPONENT of FLT/thetaplaces.ml), and the local                *)
(* statements WEIL_PAIR_MUL, WEIL_REP_MUL, WEIL_PAIR_UNRAMIFIED and          *)
(* WEIL_UNRAMIFIED_CONSTANTS are used at the tuple theta_weil_local (k,m) P  *)
(* (TACT_PAIR_AT: Schwartz property and composition; _UNIPOTENT_AT: rho(n(b) *)
(* ,1) f = psi_P(b N x) f(x); _TORUS_AT: rho(diag(N t,1),t) f = sqrt|N t|    *)
(* f(x t); _SCALAR_AT: rho(z,z) f = eta(z) f; TACT_PAIR_IND_AT: the          *)
(* indicator of the integers is fixed at a good prime by an integral pair;   *)
(* TACT_ETA_UNIT_AT: eta = 1 on the units at a good prime). At an infinite   *)
(* place v the complex matrix of g and the components of h at the two        *)
(* embeddings over v satisfy the hypothesis of WEIL_ARCH_ACT                 *)
(* (TACT_PAIR_COMPONENTS_ARCH, from THETA_WEIL_COMPONENTS_INFINITE), and     *)
(* WEIL_ARCH_FAMILY gives the Gaussian of the transformed parameters         *)
(* (TACT_ARCH_GAUSS_N, _TORUS); a scalar pair fixes the parameters           *)
(* (TACT_ARCH_ACT_SCALAR). K1: positivity and composition at the places      *)
(* (TACT_PAR_ACT_POSITIVE, _MUL), the Schwartz property and composition at   *)
(* the primes (TACT_FAM_ACT_SCHWARTZ, _MUL), and the family stays the        *)
(* indicator at the good primes where it was the indicator, the entries of   *)
(* the matrix are integral and the idele is a unit: all but finitely many    *)
(* (TACT_FAM_ACT_ALMOST_IND, with THETA_WEIL_GOOD_PRIMES and                 *)
(* THETA_WEIL_COMPONENTS_INTEGRAL). K2 to K4: the products over the primes   *)
(* are products over an infinite set, so over the support (iterate); the     *)
(* support of the value of a family at an adele is finite                    *)
(* (TACT_FAM_EV_SUPPORT), the factors split off have finite support by       *)
(* THETA_WEIL_CHARACTER_PRODUCT, THETA_WEIL_IDELE_NORM_PRODUCT and           *)
(* TACT_ETA_SUPPORT, and TACT_CPRODUCT_FACTOR splits the product; the two    *)
(* product formulas then give psi(b * Nm x) and sqrt(idele_norm m h), and    *)
(* the product of the eta(z_P) is eps z by definition.                       *)
(*                                                                           *)
(* The first section has general lemmas: a product over a set with finite    *)
(* support (TACT_CPRODUCT_FACTOR; the other facts on such products are       *)
(* theorems of Multivariate/complex_algebra.ml) and the norm of an adele     *)
(* (the norm of a unit of an algebra is a unit: Library/ring_det.ml).        *)
(*                                                                           *)
(* The main theorems of FLT/thetaplaces.ml and thetainfinite.ml (the         *)
(* datum and the components at the places, the two product formulas) and of  *)
(* weilconst.ml, weilrep.ml, weilvectors.ml, weilarch.ml (the local theory)  *)
(* are used, and the lemma TPLC_PAIR_COMPONENT of thetaplaces.ml.            *)
(* Loading: the seven needs lines                                            *)
(* below in this order; the file sets its numeral priorities and restores    *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetaaction_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weilconst.ml";;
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
type_invention_error := thetaaction_saved_tie;;

let thetaaction_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: products over a set with finite support.                  *)
(* ------------------------------------------------------------------------- *)

let TACT_CPRODUCT_FACTOR = prove
 (`!(f:A->complex) g h s.
        FINITE {x | x IN s /\ ~(g x = Cx(&1))} /\
        FINITE {x | x IN s /\ ~(h x = Cx(&1))} /\
        (!x. x IN s ==> f x = g x * h x)
        ==> cproduct s f = cproduct s g * cproduct s h`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `cproduct s (\x:A. g x * h x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC CPRODUCT_MUL_GEN THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the norm of adeles.                                       *)
(* ------------------------------------------------------------------------- *)

let TACT_IDELIC_NORM_ADELE = prove
 (`!(k:A ring) (l:B ring) h x.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        x IN ring_carrier(adele_ring l)
        ==> idelic_norm (k,l) h x IN ring_carrier(adele_ring k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CONTINUOUS_MAP_IDELIC_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE o
    CONJUNCT1) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The complex place: consequences of WEIL_ARCH_ACT and WEIL_ARCH_FAMILY in  *)
(* the form used below (the parameter as one variable p; s = 1), and the     *)
(* pair (z,(z,z)) of a scalar matrix. TACT_ARCH_ACT_SCALAR is                *)
(* WARC_ACT_SCALAR of FLT/weilarch.ml with a variable for the triple         *)
(* of parameters (proved here from the definition).                          *)
(* ------------------------------------------------------------------------- *)

let TACT_ARCH_ACT_SCALAR = prove
 (`!z (p:complex#real#real).
     ~(z = Cx(&0))
     ==> weil_arch_act (ring_mat2 z (Cx(&0)) (Cx(&0)) z,(z,z)) p = p`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:complex`; `al:real`; `be:real`] THEN DISCH_TAC THEN
  REWRITE_TAC[weil_arch_act; RING_MAT2_COMPONENT; FST; SND; PAIR_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
              COMPLEX_ADD_RID; CNJ_CX; COMPLEX_NORM_0] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN
  SUBGOAL_THEN `Cx(norm(z:complex) pow 2) = z * cnj z` SUBST1_TAC THENL
   [REWRITE_TAC[CX_POW; COMPLEX_MUL_CNJ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(cnj z = Cx(&0)) /\ &0 < norm(z:complex)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CNJ_EQ_0; COMPLEX_NORM_NZ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`~(cnj z = Cx(&0))`; `~(z = Cx(&0))`] THEN
    CONV_TAC COMPLEX_FIELD;
    UNDISCH_TAC `&0 < norm(z:complex)` THEN CONV_TAC REAL_FIELD;
    UNDISCH_TAC `&0 < norm(z:complex)` THEN CONV_TAC REAL_FIELD]);;

let TACT_ARCH_ACT = prove
 (`!(g:complex^2^2) g' t t' (p:complex#real#real).
     ~(FST t = Cx(&0)) /\ ~(SND t = Cx(&0)) /\
     ring_matrix_det complex_ring g = FST t * SND t /\
     ~(FST t' = Cx(&0)) /\ ~(SND t' = Cx(&0)) /\
     ring_matrix_det complex_ring g' = FST t' * SND t' /\
     &0 < FST(SND p) /\ &0 < SND(SND p)
     ==> weil_arch_act (ring_matrix_mul complex_ring g g',
                        (FST t * FST t',SND t * SND t')) p =
         weil_arch_act (g,t) (weil_arch_act (g',t') p) /\
         &0 < FST(SND(weil_arch_act (g,t) p)) /\
         &0 < SND(SND(weil_arch_act (g,t) p))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`g:complex^2^2`; `g':complex^2^2`; `t:complex#complex`;
    `t':complex#complex`; `FST(p:complex#real#real)`;
    `FST(SND(p:complex#real#real))`; `SND(SND(p:complex#real#real))`]
   WEIL_ARCH_ACT) THEN
  REWRITE_TAC[PAIR] THEN CONV_TAC TAUT);;

let TACT_ARCH_GAUSS_N = prove
 (`!b0 (p:complex#real#real) y.
     &0 < FST(SND p) /\ &0 < SND(SND p)
     ==> weil_arch_gauss (&1)
           (weil_arch_act (ring_mat2 (Cx(&1)) b0 (Cx(&0)) (Cx(&1)),
                           (Cx(&1),Cx(&1))) p) y =
         weil_arch_psi (&1) (b0 * FST y * SND y) * weil_arch_gauss (&1) p y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1:real`; `FST(p:complex#real#real)`; `FST(SND(p:complex#real#real))`;
    `SND(SND(p:complex#real#real))`; `b0:complex`; `(Cx(&1),Cx(&1))`]
   WEIL_ARCH_FAMILY) THEN
  ASM_REWRITE_TAC[PAIR; FST; SND; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  REWRITE_TAC[weil_arch_n]);;

let TACT_ARCH_GAUSS_TORUS = prove
 (`!t (p:complex#real#real) y.
     ~(FST t = Cx(&0)) /\ ~(SND t = Cx(&0)) /\
     &0 < FST(SND p) /\ &0 < SND(SND p)
     ==> weil_arch_gauss (&1)
           (weil_arch_act (ring_mat2 (FST t * SND t) (Cx(&0)) (Cx(&0))
                                     (Cx(&1)),t) p) y =
         Cx(norm(FST t) * norm(SND t)) *
         weil_arch_gauss (&1) p (FST y * FST t,SND y * SND t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1:real`; `FST(p:complex#real#real)`; `FST(SND(p:complex#real#real))`;
    `SND(SND(p:complex#real#real))`; `Cx(&0)`; `t:complex#complex`]
   WEIL_ARCH_FAMILY) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[weil_arch_torus] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;
(* ------------------------------------------------------------------------- *)
(* The datum at a nonzero prime P, and the statements of the local theory    *)
(* (WEIL_PAIR_MUL, WEIL_REP_MUL, WEIL_PAIR_UNRAMIFIED,                       *)
(* WEIL_UNRAMIFIED_CONSTANTS) at theta_weil_local (k,m) P. The terms         *)
(* tact_local_tuple, tact_local_level and tact_local_top are the components  *)
(* of that tuple, the level of the character and the topology of the fibre,  *)
(* for the instantiation of the local statements.                            *)
(* ------------------------------------------------------------------------- *)

let tact_local_tuple =
  [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
   `completion_fibre ((k:A ring),m) I P`;
   `completion_fibre_hom ((k:A ring),m) I P`;
   `adic_completion_abs (ring_of_integers (k:A ring)) P`;
   `theta_weil_unif (k:A ring) P`;
   `standard_local_character (k:A ring) P`;
   `theta_weil_measure ((k:A ring),m) P`];;

let tact_local_level =
  `additive_character_level (fraction_ring(adic_completion_ring
    (ring_of_integers (k:A ring)) P), adic_completion_abs
    (ring_of_integers k) P, theta_weil_unif k P)
    (standard_local_character k P)`;;

let tact_local_top =
  `product_topology (prime_fibre ((k:A ring),m) I P)
    (\Q. adic_completion_field_topology (ring_of_integers m) Q)`;;

let TACT_LOCAL_BASICS = prove
 (`!(k:A ring) (m:A ring) P.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
     ==> field(fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
         ring_homomorphism
           (fraction_ring(adic_completion_ring (ring_of_integers k) P),
            completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P) /\
         weil_datum
           (fraction_ring(adic_completion_ring (ring_of_integers k) P),
             completion_fibre (k,m) I P, completion_fibre_hom (k,m) I P,
             adic_completion_abs (ring_of_integers k) P, theta_weil_unif k P,
             standard_local_character k P, theta_weil_measure (k,m) P)
           (additive_character_level (fraction_ring(adic_completion_ring
             (ring_of_integers k) P), adic_completion_abs
             (ring_of_integers k) P, theta_weil_unif k P)
             (standard_local_character k P))
           (product_topology (prime_fibre (k,m) I P)
             (\Q. adic_completion_field_topology (ring_of_integers m) Q)) /\
         weil_selfdual
           (fraction_ring(adic_completion_ring (ring_of_integers k) P),
             completion_fibre (k,m) I P, completion_fibre_hom (k,m) I P,
             adic_completion_abs (ring_of_integers k) P, theta_weil_unif k P,
             standard_local_character k P, theta_weil_measure (k,m) P)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[theta_weil_local] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_datum]) THEN SIMP_TAC[]);;

let TACT_PAIR_AT = prove
 (`!(k:A ring) (m:A ring) P f g g' t t'.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     weil_schwartz (theta_weil_local (k,m) P) f /\
     g IN group_carrier(general_linear_group(fraction_ring(adic_completion_ring
       (ring_of_integers k) P))) /\
     g' IN
       group_carrier(general_linear_group(fraction_ring(adic_completion_ring
       (ring_of_integers k) P))) /\
     ring_unit (completion_fibre (k,m) I P) t /\
     ring_unit (completion_fibre (k,m) I P) t' /\
     ring_matrix_det (fraction_ring(adic_completion_ring
       (ring_of_integers k) P)) g =
     algebra_norm (fraction_ring(adic_completion_ring (ring_of_integers k) P),
       completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P) t /\
     ring_matrix_det (fraction_ring(adic_completion_ring
       (ring_of_integers k) P)) g' =
     algebra_norm (fraction_ring(adic_completion_ring (ring_of_integers k) P),
       completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P) t'
     ==> weil_schwartz (theta_weil_local (k,m) P)
           (weil_pair (theta_weil_local (k,m) P) (g,t) f) /\
         weil_pair (theta_weil_local (k,m) P)
           (ring_matrix_mul (fraction_ring(adic_completion_ring
             (ring_of_integers k) P)) g g',
            ring_mul (completion_fibre (k,m) I P) t t') f =
         weil_pair (theta_weil_local (k,m) P) (g,t)
           (weil_pair (theta_weil_local (k,m) P) (g',t') f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_local] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TACT_LOCAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   (tact_local_tuple @
    [tact_local_level; tact_local_top;
     `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
       `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
     `g:((num->A->bool)#(num->A->bool)->bool)^2^2`;
       `g':((num->A->bool)#(num->A->bool)->bool)^2^2`;
     `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
       `t':(A->bool)->(num->A->bool)#(num->A->bool)->bool`])
   WEIL_PAIR_MUL) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let TACT_PAIR_UNIPOTENT_AT = prove
 (`!(k:A ring) (m:A ring) P f b.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     weil_schwartz (theta_weil_local (k,m) P) f /\
     b IN ring_carrier(fraction_ring(adic_completion_ring
       (ring_of_integers k) P))
     ==> weil_pair (theta_weil_local (k,m) P)
           (ring_mat2 (ring_1(fraction_ring(adic_completion_ring
             (ring_of_integers k) P))) b
                      (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)))
                      (ring_1(fraction_ring(adic_completion_ring
                        (ring_of_integers k) P))),
            ring_1(completion_fibre (k,m) I P)) f =
         (\x. standard_local_character k P
                (ring_mul (fraction_ring(adic_completion_ring
                  (ring_of_integers k) P)) b
                   (algebra_norm (fraction_ring(adic_completion_ring
                     (ring_of_integers k) P),
                     completion_fibre (k,m) I P)
                     (completion_fibre_hom (k,m) I P) x)) *
              f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_local] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TACT_LOCAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   (tact_local_tuple @
    [tact_local_level; tact_local_top;
     `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
       `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
     `ring_mat2 (ring_1(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) P))) b
                (ring_0(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))
                (ring_1(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))`;
     `ring_mat2 (ring_1(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) P))) b
                (ring_0(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))
                (ring_1(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))`;
     `ring_1(completion_fibre ((k:A ring),m) I P)`;
       `ring_1(completion_fibre ((k:A ring),m) I P)`])
   WEIL_PAIR_MUL) THEN
  MP_TAC(ISPECL
   (tact_local_tuple @
    [tact_local_level; tact_local_top;
     `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
       `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
     `ring_mat2 (ring_1(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) P))) b
                (ring_0(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))
                (ring_1(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))`;
     `ring_mat2 (ring_1(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) P))) b
                (ring_0(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))
                (ring_1(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))`])
   WEIL_REP_MUL) THEN
  ASM_SIMP_TAC[IN_SPECIAL_LINEAR_GROUP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
               RING_MATRIX_DET_MAT2; ALGEBRA_NORM_1; RING_UNIT_1; RING_0;
               RING_1; RING_MUL_LID; RING_MUL_RZERO; RING_SUB_RZERO] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FUN_EQ_THM; weil_n]);;

let TACT_PAIR_TORUS_AT = prove
 (`!(k:A ring) (m:A ring) P f t.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     weil_schwartz (theta_weil_local (k,m) P) f /\
     ring_unit (completion_fibre (k,m) I P) t
     ==> weil_pair (theta_weil_local (k,m) P)
           (ring_mat2 (algebra_norm (fraction_ring(adic_completion_ring
             (ring_of_integers k) P), completion_fibre (k,m) I P)
             (completion_fibre_hom (k,m) I P) t)
                      (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)))
                      (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)))
                      (ring_1(fraction_ring(adic_completion_ring
                        (ring_of_integers k) P))),t) f =
         (\x. if x IN ring_carrier(completion_fibre (k,m) I P)
              then Cx(sqrt(adic_completion_abs (ring_of_integers k) P
                             (algebra_norm (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P),
                               completion_fibre (k,m) I P)
                               (completion_fibre_hom (k,m) I P) t))) *
                   f(ring_mul (completion_fibre (k,m) I P) x t)
              else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_local] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TACT_LOCAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`completion_fibre_hom ((k:A ring),m) I P`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `completion_fibre ((k:A ring),m) I P`;
      `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
   ALGEBRA_NORM_UNIT_IMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   (tact_local_tuple @
    [tact_local_level; tact_local_top;
     `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
       `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `ring_mat2 (algebra_norm (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) P),
        completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P)
        (t:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
                (ring_0(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))
                (ring_0(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))
                (ring_1(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))`;
      `ring_mat2 (algebra_norm (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) P),
        completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P)
        (t:(A->bool)->(num->A->bool)#(num->A->bool)->bool))
                (ring_0(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))
                (ring_0(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))
                (ring_1(fraction_ring(adic_completion_ring
                  (ring_of_integers (k:A ring)) P)))`;
     `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
       `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`])
   WEIL_PAIR_MUL) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MATRIX_DET_MAT2;
               ALGEBRA_TRACE_NORM_IN_CARRIER; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FUN_EQ_THM; weil_torus]);;

let TACT_PAIR_SCALAR_AT = prove
 (`!(k:A ring) (m:A ring) P f z.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     weil_schwartz (theta_weil_local (k,m) P) f /\
     z IN ring_carrier(fraction_ring(adic_completion_ring
       (ring_of_integers k) P)) /\
     ~(z = ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
     ==> weil_pair (theta_weil_local (k,m) P)
           (ring_matrix_scalar (fraction_ring(adic_completion_ring
             (ring_of_integers k) P)) z,
            completion_fibre_hom (k,m) I P z) f =
         (\x. weil_eta (theta_weil_local (k,m) P) z * f x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_local] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TACT_LOCAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   (tact_local_tuple @
    [tact_local_level; tact_local_top;
     `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
       `f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
     `ring_matrix_1 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) P)):
     ((num->A->bool)#(num->A->bool)->bool)^2^2`;
     `ring_matrix_1 (fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) P)):
     ((num->A->bool)#(num->A->bool)->bool)^2^2`;
     `ring_1(completion_fibre ((k:A ring),m) I P)`;
       `ring_1(completion_fibre ((k:A ring),m) I P)`])
   WEIL_PAIR_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_MATRIX_1;
                 RING_MATRIX_DET_1; RING_UNIT_1; ALGEBRA_NORM_1];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:(num->A->bool)#(num->A->bool)->bool` o
    el 4 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]);;

let TACT_PAIR_IND_AT = prove
 (`!(k:A ring) (m:A ring) P g t.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     P IN theta_weil_good (k,m) /\
     g IN group_carrier(general_linear_group(fraction_ring(adic_completion_ring
       (ring_of_integers k) P))) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==>
       adic_completion_abs (ring_of_integers k) P ((g)$i$j) <= &1) /\
     t IN theta_weil_units (k,m) P /\
     ring_matrix_det (fraction_ring(adic_completion_ring
       (ring_of_integers k) P)) g =
     algebra_norm (fraction_ring(adic_completion_ring (ring_of_integers k) P),
       completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P) t
     ==> weil_pair (theta_weil_local (k,m) P) (g,t) (theta_weil_ind (k,m) P) =
       theta_weil_ind (k,m) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TACT_LOCAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `t IN theta_weil_units ((k:A ring),m) P` THEN
  REWRITE_TAC[theta_weil_units; theta_weil_ind; IN_ELIM_THM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[theta_weil_local]) THEN
  REWRITE_TAC[theta_weil_local] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   (tact_local_tuple @
    [tact_local_top;
     `g:((num->A->bool)#(num->A->bool)->bool)^2^2`;
       `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`])
   WEIL_PAIR_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[]);;

let TACT_ETA_UNIT_AT = prove
 (`!(k:A ring) (m:A ring) P a.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     P IN theta_weil_good (k,m) /\
     a IN ring_carrier(fraction_ring(adic_completion_ring
       (ring_of_integers k) P)) /\
     adic_completion_abs (ring_of_integers k) P a = &1
     ==> weil_eta (theta_weil_local (k,m) P) a = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TACT_LOCAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[theta_weil_local]) THEN
  REWRITE_TAC[theta_weil_local] THEN
  MP_TAC(ISPECL (tact_local_tuple @ [tact_local_top])
    WEIL_UNRAMIFIED_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:(num->A->bool)#(num->A->bool)->bool` o
    CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The components of a pair at a place, and of a product of two pairs at a   *)
(* prime and at a place (the components of a pair at a prime:                *)
(* TPLC_PAIR_COMPONENT of FLT/thetaplaces.ml).                               *)
(* ------------------------------------------------------------------------- *)

let TACT_PAIR_COMPONENTS_ARCH = prove
 (`!(k:A ring) (m:A ring) v g h.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     v IN infinite_places k /\ (g,h) IN theta_pairs (k,m)
     ==> ~(FST h (theta_weil_emb1 (k,m) v) = Cx(&0)) /\
         ~(FST h (theta_weil_emb2 (k,m) v) = Cx(&0)) /\
         ring_matrix_det complex_ring
           (ring_matrix_map (\a. FST a (infinite_place_embedding k v)) g) =
         FST h (theta_weil_emb1 (k,m) v) * FST h (theta_weil_emb2 (k,m) v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_THEN
   `idelic_norm ((k:A ring),m) I h =
    ring_matrix_det (adele_ring k)
      (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
   (SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

let TACT_PAIR_MUL_COMPONENTS = prove
 (`!(k:A ring) (m:A ring) P g h g' h'.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     (g,h) IN theta_pairs (k,m) /\ (g',h') IN theta_pairs (k,m)
     ==> ring_matrix_map (\a. SND a P) (ring_matrix_mul (adele_ring k) g g') =
         ring_matrix_mul (fraction_ring(adic_completion_ring
           (ring_of_integers k) P))
           (ring_matrix_map (\a. SND a P) g) (ring_matrix_map (\a. SND a P) g')
             /\
         semilocal_idele (k,m) I P (ring_mul (adele_ring m) h h') =
         ring_mul (completion_fibre (k,m) I P) (semilocal_idele (k,m) I P h)
           (semilocal_idele (k,m) I P h')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `h':((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      (el 3 (CONJUNCTS th))) THEN
    MP_TAC(SPECL [`g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `g':(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      (el 1 (CONJUNCTS th)))) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let TACT_PAIR_MUL_COMPONENTS_ARCH = prove
 (`!(k:A ring) (m:A ring) v g h g' h'.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     v IN infinite_places k /\ (g,h) IN theta_pairs (k,m) /\
       (g',h') IN theta_pairs (k,m)
     ==> ring_matrix_map (\a. FST a (infinite_place_embedding k v))
       (ring_matrix_mul (adele_ring k) g g') =
         ring_matrix_mul complex_ring
           (ring_matrix_map (\a. FST a (infinite_place_embedding k v)) g)
           (ring_matrix_map (\a. FST a (infinite_place_embedding k v)) g') /\
         FST(ring_mul (adele_ring m) h h') (theta_weil_emb1 (k,m) v) =
         FST h (theta_weil_emb1 (k,m) v) * FST h' (theta_weil_emb1 (k,m) v) /\
         FST(ring_mul (adele_ring m) h h') (theta_weil_emb2 (k,m) v) =
         FST h (theta_weil_emb2 (k,m) v) * FST h' (theta_weil_emb2 (k,m) v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `h':((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
      (el 9 (CONJUNCTS th))) THEN
    MP_TAC(SPECL [`g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `g':(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
      (el 7 (CONJUNCTS th)))) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Clause K1 at the infinite places: the parameters stay positive, and the   *)
(* action of a product is the composition.                                   *)
(* ------------------------------------------------------------------------- *)

let TACT_PAR_ACT_POSITIVE = prove
 (`!(k:A ring) (m:A ring) g h (par:(A->real)->complex#real#real) v.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     (g,h) IN theta_pairs (k,m) /\ v IN infinite_places k /\
     &0 < FST(SND(par v)) /\ &0 < SND(SND(par v))
     ==> &0 < FST(SND(theta_weil_par_act (k,m) (g,h) par v)) /\
         &0 < SND(SND(theta_weil_par_act (k,m) (g,h) par v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[theta_weil_par_act] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`;
                `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TACT_PAIR_COMPONENTS_ARCH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_matrix_map (\a. FST a (infinite_place_embedding (k:A ring) v))
     (g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `ring_matrix_map (\a. FST a (infinite_place_embedding (k:A ring) v))
      (g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `(FST(h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (theta_weil_emb1 ((k:A ring),m) v),
      FST h (theta_weil_emb2 ((k:A ring),m) v))`;
    `(FST(h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (theta_weil_emb1 ((k:A ring),m) v),
      FST h (theta_weil_emb2 ((k:A ring),m) v))`;
    `(par:(A->real)->complex#real#real) v`]
   TACT_ARCH_ACT) THEN
  ASM_REWRITE_TAC[FST; SND] THEN SIMP_TAC[]);;

let TACT_PAR_ACT_MUL = prove
 (`!(k:A ring) (m:A ring) g h g' h' (par:(A->real)->complex#real#real).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     (g,h) IN theta_pairs (k,m) /\ (g',h') IN theta_pairs (k,m) /\
     (!v. v IN infinite_places k
          ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v)))
     ==> theta_weil_par_act (k,m)
           (ring_matrix_mul (adele_ring k) g g',ring_mul (adele_ring m) h h')
             par =
         theta_weil_par_act (k,m) (g,h)
           (theta_weil_par_act (k,m) (g',h') par)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `v:A->real` THEN REWRITE_TAC[theta_weil_par_act] THEN
  ASM_CASES_TAC `(v:A->real) IN infinite_places k` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`;
                `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TACT_PAIR_COMPONENTS_ARCH) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`;
                `g':(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h':((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TACT_PAIR_COMPONENTS_ARCH) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`;
                `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                `g':(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h':((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TACT_PAIR_MUL_COMPONENTS_ARCH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_matrix_map (\a. FST a (infinite_place_embedding (k:A ring) v))
     (g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `ring_matrix_map (\a. FST a (infinite_place_embedding (k:A ring) v))
      (g':(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `(FST(h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (theta_weil_emb1 ((k:A ring),m) v),
      FST h (theta_weil_emb2 ((k:A ring),m) v))`;
    `(FST(h':((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (theta_weil_emb1 ((k:A ring),m) v),
      FST h' (theta_weil_emb2 ((k:A ring),m) v))`;
    `(par:(A->real)->complex#real#real) v`]
   TACT_ARCH_ACT) THEN
  ASM_SIMP_TAC[FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* Clause K1 at the primes: the Schwartz property, the indicator at almost   *)
(* all primes, and the action of a product.                                  *)
(* ------------------------------------------------------------------------- *)

let TACT_FAM_ACT_AT = prove
 (`!(k:A ring) (m:A ring) g h (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P.
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
     ==> theta_weil_fam_act (k,m) (g,h) fam P =
         weil_pair (theta_weil_local (k,m) P)
           (ring_matrix_map (\a. SND a P) g,semilocal_idele (k,m) I P h) (fam
             P)`,
  SIMP_TAC[theta_weil_fam_act; theta_weil_act_at]);;

let TACT_FAM_ACT_SCHWARTZ = prove
 (`!(k:A ring) (m:A ring) g h (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     (g,h) IN theta_pairs (k,m) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> weil_schwartz (theta_weil_local (k,m) P) (fam P)) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
     ==> weil_schwartz (theta_weil_local (k,m) P)
           (theta_weil_fam_act (k,m) (g,h) fam P)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TACT_FAM_ACT_AT] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TPLC_PAIR_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `(fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P`;
    `ring_matrix_map (\a. SND a P) (g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `ring_matrix_map (\a. SND a P) (g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `semilocal_idele ((k:A ring),m) I P (h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `semilocal_idele ((k:A ring),m) I P (h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   TACT_PAIR_AT) THEN
  ASM_SIMP_TAC[]);;

let TACT_FAM_ACT_IND_AT = prove
 (`!(k:A ring) (m:A ring) g h (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     (g,h) IN theta_pairs (k,m) /\ P IN theta_weil_good (k,m) /\
     fam P = theta_weil_ind (k,m) P /\
     semilocal_idele (k,m) I P h IN theta_weil_units (k,m) P /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==>
       adic_completion_abs (ring_of_integers k) P ((ring_matrix_map
       (\a. SND a P) g)$i$j) <= &1)
     ==> theta_weil_fam_act (k,m) (g,h) fam P = theta_weil_ind (k,m) P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[TACT_FAM_ACT_AT] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TPLC_PAIR_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TACT_PAIR_IND_AT THEN ASM_REWRITE_TAC[]);;

let TACT_FAM_ACT_ALMOST_IND = prove
 (`!(k:A ring) (m:A ring) g h (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     (g,h) IN theta_pairs (k,m) /\
     FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(fam P = theta_weil_ind (k,m) P)}
     ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                     ~(theta_weil_fam_act (k,m) (g,h) fam P =
                       theta_weil_ind (k,m) P)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_unit (adele_ring (m:A ring)) (h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2,
       h:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
      theta_pairs (k,m)` THEN
    SIMP_TAC[theta_pairs; IN_ELIM_PAIR_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_COMPONENTS_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
      (el 1 (CONJUNCTS th))) THEN
    MP_TAC(SPEC `g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
      (el 4 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~((fam:(A->bool)->
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P =
           theta_weil_ind (k,m) P)} UNION
    {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(P IN theta_weil_good (k,m))} UNION
    {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(semilocal_idele (k,m) I P (h:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
           theta_weil_units (k,m) P)} UNION
    {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==>
           adic_completion_abs (ring_of_integers k) P ((ring_matrix_map
           (\a. SND a P) (g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))$i$j) <=
           &1)}` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `g:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`; `P:A->bool`]
   TACT_FAM_ACT_IND_AT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let TACT_FAM_ACT_MUL = prove
 (`!(k:A ring) (m:A ring) g h g' h' (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     (g,h) IN theta_pairs (k,m) /\ (g',h') IN theta_pairs (k,m) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> weil_schwartz (theta_weil_local (k,m) P) (fam P))
     ==> theta_weil_fam_act (k,m)
           (ring_matrix_mul (adele_ring k) g g',ring_mul (adele_ring m) h h')
             fam =
         theta_weil_fam_act (k,m) (g,h)
           (theta_weil_fam_act (k,m) (g',h') fam)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})`
  THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl));
    ASM_REWRITE_TAC[theta_weil_fam_act]] THEN
  ASM_SIMP_TAC[TACT_FAM_ACT_AT] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TPLC_PAIR_COMPONENT) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                `g':(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h':((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TPLC_PAIR_COMPONENT) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
                `g:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
                `g':(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
                `h':((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TACT_PAIR_MUL_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `(fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P`;
    `ring_matrix_map (\a. SND a P) (g:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `ring_matrix_map (\a. SND a P) (g':(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`;
    `semilocal_idele ((k:A ring),m) I P (h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `semilocal_idele ((k:A ring),m) I P (h':((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   TACT_PAIR_AT) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Clause K1.                                                                *)
(* ------------------------------------------------------------------------- *)

let TACT_ACT_SPACE = prove
 (`!(k:A ring) (m:A ring) g h par fam.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     (g,h) IN theta_pairs (k,m) /\ (par,fam) IN theta_weil_space (k,m)
     ==> theta_weil_act (k,m) (g,h) (par,fam) IN theta_weil_space (k,m)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[theta_weil_act; theta_weil_space; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC TACT_PAR_ACT_POSITIVE THEN ASM_SIMP_TAC[];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC TACT_FAM_ACT_SCHWARTZ THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TACT_FAM_ACT_ALMOST_IND THEN ASM_REWRITE_TAC[]]);;

let TACT_ACT_MUL = prove
 (`!(k:A ring) (m:A ring) g h g' h' par fam.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     (g,h) IN theta_pairs (k,m) /\ (g',h') IN theta_pairs (k,m) /\
       (par,fam) IN theta_weil_space (k,m)
     ==> theta_weil_act (k,m) (theta_pair_mul (k,m) (g,h) (g',h')) (par,fam) =
         theta_weil_act (k,m) (g,h) (theta_weil_act (k,m) (g',h') (par,fam))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[theta_weil_act; theta_pair_mul; theta_weil_space;
              IN_ELIM_PAIR_THM; PAIR_EQ] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC TACT_PAR_ACT_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TACT_FAM_ACT_MUL THEN ASM_REWRITE_TAC[]]);;

let THETA_WEIL_K1 = prove
 (`!(k:A ring) (m:A ring) chi.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
       finite_order_hecke_character m chi
     ==> (!p v. p IN theta_pairs (k,m) /\ v IN theta_weil_space (k,m)
                ==> theta_weil_act (k,m) p v IN theta_weil_space (k,m)) /\
         (!p p' v.
             p IN theta_pairs (k,m) /\ p' IN theta_pairs (k,m) /\
             v IN theta_weil_space (k,m)
             ==> theta_weil_act (k,m) (theta_pair_mul (k,m) p p') v =
                 theta_weil_act (k,m) p (theta_weil_act (k,m) p' v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`p:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
       (((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
      `v:((A->real)->complex#real#real) # ((A->bool)->
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `FST(p:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
        (((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
      `SND(p:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
        (((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
      `FST(v:((A->real)->complex#real#real) # ((A->bool)->
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`;
      `SND(v:((A->real)->complex#real#real) # ((A->bool)->
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`]
     TACT_ACT_SPACE) THEN
    ASM_REWRITE_TAC[PAIR];
    MAP_EVERY X_GEN_TAC
     [`p:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
       (((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
      `p':(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
        (((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
      `v:((A->real)->complex#real#real) # ((A->bool)->
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`;
      `FST(p:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
        (((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
      `SND(p:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
        (((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
      `FST(p':(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
        (((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
      `SND(p':(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 #
        (((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`;
      `FST(v:((A->real)->complex#real#real) # ((A->bool)->
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`;
      `SND(v:((A->real)->complex#real#real) # ((A->bool)->
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`]
     TACT_ACT_MUL) THEN
    ASM_REWRITE_TAC[PAIR]]);;
(* ------------------------------------------------------------------------- *)
(* The value of a family at an adele: the support of the product is finite.  *)
(* ------------------------------------------------------------------------- *)

let TACT_FAM_EV_SUPPORT = prove
 (`!(k:A ring) (m:A ring) (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(fam P = theta_weil_ind (k,m) P)} /\
     x IN ring_carrier(adele_ring m)
     ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                     ~(fam P (semilocal_idele (k,m) I P x) = Cx(&1))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_COMPONENTS_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~((fam:(A->bool)->
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P =
           theta_weil_ind (k,m) P)} UNION
    {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(semilocal_idele (k,m) I P (x:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
           weil_ball (theta_weil_local (k,m) P) (&0))}` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC
   `(fam:(A->bool)-> ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
     P = theta_weil_ind ((k:A ring),m) P` THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[theta_weil_ind] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    SIMP_TAC[]]);;

let TACT_ETA_SUPPORT = prove
 (`!(k:A ring) (m:A ring) z.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     ring_unit (adele_ring k) z
     ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                     ~(weil_eta (theta_weil_local (k,m) P) (SND z P) =
                       Cx(&1))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_COMPONENTS_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(P IN theta_weil_good (k,m))} UNION
    {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(adic_completion_abs (ring_of_integers k) P
           (SND(z:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) P) = &1)}` THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o el 6 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `SND(z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (P:A->bool)`]
   TACT_ETA_UNIT_AT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Clause K2: the pair ([1 b; 0 1],1).                                       *)
(* ------------------------------------------------------------------------- *)

let TACT_PAR_EV_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) b (par:(A->real)->complex#real#real) x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     b IN ring_carrier(adele_ring k) /\ x IN ring_carrier(adele_ring m) /\
     (!v. v IN infinite_places k
          ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v)))
     ==> theta_weil_par_ev (k,m)
           (theta_weil_par_act (k,m)
              (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                (ring_1(adele_ring k)),
               ring_1(adele_ring m)) par) (FST x) =
         cproduct (infinite_places k)
           (\v. weil_arch_psi (&1)
                  (FST(ring_mul (adele_ring k) b (idelic_norm (k,m) I x))
                      (infinite_place_embedding k v))) *
         theta_weil_par_ev (k,m) par (FST x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `idelic_norm ((k:A ring),m) I x IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TACT_IDELIC_NORM_ADELE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[theta_weil_par_ev] THEN
  MATCH_MP_TAC TACT_CPRODUCT_FACTOR THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[theta_weil_par_act; RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`FST(b:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (infinite_place_embedding (k:A ring) v)`;
    `(par:(A->real)->complex#real#real) v`;
    `(FST(x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (theta_weil_emb1 ((k:A ring),m) v),
      FST x (theta_weil_emb2 ((k:A ring),m) v))`]
   TACT_ARCH_GAUSS_N) THEN
  ASM_SIMP_TAC[FST; SND]);;

let TACT_FAM_EV_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) b (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     b IN ring_carrier(adele_ring k) /\ x IN ring_carrier(adele_ring m) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> weil_schwartz (theta_weil_local (k,m) P) (fam P)) /\
     FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(fam P = theta_weil_ind (k,m) P)}
     ==> theta_weil_fam_ev (k,m)
           (theta_weil_fam_act (k,m)
              (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                (ring_1(adele_ring k)),
               ring_1(adele_ring m)) fam) x =
         cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}
           (\P. standard_local_character k P
                  (SND(ring_mul (adele_ring k) b (idelic_norm (k,m) I x)) P)) *
         theta_weil_fam_ev (k,m) fam x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `idelic_norm ((k:A ring),m) I x IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TACT_IDELIC_NORM_ADELE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`;
    `ring_mul (adele_ring (k:A ring)) b (idelic_norm (k,m) I
      (x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`]
   THETA_WEIL_CHARACTER_PRODUCT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `fam:(A->bool)->
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_FAM_EV_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[theta_weil_fam_ev] THEN
  MATCH_MP_TAC TACT_CPRODUCT_FACTOR THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TACT_FAM_ACT_AT; RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `(fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P`;
    `SND(b:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (P:A->bool)`]
   TACT_PAIR_UNIPOTENT_AT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let TACT_EV_UNIPOTENT = prove
 (`!(k:A ring) (m:A ring) b par fam x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     b IN ring_carrier(adele_ring k) /\ (par,fam) IN theta_weil_space (k,m) /\
       x IN ring_carrier(adele_ring m)
     ==> theta_weil_ev (k,m)
           (theta_weil_act (k,m)
              (ring_mat2 (ring_1(adele_ring k)) b (ring_0(adele_ring k))
                (ring_1(adele_ring k)),
               ring_1(adele_ring m)) (par,fam)) x =
         standard_adelic_character k
           (ring_mul (adele_ring k) b (idelic_norm (k,m) I x)) *
         theta_weil_ev (k,m) (par,fam) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[theta_weil_act; theta_weil_ev] THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `b:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `par:(A->real)->complex#real#real`; `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_PAR_EV_UNIPOTENT) THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `b:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_FAM_EV_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `idelic_norm ((k:A ring),m) I x IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TACT_IDELIC_NORM_ADELE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`;
    `ring_mul (adele_ring (k:A ring)) b (idelic_norm (k,m) I
      (x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)))`]
   THETA_WEIL_CHARACTER_PRODUCT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

let THETA_WEIL_K2 = prove
 (`!(k:A ring) (m:A ring) chi.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
       finite_order_hecke_character m chi
     ==> (!b v x.
            b IN ring_carrier(adele_ring k) /\ v IN theta_weil_space (k,m) /\
            x IN ring_carrier(adele_ring m)
            ==> theta_weil_ev (k,m)
                  (theta_weil_act (k,m)
                     (ring_mat2 (ring_1(adele_ring k)) b
                                (ring_0(adele_ring k))
                                (ring_1(adele_ring k)),
                      ring_1(adele_ring m)) v) x =
                standard_adelic_character k
                  (ring_mul (adele_ring k) b (idelic_norm (k,m) I x)) *
                theta_weil_ev (k,m) v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`b:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`;
    `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `b:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `FST(v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`;
    `SND(v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`;
    `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_EV_UNIPOTENT) THEN
  ASM_REWRITE_TAC[PAIR]);;

(* ------------------------------------------------------------------------- *)
(* Clause K3: the pair ([Nm h, 0; 0 1],h).                                   *)
(* ------------------------------------------------------------------------- *)

let TACT_PAR_EV_TORUS = prove
 (`!(k:A ring) (m:A ring) h (par:(A->real)->complex#real#real) x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     ring_unit (adele_ring m) h /\ x IN ring_carrier(adele_ring m) /\
     (!v. v IN infinite_places k
          ==> &0 < FST(SND(par v)) /\ &0 < SND(SND(par v)))
     ==> theta_weil_par_ev (k,m)
           (theta_weil_par_act (k,m)
              (ring_mat2 (idelic_norm (k,m) I h) (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring k)),h) par)
                           (FST x) =
         Cx(product (infinite_places k)
              (\v. norm(FST h (theta_weil_emb1 (k,m) v)) *
                   norm(FST h (theta_weil_emb2 (k,m) v)))) *
         theta_weil_par_ev (k,m) par (FST(ring_mul (adele_ring m) x h))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[theta_weil_par_ev; CX_PRODUCT_GEN] THEN
  MATCH_MP_TAC TACT_CPRODUCT_FACTOR THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[theta_weil_par_act; RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`(FST(h:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
     (theta_weil_emb1 ((k:A ring),m) v),
      FST h (theta_weil_emb2 ((k:A ring),m) v))`;
    `(par:(A->real)->complex#real#real) v`;
    `(FST(x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
      (theta_weil_emb1 ((k:A ring),m) v),
      FST x (theta_weil_emb2 ((k:A ring),m) v))`]
   TACT_ARCH_GAUSS_TORUS) THEN
  ASM_SIMP_TAC[FST; SND]);;

let TACT_FAM_EV_TORUS = prove
 (`!(k:A ring) (m:A ring) h (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     ring_unit (adele_ring m) h /\ x IN ring_carrier(adele_ring m) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> weil_schwartz (theta_weil_local (k,m) P) (fam P)) /\
     FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(fam P = theta_weil_ind (k,m) P)}
     ==> theta_weil_fam_ev (k,m)
           (theta_weil_fam_act (k,m)
              (ring_mat2 (idelic_norm (k,m) I h) (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring k)),h) fam)
                           x =
         Cx(product {P | prime_ideal (ring_of_integers k) P /\
           ~(P = {ring_0 k})}
              (\P. sqrt(adic_completion_abs (ring_of_integers k) P
                          (algebra_norm (fraction_ring(adic_completion_ring
                            (ring_of_integers k) P),
                            completion_fibre (k,m) I P)
                            (completion_fibre_hom (k,m) I P)
                             (semilocal_idele (k,m) I P h))))) *
         theta_weil_fam_ev (k,m) fam (ring_mul (adele_ring m) x h)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_mul (adele_ring (m:A ring)) x (h:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
     ring_carrier(adele_ring m)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `h:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    THETA_WEIL_IDELE_NORM_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `fam:(A->bool)->
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `ring_mul (adele_ring (m:A ring)) x (h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   TACT_FAM_EV_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[theta_weil_fam_ev; CX_PRODUCT_GEN] THEN
  MATCH_MP_TAC TACT_CPRODUCT_FACTOR THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC; CX_INJ; SQRT_EQ_1] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TACT_FAM_ACT_AT; RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `(fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P`;
    `semilocal_idele ((k:A ring),m) I P (h:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   TACT_PAIR_TORUS_AT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let TACT_EV_TORUS = prove
 (`!(k:A ring) (m:A ring) h par fam x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     ring_unit (adele_ring m) h /\ (par,fam) IN theta_weil_space (k,m) /\
       x IN ring_carrier(adele_ring m)
     ==> theta_weil_ev (k,m)
           (theta_weil_act (k,m)
              (ring_mat2 (idelic_norm (k,m) I h) (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring k)),h)
                           (par,fam)) x =
         Cx(sqrt(idele_norm m h)) *
         theta_weil_ev (k,m) (par,fam) (ring_mul (adele_ring m) x h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[theta_weil_act; theta_weil_ev] THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `h:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `par:(A->real)->complex#real#real`; `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_PAR_EV_TORUS) THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `h:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_FAM_EV_TORUS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `h:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    THETA_WEIL_IDELE_NORM_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[CX_MUL; COMPLEX_MUL_AC]);;

let THETA_WEIL_K3 = prove
 (`!(k:A ring) (m:A ring) chi.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
       finite_order_hecke_character m chi
     ==> (!h v x.
            ring_unit (adele_ring m) h /\ v IN theta_weil_space (k,m) /\
            x IN ring_carrier(adele_ring m)
            ==> theta_weil_ev (k,m)
                  (theta_weil_act (k,m)
                     (ring_mat2 (idelic_norm (k,m) I h)
                                (ring_0(adele_ring k))
                                (ring_0(adele_ring k))
                                (ring_1(adele_ring k)),
                      h) v) x =
                Cx(sqrt(idele_norm m h)) *
                theta_weil_ev (k,m) v (ring_mul (adele_ring m) x h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`h:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`;
    `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `h:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `FST(v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`;
    `SND(v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`;
    `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_EV_TORUS) THEN
  ASM_REWRITE_TAC[PAIR]);;

(* ------------------------------------------------------------------------- *)
(* Clause K4: the pair (scalar z,j z).                                       *)
(* ------------------------------------------------------------------------- *)

let TACT_PAR_ACT_SCALAR = prove
 (`!(k:A ring) (m:A ring) z (par:(A->real)->complex#real#real).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     ring_unit (adele_ring k) z
     ==> theta_weil_par_act (k,m)
           (ring_matrix_scalar (adele_ring k) z,adele_transport (k,m) I z) par
             =
         par`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `v:A->real` THEN REWRITE_TAC[theta_weil_par_act] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    THETA_WEIL_COMPONENTS_INFINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
     ring_carrier(adele_ring k) /\
    ~(FST z (infinite_place_embedding k v) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit (adele_ring (k:A ring)) (z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
    REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` STRIP_ASSUME_TAC))
       THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
     `\a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool). FST a
       (infinite_place_embedding (k:A ring) v)`) THEN
    ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[TACT_ARCH_ACT_SCALAR]);;

let TACT_FAM_EV_SCALAR = prove
 (`!(k:A ring) (m:A ring) z (fam:(A->bool)->
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\
     ring_unit (adele_ring k) z /\ x IN ring_carrier(adele_ring m) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> weil_schwartz (theta_weil_local (k,m) P) (fam P)) /\
     FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 ~(fam P = theta_weil_ind (k,m) P)}
     ==> theta_weil_fam_ev (k,m)
           (theta_weil_fam_act (k,m)
              (ring_matrix_scalar (adele_ring k) z,adele_transport (k,m) I z)
              fam) x =
         theta_weil_eps (k,m) z * theta_weil_fam_ev (k,m) fam x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `z:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
    TACT_ETA_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `fam:(A->bool)->
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_FAM_EV_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[theta_weil_fam_ev; theta_weil_eps] THEN
  MATCH_MP_TAC TACT_CPRODUCT_FACTOR THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TACT_FAM_ACT_AT; RING_MATRIX_SCALAR_EQ_MAT2;
               RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_COMPONENTS_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM RING_MATRIX_SCALAR_EQ_MAT2] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `(fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P`;
    `SND(z:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (P:A->bool)`]
   TACT_PAIR_SCALAR_AT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let TACT_EV_SCALAR = prove
 (`!(k:A ring) (m:A ring) z par fam x.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     ring_unit (adele_ring k) z /\ (par,fam) IN theta_weil_space (k,m) /\
       x IN ring_carrier(adele_ring m)
     ==> theta_weil_ev (k,m)
           (theta_weil_act (k,m)
              (ring_matrix_scalar (adele_ring k) z,adele_transport (k,m) I z)
              (par,fam)) x =
         theta_weil_eps (k,m) z * theta_weil_ev (k,m) (par,fam) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN REWRITE_TAC[theta_weil_act; theta_weil_ev] THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
     `par:(A->real)->complex#real#real`]
   TACT_PAR_ACT_SCALAR) THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `fam:(A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_FAM_EV_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

let THETA_WEIL_K4 = prove
 (`!(k:A ring) (m:A ring) chi.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
       finite_order_hecke_character m chi
     ==> (!z v x.
            ring_unit (adele_ring k) z /\ v IN theta_weil_space (k,m) /\
            x IN ring_carrier(adele_ring m)
            ==> theta_weil_ev (k,m)
                  (theta_weil_act (k,m)
                     (ring_matrix_scalar (adele_ring k) z,
                      adele_transport (k,m) I z) v) x =
                theta_weil_eps (k,m) z * theta_weil_ev (k,m) v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`;
    `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `z:((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `FST(v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`;
    `SND(v:((A->real)->complex#real#real) # ((A->bool)->
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex))`;
    `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TACT_EV_SCALAR) THEN
  ASM_REWRITE_TAC[PAIR]);;

the_interface := thetaaction_saved_interface;;
