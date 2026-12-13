(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the Hecke    *)
(* clauses K10 (split primes) and K11 (inert primes) of the concrete theta   *)
(* kernel datum of FLT/thetakernel.ml.                                       *)
(*                                                                           *)
(* Setting and notation as in FLT/thetakernel.ml: k inside m number          *)
(* fields on one type, m of degree 2 over k, k without real embedding, chi   *)
(* a Hecke character of m of finite order; S = theta_weil_space (k,m), act   *)
(* = theta_weil_act (k,m), ev = theta_weil_ev (k,m), v0 = theta_weil_vector  *)
(* (k,m) chi, s0 = theta_weil_bad (k,m) chi. P is a nonzero prime of k       *)
(* outside s0, D = theta_weil_local (k,m) P the datum of the Weil            *)
(* representation at P, 1_P = theta_weil_ind (k,m) P the indicator of the    *)
(* integers of the completion fibre at P. For a pair (g,h): g_P =            *)
(* ring_matrix_map (\a. SND a P) g and h_P = semilocal_idele (k,m) I P h     *)
(* are its components at P. E(x) is the matrix x of GL2 of the completion    *)
(* of k at P as an element of GL2 of the adeles (finite_gl_embedding k       *)
(* (local_gl_embedding (ring_of_integers k) P x)); w is the element of the   *)
(* completion with E[w 0; 0 1] = hecke_generator k P, and c a set of         *)
(* representatives of the integers of k modulo P. For a family fam and a     *)
(* function f at P, "fam with f at P" is \P'. if P' = P then f else fam P'.  *)
(*                                                                           *)
(* Statements:                                                               *)
(*  THETA_WEIL_K10  clause K10 of theta_kernel_datum for the concrete        *)
(*     datum: if P1 <> P2 are primes of m over P, h1 and h2 the ideles       *)
(*     theta_local_idele (k,m) P P1 w and ... P P2 w, then there are v1, v2  *)
(*     in S with, for all pairs p and adeles x of m,                         *)
(*       sum over b in c of ev (act (p (E[w b; 0 1],h1)) v0) x =             *)
(*         sqrt N(P) * (ev (act p v0) x + ev (act (p (1,h1 / h2)) v1) x),    *)
(*       ev (act (p (E[1 0; 0 w],h2)) v0) x = sqrt N(P) * ev (act p v2) x,   *)
(*       ev (act p v1) x + ev (act p v2) x = ev (act p v0) x.                *)
(*  THETA_WEIL_K11  clause K11: if a prime of residue degree 2 lies over P,  *)
(*       ev (act p v0) x +                                                   *)
(*       sum over b in c of ev (act (p (E[w b; 0 1 / w],1)) v0) x = 0.       *)
(*                                                                           *)
(* Further theorems:                                                         *)
(*  TLHK_ACT_LOCAL_PAIR  a pair whose components at the infinite places and  *)
(*     at the primes other than P are the identity changes a vector (par,    *)
(*     fam) of S only at P: fam P becomes weil_pair D (g_P,h_P) (fam P).     *)
(*  TLHK_ACT_MATRIX_IDELE, _MATRIX_ONE, _UNIT_RATIO  this for the pairs      *)
(*     (E(x),theta_local_idele (k,m) P Q t), (E(x),1) and (1,h1 / h2); they  *)
(*     are in theta_pairs (TLHK_LOCAL_PAIR_IN_THETA_PAIRS, TLHK_UNIT_PAIR_   *)
(*     IN_THETA_PAIRS, TLHK_RATIO_PAIR_IN_THETA_PAIRS).                      *)
(*  TLHK_EV_ACT_FACTOR  for (par,fam) in S, a pair (g,h) and an adele x      *)
(*     there is C0 with ev (act (g,h) (par,fam with f at P)) x = C0 *        *)
(*     weil_pair D (g_P,h_P) f x_P for all f, and the same after a pair      *)
(*     that acts at P only (the factor at P of the product over the          *)
(*     primes; C0 is the product of the other factors).                      *)
(*  TLHK_HECKE_INERT_FORMAL, TLHK_HECKE_SPLIT_FORMAL  the two clauses for    *)
(*     any vector of S and any pairs that act at P only through local        *)
(*     operators, from the identities among the local functions.             *)
(*  TLHK_LOCAL_HECKE_INERT, TLHK_LOCAL_HECKE_SPLIT  the identities of        *)
(*     WEIL_HECKE_INERT and WEIL_HECKE_SPLIT at a good prime, with the sum   *)
(*     over c and the components at P of h1, h2.                             *)
(*  TLHK_VECTOR_IN_SPACE  v0 is in S (the first part of clause K12).         *)
(*                                                                           *)
(* Route. (a) The pairs q of the clauses are in theta_pairs: the             *)
(* determinant of E(x) is the local idele of det x (TLHK_LOCAL_EMBED_DET),   *)
(* which is the idelic norm of theta_local_idele (k,m) P Q (det x) when Q    *)
(* has ramification index and residue degree 1 over P (TLHK_THETA_LOCAL_     *)
(* IDELE_NORM; over a good P two primes above have degree 1 and a prime of   *)
(* degree 2 is the only one, by theorems of ANT/relative_degree.ml:          *)
(* TLHK_QUADRATIC_UNRAMIFIED_RESIDUE_DEGREE, _INERT_UNIQUE). Their           *)
(* components at the other primes and at the places are the identity         *)
(* (LOCAL_GL_EMBEDDING_COMPONENT,                                            *)
(* FINITE_GL_EMBEDDING_COMPONENTS of FLT/adelicgl2.ml; TLHK_THETA_           *)
(* LOCAL_IDELE_COMPONENTS), and the identity pair acts trivially (TLHK_      *)
(* WEIL_PAIR_ONE, TLHK_ARCH_ACT_ONE), so act q changes a vector only at P    *)
(* (TLHK_ACT_LOCAL_PAIR), and act (p q) v = act p (act q v) (THETA_WEIL_     *)
(* K1). (b) ev (act p v) x is a product over the primes with finite support  *)
(* (TPLC_FAM_EV_SUPPORT of FLT/thetaplaces.ml, with THETA_WEIL_K1); the      *)
(* factor at P is taken out (TLHK_CPRODUCT_CHANGE_FACTOR), and the others do *)
(* not depend on the function at P (TLHK_EV_ACT_UPDATE). (c) At P: w is      *)
(* theta_weil_unif k P (THETA_WEIL_LOCAL_DATUM), P is good                   *)
(* (THETA_WEIL_GOOD_PRIMES), the images of c are                             *)
(* representatives (WEIL_FIBRE_REPS), the idempotent of P1 and the           *)
(* components of h1, h2 are those of WEIL_FIBRE_SPLIT, and the norm is       *)
(* anisotropic at an inert P (WEIL_FIBRE_INERT): so WEIL_HECKE_SPLIT and     *)
(* WEIL_HECKE_INERT give identities among functions of S(fibre) (v1, v2 are  *)
(* v0 with the two functions of WEIL_HECKE_SPLIT at P). (d) The local        *)
(* operator weil_pair D (g_P,h_P) is linear on S(fibre) (WEIL_PAIR_LINEAR:   *)
(* TLHK_WEIL_PAIR_SUM_RELATION, _ADD_RELATION, _ZERO_RELATION), which gives  *)
(* the clauses (TLHK_HECKE_SPLIT_FORMAL, TLHK_HECKE_INERT_FORMAL).           *)
(*                                                                           *)
(* Theorems of the other files that are used: of FLT/thetaplaces.ml          *)
(* THETA_WEIL_LOCAL_DATUM, _GOOD_PRIMES, _COMPONENTS_FINITE,                 *)
(* TPLC_PAIR_COMPONENT, TPLC_FAM_EV_SUPPORT; of thetainfinite.ml             *)
(* THETA_WEIL_COMPONENTS_INFINITE; of                                        *)
(* thetaaction.ml THETA_WEIL_K1; of weilfourier.ml WEIL_SCHWARTZ_INDICATOR;  *)
(* of weilrep.ml WEIL_PAIR_MUL, WEIL_REP_MUL, WEIL_PAIR_LINEAR; of           *)
(* weilvectors.ml WEIL_HECKE_SPLIT, WEIL_HECKE_INERT, WEIL_UNIT_VECTOR; of   *)
(* weilplaces.ml WEIL_FIBRE_REPS, _SPLIT, _INERT, _CHARACTER.                *)
(*                                                                           *)
(* The general lemmas of the first section are stated in textbook form.      *)
(* TLHK_GL_FACTS, TLHK_LOCAL_IDELES_UNIT, TLHK_LOCAL_IDELE_1,                *)
(* TLHK_IDELIC_NORM_UNITS, TLHK_LOCAL_EMBED_DET, TLHK_                       *)
(* THETA_LOCAL_IDELE_UNIT and TLHK_THETA_LOCAL_IDELE_NORM are copies of the  *)
(* theorems THHK_... of FLT/thetahecke.ml (statements and proofs; in         *)
(* place of THHK_IDELIC_NORM_LOCAL_IDELE the proofs use                      *)
(* IDELIC_NORM_LOCAL_IDELE of FLT/idelic_compositum.ml): that file has       *)
(* a long chain (thetalift.ml, automorphic.ml, cusprealization.ml) and is    *)
(* not loaded here. The two theorems on the primes of a quadratic extension  *)
(* are corollaries of theorems of ANT/relative_degree.ml.                    *)
(*                                                                           *)
(* Loading: the eight needs lines below in this order; the file sets its     *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetalocalhecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weilfourier.ml";;
type_invention_error := false;;
needs "FLT/weilrep.ml";;
type_invention_error := false;;
needs "FLT/weilvectors.ml";;
type_invention_error := false;;
needs "FLT/weilplaces.ml";;
type_invention_error := false;;
needs "FLT/thetaplaces.ml";;
type_invention_error := false;;
needs "FLT/thetainfinite.ml";;
type_invention_error := false;;
needs "FLT/thetaaction.ml";;
type_invention_error := thetalocalhecke_saved_tie;;

let thetalocalhecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The types of an adele of a field on the type A, of a 2 x 2 matrix of      *)
(* adeles, of an element of a completion and of an element of a completion   *)
(* fibre (abbreviations for this file only, removed at its end).             *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("tlhk_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

new_type_abbrev("tlhk_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;

new_type_abbrev("tlhk_loc",`:(num->A->bool)#(num->A->bool)->bool`);;

new_type_abbrev("tlhk_fib",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Products with finite support (one factor taken out: from the theorem of   *)
(* Multivariate/complex_algebra.ml; one factor changed), a sum over an       *)
(* injective image, a function changed at one argument to its own value      *)
(* there.                                                                    *)
(* ------------------------------------------------------------------------- *)

let TLHK_CPRODUCT_DELETE_SUPPORT = prove
 (`!(s:B->bool) (f:B->complex) a.
        FINITE {i | i IN s /\ ~(f i = Cx(&1))} /\ a IN s
        ==> cproduct s f = f a * cproduct (s DELETE a) f`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CPRODUCT_DELETE_GEN THEN ASM_REWRITE_TAC[]);;

let TLHK_CPRODUCT_CHANGE_FACTOR = prove
 (`!(s:B->bool) (f:B->complex) g a.
        FINITE {i | i IN s /\ ~(f i = Cx(&1))} /\ a IN s /\
        (!i. i IN s /\ ~(i = a) ==> g i = f i)
        ==> cproduct s g = g a * cproduct (s DELETE a) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B->bool`; `g:B->complex`; `a:B`]
    TLHK_CPRODUCT_DELETE_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(a:B) INSERT {i | i IN s /\ ~(f i = Cx(&1))}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN
    REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
  ASM_SIMP_TAC[IN_DELETE]);;

let TLHK_VSUM_IMAGE_INJ = prove
 (`!(f:A->B) c.
        FINITE c /\ (!x y. x IN c /\ y IN c /\ f x = f y ==> x = y)
        ==> !g:B->complex. vsum (IMAGE f c) g = vsum c (\b. g(f b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->B`; `g:B->complex`; `c:A->bool`] VSUM_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let TLHK_UPDATE_SAME = prove
 (`!(fam:C->D) P. (\P'. if P' = P then fam P else fam P') = fam`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Matrices: the unit matrix is in GL_N and SL_N; an element of GL_N is a    *)
(* matrix with a unit as determinant (copy of THHK_GL_FACTS); the matrices   *)
(* [w b; 0 1], [1 0; 0 w] and [w b; 0 1/w] for a unit w are in GL2, with     *)
(* determinants w, w and 1 (the first and the last statement are             *)
(* corollaries of theorems of Library/matrix_groups.ml).                     *)
(* ------------------------------------------------------------------------- *)

let TLHK_MATRIX_1_IN_GROUPS = prove
 (`!r:A ring.
        (ring_matrix_1 r:A^N^N) IN group_carrier(general_linear_group r) /\
        (ring_matrix_1 r:A^N^N) IN group_carrier(special_linear_group r)`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_1; IN_SPECIAL_LINEAR_GROUP_1]);;

let TLHK_GL_FACTS = prove
 (`!r (g:A^N^N).
        g IN group_carrier(general_linear_group r)
        ==> ring_matrix r g /\ ring_unit r (ring_matrix_det r g) /\
            ring_matrix_det r g IN ring_carrier r`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  SIMP_TAC[RING_UNIT_IN_CARRIER]);;

let TLHK_HECKE_LOCAL_MATRICES = prove
 (`!(r:A ring) w b.
        ring_unit r w /\ b IN ring_carrier r
        ==> ring_mat2 w b (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r) /\
            ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) w IN
            group_carrier(general_linear_group r) /\
            ring_mat2 w b (ring_0 r) (ring_inv r w) IN
            group_carrier(general_linear_group r) /\
            ring_matrix_det r (ring_mat2 w b (ring_0 r) (ring_1 r)) = w /\
            ring_matrix_det r (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) w) =
            w /\
            ring_matrix_det r (ring_mat2 w b (ring_0 r) (ring_inv r w)) =
            ring_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_MATRIX_DET_MAT2;
               RING_0; RING_1; RING_INV; RING_UNIT_1; RING_UNIT_INV;
               RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_SUB_RZERO; RING_MUL_RINV]);;

(* ------------------------------------------------------------------------- *)
(* The primes of a quadratic extension over an unramified prime: two         *)
(* different primes above have residue degree 1, and a prime of residue      *)
(* degree 2 is the only one above (corollaries of theorems of                *)
(* ANT/relative_degree.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let TLHK_QUADRATIC_UNRAMIFIED_RESIDUE_DEGREE = prove
 (`!(k:A ring) (l:B ring) h p P P'.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        extension_degree (k,l) h = 2 /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
             ==> ramification_index
                   (ring_of_integers k,ring_of_integers l) h Q = 1) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        prime_ideal (ring_of_integers l) P' /\ IMAGE h p SUBSET P' /\
        ~(P = P')
        ==> residue_degree (ring_of_integers k,ring_of_integers l) h P = 1 /\
            residue_degree (ring_of_integers k,ring_of_integers l) h P' = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`; `P':B->bool`]
    NUMBER_FIELD_QUADRATIC_SPLIT_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN SIMP_TAC[]);;

let TLHK_QUADRATIC_UNRAMIFIED_INERT_UNIQUE = prove
 (`!(k:A ring) (l:B ring) h p P P'.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        extension_degree (k,l) h = 2 /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        (!Q. prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q
             ==> ramification_index
                   (ring_of_integers k,ring_of_integers l) h Q = 1) /\
        prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
        residue_degree (ring_of_integers k,ring_of_integers l) h P = 2 /\
        prime_ideal (ring_of_integers l) P' /\ IMAGE h p SUBSET P'
        ==> P' = P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_RESIDUE_DEGREE_EQ_EXTENSION_DEGREE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[IN_ELIM_THM; SET_RULE
   `s = {a:C} <=> !x. x IN s <=> x = a`] THEN
  DISCH_THEN(MP_TAC o SPEC `P':B->bool`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local ideles and their idelic norm (copies of THHK_LOCAL_IDELES_UNIT,     *)
(* THHK_LOCAL_IDELE_1, THHK_IDELIC_NORM_UNITS of FLT/thetahecke.ml; the      *)
(* first is LOCAL_IDELES_UNIT of FLT/idelic_compositum.ml).                  *)
(* ------------------------------------------------------------------------- *)

let TLHK_LOCAL_IDELES_UNIT = prove
 (`!(k:A ring) P (c:(num->A->bool)#(num->A->bool)->bool).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  c
        ==> ring_unit (adele_ring k)
             (ring_1(infinite_adele_ring k),
              RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                               ~(Q = {ring_0 k})}
               (\Q. if Q = P then c
                    else ring_1(fraction_ring(adic_completion_ring
                                              (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  REWRITE_TAC[RING_UNIT_1; RING_UNIT_FINITE_ADELE_RING] THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_UNIT_1];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{P:A->bool}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[TAUT `~(p /\ q /\ r) <=> p /\ q ==> ~r`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC
     `subring_generated
       (fraction_ring (adic_completion_ring (ring_of_integers k) Q))
       (IMAGE
         (ring_fractionate (adic_completion_ring (ring_of_integers k) Q)
           {a | ring_regular (adic_completion_ring (ring_of_integers k) Q) a})
         (ring_carrier (adic_completion_ring (ring_of_integers k)
                         (Q:A->bool))))` RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED]]);;

let TLHK_LOCAL_IDELE_1 = prove
 (`!(k:A ring) P.
        (ring_1(infinite_adele_ring k),
         RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                          ~(Q = {ring_0 k})}
          (\Q. if Q = P
               then ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P))
               else ring_1(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) Q)))) =
        ring_1(adele_ring k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; RING_OF_INTEGERS;
              PAIR_EQ; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[]);;

let TLHK_IDELIC_NORM_UNITS = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I
        ==> (!h. ring_unit (adele_ring m) h
                 ==> ring_unit (adele_ring k) (idelic_norm (k,m) I h)) /\
            (!h h'. ring_unit (adele_ring m) h /\ ring_unit (adele_ring m) h'
                    ==> idelic_norm (k,m) I (ring_mul (adele_ring m) h h') =
                        ring_mul (adele_ring k) (idelic_norm (k,m) I h)
                                                (idelic_norm (k,m) I h')) /\
            idelic_norm (k,m) I (ring_1(adele_ring m)) =
            ring_1(adele_ring k) /\
            (!h. ring_unit (adele_ring m) h
                 ==> idelic_norm (k,m) I (ring_inv (adele_ring m) h) =
                     ring_inv (adele_ring k) (idelic_norm (k,m) I h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* GL_N of the completion at P inside GL_N of the adeles: the determinant    *)
(* of an embedded local matrix (copy of THHK_LOCAL_EMBED_DET), and the       *)
(* pair with one component at P and the identity elsewhere: the components   *)
(* of an embedded local matrix and of the unit matrix at the primes and at   *)
(* the embeddings.                                                           *)
(* ------------------------------------------------------------------------- *)

let TLHK_LOCAL_EMBED_DET = prove
 (`!(k:A ring) P (x:((num->A->bool)#(num->A->bool)->bool)^N^N).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ring_matrix
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) x
        ==> ring_matrix_det (adele_ring k)
             (finite_gl_embedding k
               (local_gl_embedding (ring_of_integers k) P x)) =
            (ring_1(infinite_adele_ring k),
             RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                              ~(Q = {ring_0 k})}
              (\Q. if Q = P
                   then ring_matrix_det
                         (fraction_ring(adic_completion_ring
                                         (ring_of_integers k) P)) x
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N =
    local_gl_embedding (ring_of_integers k) P x` THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers k))
     (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC ADELICGL2_LGE_RING_MATRIX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (finite_gl_embedding k
       (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELICGL2_FGE_RING_MATRIX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring(k:A ring)`; `infinite_adele_ring(k:A ring)`;
      `FST:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
           ->((A->complex)->complex)`;
      `finite_gl_embedding k
        (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`]
     RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS; RING_MATRIX_DET_1] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST];
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adele_ring(k:A ring)`; `finite_adele_ring(ring_of_integers(k:A ring))`;
    `SND:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
         ->((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `finite_gl_embedding k
      (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`]
   RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_SND];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  EXISTS_TAC
   `{Q:A->bool | prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})}` THEN
  EXISTS_TAC
   `\Q:A->bool. ring_carrier(fraction_ring(adic_completion_ring
                                            (ring_of_integers k) Q))` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers(k:A ring)`;
      `ring_matrix_det (finite_adele_ring(ring_of_integers k))
        (y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N)`]
     ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET; RING_OF_INTEGERS];
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET; RING_1];
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers(k:A ring))`;
      `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) Q)`;
      `\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x (Q:A->bool)`;
      `y:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^N^N`]
     RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[ADELICGL2_RING_HOMOMORPHISM_EVAL; RING_OF_INTEGERS] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "y" THEN
    ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_MATRIX_DET_1]]);;

let TLHK_LOCAL_EMBED_COMPONENTS = prove
 (`!(k:A ring) P (x:((num->A->bool)#(num->A->bool)->bool)^N^N).
        (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k})
              ==> ring_matrix_map (\a:tlhk_adele. SND a P')
                    (finite_gl_embedding k
                      (local_gl_embedding (ring_of_integers k) P x)) =
                  if P' = P then x
                  else ring_matrix_1
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) P'))) /\
        (!e. e IN complex_embeddings k
             ==> ring_matrix_map (\a:tlhk_adele. FST a e)
                   (finite_gl_embedding k
                     (local_gl_embedding (ring_of_integers k) P x)) =
                 ring_matrix_1 complex_ring)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (\a:tlhk_adele. SND a (P':A->bool))
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) P
            (x:((num->A->bool)#(num->A->bool)->bool)^N^N))) =
      ring_matrix_map (\y:tlhk_fib. y P')
        (ring_matrix_map SND
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P x)))`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
    MATCH_MP_TAC LOCAL_GL_EMBEDDING_COMPONENT THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (\a:tlhk_adele. FST a (e:A->complex))
        (finite_gl_embedding k
          (local_gl_embedding (ring_of_integers k) P
            (x:((num->A->bool)#(num->A->bool)->bool)^N^N))) =
      ring_matrix_map (\z:(A->complex)->complex. z e)
        (ring_matrix_map FST
          (finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P x)))`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING; COMPLEX_RING_CLAUSES;
                    RESTRICTION]]);;

let TLHK_UNIT_MATRIX_COMPONENTS = prove
 (`!(k:A ring).
        (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k})
              ==> ring_matrix_map (\a:tlhk_adele. SND a P')
                    (ring_matrix_1 (adele_ring k):tlhk_adele^N^N) =
                  ring_matrix_1
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P'))) /\
        (!e. e IN complex_embeddings k
             ==> ring_matrix_map (\a:tlhk_adele. FST a e)
                   (ring_matrix_1 (adele_ring k):tlhk_adele^N^N) =
                 ring_matrix_1 complex_ring)`,
  GEN_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING;
                  INFINITE_ADELE_RING; RING_OF_INTEGERS; RESTRICTION;
                  IN_ELIM_THM; COMPLEX_RING_CLAUSES]);;

(* ========================================================================= *)
(* The pairs of the Hecke clauses.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The local idele of m at a prime Q over P with component the image of t:   *)
(* a unit; its idelic norm if Q has ramification index and residue degree    *)
(* 1 (copies of THHK_THETA_LOCAL_IDELE_UNIT, THHK_THETA_LOCAL_IDELE_NORM);   *)
(* its infinite part and its components at the other primes of k are 1.      *)
(* ------------------------------------------------------------------------- *)

let TLHK_THETA_LOCAL_IDELE_UNIT = prove
 (`!(k:A ring) (m:A ring) P Q t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  t
        ==> ring_unit (adele_ring m) (theta_local_idele (k,m) P Q t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_local_idele] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC TLHK_LOCAL_IDELES_UNIT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC
   `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)` THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let TLHK_THETA_LOCAL_IDELE_NORM = prove
 (`!(k:A ring) (m:A ring) P Q t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        ramification_index (ring_of_integers k,ring_of_integers m) I Q = 1 /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 1 /\
        t IN ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> idelic_norm (k,m) I (theta_local_idele (k,m) P Q t) =
            (ring_1(infinite_adele_ring k),
             RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                              ~(Q = {ring_0 k})}
              (\Q. if Q = P then t
                   else ring_1(fraction_ring(adic_completion_ring
                                             (ring_of_integers k) Q))))`,
  let lemma = prove
   (`!(h:C->D) k l n g a.
        free_basis (k,l) h n g
        ==> ring_homomorphism(k,l) h /\ a IN ring_carrier k
            ==> algebra_norm(k,l) h (h a) = ring_pow k a n`,
    MESON_TAC[ALGEBRA_TRACE_NORM_BASE_FREE_BASIS]) in
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_local_idele] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers k) P),
      fraction_ring(adic_completion_ring (ring_of_integers m) Q))
     (adic_completion_field_hom
       (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P Q)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom
     (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P Q t IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers m) Q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`; `Q:A->bool`;
    `adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P Q t`]
   IDELIC_NORM_LOCAL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `ring_of_integers(m:A ring)`; `I:A->A`;
    `Q:A->bool`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `fb:num->num->A->bool`
   (MP_TAC o MATCH_MP lemma o CONJUNCT2)) THEN
  DISCH_THEN(MP_TAC o SPEC `t:(num->A->bool)#(num->A->bool)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_1]);;

let TLHK_THETA_LOCAL_IDELE_COMPONENTS = prove
 (`!(k:A ring) (m:A ring) P Q t.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
        ==> FST(theta_local_idele (k,m) P Q t) =
            ring_1(infinite_adele_ring m) /\
            (!P'. prime_ideal (ring_of_integers k) P' /\
                  ~(P' = {ring_0 k}) /\ ~(P' = P)
                  ==> semilocal_idele (k,m) I P'
                        (theta_local_idele (k,m) P Q t) =
                      ring_1(completion_fibre (k,m) I P'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[theta_local_idele] THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[semilocal_idele; COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `Q':A->bool` THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P':A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o SPEC `Q':A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `~(Q':A->bool = Q)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                   `Q:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P':A->bool`;
                   `Q:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Three kinds of pairs in theta_pairs: an embedded local matrix with the    *)
(* local idele at a prime of degree 1 over P whose component is its          *)
(* determinant; an embedded local matrix of determinant 1 with the idele 1;  *)
(* the unit matrix with the quotient of two ideles of the same norm.         *)
(* ------------------------------------------------------------------------- *)

let TLHK_LOCAL_PAIR_IN_THETA_PAIRS = prove
 (`!(k:A ring) (m:A ring) P Q (x:tlhk_loc^2^2).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        ramification_index (ring_of_integers k,ring_of_integers m) I Q = 1 /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 1 /\
        x IN group_carrier
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        ==> (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) P x),
             theta_local_idele (k,m) P Q
              (ring_matrix_det
                (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                x)) IN theta_pairs (k,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TLHK_GL_FACTS) THEN
  REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL; TLHK_THETA_LOCAL_IDELE_UNIT;
               TLHK_THETA_LOCAL_IDELE_NORM; TLHK_LOCAL_EMBED_DET]);;

let TLHK_UNIT_PAIR_IN_THETA_PAIRS = prove
 (`!(k:A ring) (m:A ring) P (x:tlhk_loc^2^2).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN group_carrier
              (general_linear_group
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P))) /\
        ring_matrix_det
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) x =
        ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P))
        ==> (finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) P x),
             ring_1(adele_ring m)) IN theta_pairs (k,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TLHK_GL_FACTS) THEN
  REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_LGE_GL; RING_UNIT_1; TLHK_IDELIC_NORM_UNITS;
               TLHK_LOCAL_EMBED_DET; TLHK_LOCAL_IDELE_1]);;

let TLHK_RATIO_PAIR_IN_THETA_PAIRS = prove
 (`!(k:A ring) (m:A ring) h1 h2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        ring_unit (adele_ring m) h1 /\ ring_unit (adele_ring m) h2 /\
        idelic_norm (k,m) I h1 = idelic_norm (k,m) I h2
        ==> (ring_matrix_1(adele_ring k):tlhk_gl,
             ring_mul (adele_ring m) h1 (ring_inv (adele_ring m) h2)) IN
            theta_pairs (k,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] TLHK_IDELIC_NORM_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM; RING_MATRIX_DET_1] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_RINV] THEN
  MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP]);;

(* ========================================================================= *)
(* The local operators: the identity pair, and the linear relations that a   *)
(* local operator weil_pair D (g,t) preserves (from WEIL_PAIR_MUL,           *)
(* WEIL_REP_MUL and WEIL_PAIR_LINEAR of the local theory).                   *)
(* ========================================================================= *)

(* The identity pair acts trivially on S(l).                                 *)
let TLHK_WEIL_PAIR_ONE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top f.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f
        ==> weil_pair (k,l,h,nv,p0,psi,mu) (ring_matrix_1 k,ring_1 l) f = f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_datum]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `f:B->complex`; `f:B->complex`; `ring_matrix_1 k:A^2^2`;
    `ring_matrix_1 k:A^2^2`; `ring_1 l:B`; `ring_1 l:B`] WEIL_PAIR_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `f:B->complex`; `f:B->complex`; `ring_matrix_1 k:A^2^2`;
    `ring_matrix_1 k:A^2^2`] WEIL_REP_MUL) THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_DET_1; ALGEBRA_NORM_1] THEN
  REWRITE_TAC[TLHK_MATRIX_1_IN_GROUPS] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* A relation "sum over c = s * (f0 + f1)" among functions of S(l) passes    *)
(* to their images under a local operator.                                   *)
let TLHK_WEIL_PAIR_SUM_RELATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (g:A^2^2) t
    (c:C->bool) (ff:C->B->complex) f0 f1 s.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        g IN group_carrier(general_linear_group k) /\ ring_unit l t /\
        ring_matrix_det k g = algebra_norm (k,l) h t /\
        FINITE c /\
        (!b. b IN c ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (ff b)) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f0 /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f1 /\
        (!y. vsum c (\b. ff b y) = s * (f0 y + f1 y))
        ==> !y. vsum c (\b. weil_pair (k,l,h,nv,p0,psi,mu) (g,t) (ff b) y) =
                s * (weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f0 y +
                     weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f1 y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `g:A^2^2`; `t:B`] WEIL_PAIR_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun lin ->
    let lin1,lin23 = CONJ_PAIR lin in
    let lin2,lin3 = CONJ_PAIR lin23 in
    MP_TAC(ISPECL [`f0:B->complex`; `f1:B->complex`] lin2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:complex`; `\x:B. (f0:B->complex) x + f1 x`] lin1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C->bool`; `ff:C->B->complex`] lin3)) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]));;

(* A relation "f1 + f2 = f0".                                                *)
let TLHK_WEIL_PAIR_ADD_RELATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (g:A^2^2) t
    f0 f1 f2.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        g IN group_carrier(general_linear_group k) /\ ring_unit l t /\
        ring_matrix_det k g = algebra_norm (k,l) h t /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f1 /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f2 /\
        (!y. f1 y + f2 y = f0 y)
        ==> !y. weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f1 y +
                weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f2 y =
                weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f0 y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `g:A^2^2`; `t:B`] WEIL_PAIR_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL [`f1:B->complex`; `f2:B->complex`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:B. (f1:B->complex) x + f2 x) = f0` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[]);;

(* A relation "f0 + sum over c = 0".                                         *)
let TLHK_WEIL_PAIR_ZERO_RELATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top (g:A^2^2) t
    (c:C->bool) (ff:C->B->complex) f0.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        weil_selfdual (k,l,h,nv,p0,psi,mu) /\
        g IN group_carrier(general_linear_group k) /\ ring_unit l t /\
        ring_matrix_det k g = algebra_norm (k,l) h t /\
        FINITE c /\
        (!b. b IN c ==> weil_schwartz (k,l,h,nv,p0,psi,mu) (ff b)) /\
        weil_schwartz (k,l,h,nv,p0,psi,mu) f0 /\
        (!y. f0 y + vsum c (\b. ff b y) = Cx(&0))
        ==> !y. weil_pair (k,l,h,nv,p0,psi,mu) (g,t) f0 y +
                vsum c (\b. weil_pair (k,l,h,nv,p0,psi,mu) (g,t) (ff b) y) =
                Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`;
    `g:A^2^2`; `t:B`] WEIL_PAIR_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun lin ->
    let lin1,lin23 = CONJ_PAIR lin in
    let lin2,lin3 = CONJ_PAIR lin23 in
    MP_TAC(ISPECL [`--Cx(&1)`; `f0:B->complex`] lin1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C->bool`; `ff:C->B->complex`] lin3)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x:B. vsum c (\b:C. (ff:C->B->complex) b x)) = (\x. --Cx(&1) * f0 x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:B` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  CONV_TAC COMPLEX_RING);;

(* At a complex place the identity acts trivially on the parameters (the     *)
(* last part of WEIL_ARCH_ACT, without the positivity).                      *)
let TLHK_ARCH_ACT_ONE = prove
 (`!t. weil_arch_act (ring_matrix_1 complex_ring,(Cx(&1),Cx(&1))) t = t`,
  REWRITE_TAC[FORALL_PAIR_THM; weil_arch_act; RING_MATRIX_1_MAT2;
              RING_MAT2_COMPONENT; COMPLEX_RING_CLAUSES; PAIR_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
              COMPLEX_MUL_LID; COMPLEX_MUL_RID; CNJ_CX; COMPLEX_NORM_CX;
              REAL_ABS_NUM] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_DIV_1; REAL_MUL_RID;
              COMPLEX_DIV_1; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
              COMPLEX_MUL_RID]);;

(* ========================================================================= *)
(* The space, the action and the evaluation at one prime.                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The datum of the Weil representation at a nonzero prime (the parts of     *)
(* THETA_WEIL_LOCAL_DATUM that are used most; the uniformizer is a unit).    *)
(* ------------------------------------------------------------------------- *)

let TLHK_LOCAL_DATUM = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> weil_datum (theta_weil_local (k,m) P)
              (additive_character_level
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                  adic_completion_abs (ring_of_integers k) P,
                  theta_weil_unif k P)
                 (standard_local_character k P))
              (product_topology (prime_fibre (k,m) I P)
                 (\Q. adic_completion_field_topology
                        (ring_of_integers m) Q)) /\
            weil_selfdual (theta_weil_local (k,m) P) /\
            ring_unit
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (theta_weil_unif k P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 5 l) THEN MP_TAC(el 4 l)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[theta_weil_local; weil_datum] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 2 l) THEN ASSUME_TAC(el 3 l) THEN
    MP_TAC(el 1 l)) THEN
  REWRITE_TAC[nonarchimedean_absolute_value; absolute_value] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_0(fraction_ring(adic_completion_ring
                          (ring_of_integers (k:A ring)) P))` o
    CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[RING_0] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The space: a family changed at one prime.                                 *)
(* ------------------------------------------------------------------------- *)

let TLHK_SPACE_UPDATE = prove
 (`!(k:A ring) (m:A ring) P par fam f.
        (par,fam) IN theta_weil_space (k,m) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        weil_schwartz (theta_weil_local (k,m) P) f
        ==> (par,(\P'. if P' = P then f else fam P')) IN
            theta_weil_space (k,m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `(P:A->bool) INSERT
      {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ~((fam:(A->bool)->tlhk_fib->complex) P =
             theta_weil_ind (k,m) P)}` THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN
    REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN
    X_GEN_TAC `P':A->bool` THEN
    ASM_CASES_TAC `P':A->bool = P` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A pair whose components at the places and at the primes other than P      *)
(* are the identity changes a vector of the space only at P.                 *)
(* ------------------------------------------------------------------------- *)

let TLHK_ACT_LOCAL_PAIR = prove
 (`!(k:A ring) (m:A ring) P G H par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (par,fam) IN theta_weil_space (k,m) /\
        (!v. v IN infinite_places k
             ==> ring_matrix_map
                   (\a:tlhk_adele. FST a (infinite_place_embedding k v)) G =
                 ring_matrix_1 complex_ring /\
                 FST (H:tlhk_adele) (theta_weil_emb1 (k,m) v) = Cx(&1) /\
                 FST H (theta_weil_emb2 (k,m) v) = Cx(&1)) /\
        (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k}) /\
              ~(P' = P)
              ==> ring_matrix_map (\a:tlhk_adele. SND a P') G =
                  ring_matrix_1
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P')) /\
                  semilocal_idele (k,m) I P' H =
                  ring_1(completion_fibre (k,m) I P'))
        ==> theta_weil_act (k,m) (G,H) (par,fam) =
            (par,
             (\P'. if P' = P
                   then weil_pair (theta_weil_local (k,m) P)
                          (ring_matrix_map (\a:tlhk_adele. SND a P) G,
                           semilocal_idele (k,m) I P H) (fam P)
                   else fam P'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[theta_weil_act; PAIR_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[theta_weil_par_act; FUN_EQ_THM] THEN
    X_GEN_TAC `v:A->real` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[TLHK_ARCH_ACT_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[theta_weil_fam_act] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `P':A->bool` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `P':A->bool = P` THENL
   [ASM_REWRITE_TAC[theta_weil_act_at]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P':A->bool`] TLHK_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `weil_schwartz (theta_weil_local (k,m) P')
      ((fam:(A->bool)->tlhk_fib->complex) P')`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(par:(A->real)->complex#real#real,
       fam:(A->bool)->tlhk_fib->complex) IN theta_weil_space (k,m)` THEN
    REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[theta_weil_act_at] THEN REWRITE_TAC[theta_weil_local] THEN
  MATCH_MP_TAC
   (INST_TYPE [`:tlhk_loc`,`:A`; `:tlhk_fib`,`:B`] TLHK_WEIL_PAIR_ONE) THEN
  MAP_EVERY EXISTS_TAC
   [`additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P'),
        adic_completion_abs (ring_of_integers k) P',
        theta_weil_unif k P')
       (standard_local_character k P')`;
    `product_topology (prime_fibre (k:A ring,m:A ring) I P')
       (\Q. adic_completion_field_topology (ring_of_integers m) Q)`] THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local]);;

(* ------------------------------------------------------------------------- *)
(* The value of a vector changed at P, under a pair: the factor at P is the  *)
(* local operator of the components of the pair, applied to the function at  *)
(* P; the other factors do not depend on it. The same after a pair (G,H)     *)
(* that acts at P only, through the operator of a local pair q (by           *)
(* THETA_WEIL_K1); the two together, with the common factor hidden; the      *)
(* function that such a pair puts at P is in S(fibre).                       *)
(* ------------------------------------------------------------------------- *)

let TLHK_EV_ACT_UPDATE = prove
 (`!(k:A ring) (m:A ring) chi P par fam g h x f.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (par,fam) IN theta_weil_space (k,m) /\
        (g,h) IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m)
        ==> theta_weil_ev (k,m)
              (theta_weil_act (k,m) (g,h)
                 (par,(\P'. if P' = P then f else fam P'))) x =
            (theta_weil_par_ev (k,m) (theta_weil_par_act (k,m) (g,h) par)
                               (FST x) *
             cproduct
              ({P' | prime_ideal (ring_of_integers k) P' /\
                     ~(P' = {ring_0 k})} DELETE P)
              (\P'. theta_weil_fam_act (k,m) (g,h) fam P'
                      (semilocal_idele (k,m) I P' x))) *
            weil_pair (theta_weil_local (k,m) P)
              (ring_matrix_map (\a:tlhk_adele. SND a P) g,
               semilocal_idele (k,m) I P h) f
              (semilocal_idele (k,m) I P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`]
    THETA_WEIL_K1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(g:tlhk_gl,h:tlhk_adele)`;
    `(par:(A->real)->complex#real#real,
      fam:(A->bool)->tlhk_fib->complex)`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[theta_weil_act] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`;
    `theta_weil_par_act (k:A ring,m:A ring) (g:tlhk_gl,h:tlhk_adele)
       (par:(A->real)->complex#real#real)`;
    `theta_weil_fam_act (k:A ring,m:A ring) (g:tlhk_gl,h:tlhk_adele)
       (fam:(A->bool)->tlhk_fib->complex)`;
    `x:tlhk_adele`] TPLC_FAM_EV_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[theta_weil_ev; theta_weil_fam_ev; GSYM COMPLEX_MUL_ASSOC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`{P':A->bool | prime_ideal (ring_of_integers k) P' /\
                   ~(P' = {ring_0 k})}`;
    `\P':A->bool. theta_weil_fam_act (k:A ring,m:A ring)
                    (g:tlhk_gl,h:tlhk_adele)
                    (fam:(A->bool)->tlhk_fib->complex) P'
                    (semilocal_idele (k,m) I P' (x:tlhk_adele))`;
    `\P':A->bool. theta_weil_fam_act (k:A ring,m:A ring)
                    (g:tlhk_gl,h:tlhk_adele)
                    (\P'. if P' = P then (f:tlhk_fib->complex)
                          else (fam:(A->bool)->tlhk_fib->complex) P') P'
                    (semilocal_idele (k,m) I P' (x:tlhk_adele))`;
    `P:A->bool`] TLHK_CPRODUCT_CHANGE_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[theta_weil_fam_act];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[theta_weil_fam_act] THEN
  ASM_REWRITE_TAC[theta_weil_act_at] THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

let TLHK_EV_ACT_MUL_UPDATE = prove
 (`!(k:A ring) (m:A ring) chi P par fam g h G H q x f.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (par,fam) IN theta_weil_space (k,m) /\
        weil_schwartz (theta_weil_local (k,m) P) f /\
        (g,h) IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m) /\
        (G,H) IN theta_pairs (k,m) /\
        (!par' fam'.
            (par',fam') IN theta_weil_space (k,m)
            ==> theta_weil_act (k,m) (G,H) (par',fam') =
                (par',
                 (\P'. if P' = P
                       then weil_pair (theta_weil_local (k,m) P) q (fam' P)
                       else fam' P')))
        ==> theta_weil_ev (k,m)
              (theta_weil_act (k,m) (theta_pair_mul (k,m) (g,h) (G,H))
                 (par,(\P'. if P' = P then f else fam P'))) x =
            (theta_weil_par_ev (k,m) (theta_weil_par_act (k,m) (g,h) par)
                               (FST x) *
             cproduct
              ({P' | prime_ideal (ring_of_integers k) P' /\
                     ~(P' = {ring_0 k})} DELETE P)
              (\P'. theta_weil_fam_act (k,m) (g,h) fam P'
                      (semilocal_idele (k,m) I P' x))) *
            weil_pair (theta_weil_local (k,m) P)
              (ring_matrix_map (\a:tlhk_adele. SND a P) g,
               semilocal_idele (k,m) I P h)
              (weil_pair (theta_weil_local (k,m) P) q f)
              (semilocal_idele (k,m) I P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(par:(A->real)->complex#real#real,
     (\P':A->bool. if P' = P then (f:tlhk_fib->complex)
                   else (fam:(A->bool)->tlhk_fib->complex) P')) IN
    theta_weil_space (k,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TLHK_SPACE_UPDATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`]
    THETA_WEIL_K1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(g:tlhk_gl,h:tlhk_adele)`; `(G:tlhk_gl,H:tlhk_adele)`;
    `(par:(A->real)->complex#real#real,
      (\P':A->bool. if P' = P then (f:tlhk_fib->complex)
                    else (fam:(A->bool)->tlhk_fib->complex) P'))`] o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`par:(A->real)->complex#real#real`;
    `\P':A->bool. if P' = P then (f:tlhk_fib->complex)
                  else (fam:(A->bool)->tlhk_fib->complex) P'`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(\P':A->bool.
        if P' = P
        then weil_pair (theta_weil_local (k,m) P)
               (q:tlhk_loc^2^2#tlhk_fib) (f:tlhk_fib->complex)
        else if P' = P then f
             else (fam:(A->bool)->tlhk_fib->complex) P') =
    (\P'. if P' = P then weil_pair (theta_weil_local (k,m) P) q f
          else fam P')`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `P':A->bool` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC TLHK_EV_ACT_UPDATE THEN
  EXISTS_TAC `chi:tlhk_adele->complex` THEN ASM_REWRITE_TAC[]);;

let TLHK_EV_ACT_FACTOR = prove
 (`!(k:A ring) (m:A ring) chi P par fam g h x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (par,fam) IN theta_weil_space (k,m) /\
        (g,h) IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m)
        ==> ?C0.
              (!f. theta_weil_ev (k,m)
                     (theta_weil_act (k,m) (g,h)
                        (par,(\P'. if P' = P then f else fam P'))) x =
                   C0 *
                   weil_pair (theta_weil_local (k,m) P)
                     (ring_matrix_map (\a:tlhk_adele. SND a P) g,
                      semilocal_idele (k,m) I P h) f
                     (semilocal_idele (k,m) I P x)) /\
              (!f G H q.
                   weil_schwartz (theta_weil_local (k,m) P) f /\
                   (G,H) IN theta_pairs (k,m) /\
                   (!par' fam'.
                       (par',fam') IN theta_weil_space (k,m)
                       ==> theta_weil_act (k,m) (G,H) (par',fam') =
                           (par',
                            (\P'. if P' = P
                                  then weil_pair (theta_weil_local (k,m) P)
                                         q (fam' P)
                                  else fam' P')))
                   ==> theta_weil_ev (k,m)
                         (theta_weil_act (k,m)
                            (theta_pair_mul (k,m) (g,h) (G,H))
                            (par,(\P'. if P' = P then f else fam P'))) x =
                       C0 *
                       weil_pair (theta_weil_local (k,m) P)
                         (ring_matrix_map (\a:tlhk_adele. SND a P) g,
                          semilocal_idele (k,m) I P h)
                         (weil_pair (theta_weil_local (k,m) P) q f)
                         (semilocal_idele (k,m) I P x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `theta_weil_par_ev (k,m)
      (theta_weil_par_act (k:A ring,m:A ring) (g:tlhk_gl,h:tlhk_adele)
         (par:(A->real)->complex#real#real)) (FST(x:tlhk_adele)) *
    cproduct
     ({P' | prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k})} DELETE
      (P:A->bool))
     (\P'. theta_weil_fam_act (k,m) (g,h)
             (fam:(A->bool)->tlhk_fib->complex) P'
             (semilocal_idele (k,m) I P' x))` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC TLHK_EV_ACT_UPDATE THEN
    EXISTS_TAC `chi:tlhk_adele->complex` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TLHK_EV_ACT_MUL_UPDATE THEN
    EXISTS_TAC `chi:tlhk_adele->complex` THEN ASM_REWRITE_TAC[]]);;

let TLHK_ACT_SCHWARTZ = prove
 (`!(k:A ring) (m:A ring) chi P par fam G H f.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (par,fam) IN theta_weil_space (k,m) /\
        (G,H) IN theta_pairs (k,m) /\
        theta_weil_act (k,m) (G,H) (par,fam) =
        (par,(\P'. if P' = P then f else fam P'))
        ==> weil_schwartz (theta_weil_local (k,m) P) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`]
    THETA_WEIL_K1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(G:tlhk_gl,H:tlhk_adele)`;
    `(par:(A->real)->complex#real#real,
      fam:(A->bool)->tlhk_fib->complex)`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The three kinds of pairs of the Hecke clauses act at P only: an embedded  *)
(* local matrix with a local idele over P, or with the idele 1, and the      *)
(* unit matrix with the quotient of two local ideles over P.                 *)
(* ------------------------------------------------------------------------- *)

let TLHK_ACT_MATRIX_IDELE = prove
 (`!(k:A ring) (m:A ring) P Q t (x0:tlhk_loc^2^2) par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        (par,fam) IN theta_weil_space (k,m)
        ==> theta_weil_act (k,m)
              (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P x0),
               theta_local_idele (k,m) P Q t) (par,fam) =
            (par,
             (\P'. if P' = P
                   then weil_pair (theta_weil_local (k,m) P)
                          (x0,
                           semilocal_idele (k,m) I P
                             (theta_local_idele (k,m) P Q t)) (fam P)
                   else fam P'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `finite_gl_embedding k
       (local_gl_embedding (ring_of_integers (k:A ring)) P
          (x0:tlhk_loc^2^2))`;
    `theta_local_idele (k:A ring,m:A ring) P Q (t:tlhk_loc)`;
    `par:(A->real)->complex#real#real`;
    `fam:(A->bool)->tlhk_fib->complex`] TLHK_ACT_LOCAL_PAIR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
        THETA_WEIL_COMPONENTS_INFINITE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC [el 0 l; el 2 l; el 3 l]) THEN
      ASM_SIMP_TAC[TLHK_LOCAL_EMBED_COMPONENTS; theta_local_idele;
                   INFINITE_ADELE_RING; RESTRICTION];
      X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[TLHK_LOCAL_EMBED_COMPONENTS;
                   TLHK_THETA_LOCAL_IDELE_COMPONENTS]];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[TLHK_LOCAL_EMBED_COMPONENTS]]);;

let TLHK_ACT_MATRIX_ONE = prove
 (`!(k:A ring) (m:A ring) P (x0:tlhk_loc^2^2) par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (par,fam) IN theta_weil_space (k,m)
        ==> theta_weil_act (k,m)
              (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P x0),
               ring_1(adele_ring m)) (par,fam) =
            (par,
             (\P'. if P' = P
                   then weil_pair (theta_weil_local (k,m) P)
                          (x0,ring_1(completion_fibre (k,m) I P)) (fam P)
                   else fam P'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `finite_gl_embedding k
       (local_gl_embedding (ring_of_integers (k:A ring)) P
          (x0:tlhk_loc^2^2))`;
    `ring_1(adele_ring (m:A ring))`;
    `par:(A->real)->complex#real#real`;
    `fam:(A->bool)->tlhk_fib->complex`] TLHK_ACT_LOCAL_PAIR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
        THETA_WEIL_COMPONENTS_INFINITE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC [el 0 l; el 10 l; el 11 l]) THEN
      ASM_SIMP_TAC[TLHK_LOCAL_EMBED_COMPONENTS];
      X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P':A->bool`]
        THETA_WEIL_COMPONENTS_FINITE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
      ASM_SIMP_TAC[TLHK_LOCAL_EMBED_COMPONENTS]];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_COMPONENTS_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC(el 4 (CONJUNCTS th))) THEN
    ASM_SIMP_TAC[TLHK_LOCAL_EMBED_COMPONENTS]]);;

let TLHK_ACT_UNIT_RATIO = prove
 (`!(k:A ring) (m:A ring) P Q1 Q2 t1 t2 par fam.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) Q1 /\ IMAGE I P SUBSET Q1 /\
        prime_ideal (ring_of_integers m) Q2 /\ IMAGE I P SUBSET Q2 /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  t1 /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  t2 /\
        (par,fam) IN theta_weil_space (k,m)
        ==> theta_weil_act (k,m)
              (ring_matrix_1(adele_ring k),
               ring_mul (adele_ring m) (theta_local_idele (k,m) P Q1 t1)
                 (ring_inv (adele_ring m) (theta_local_idele (k,m) P Q2 t2)))
              (par,fam) =
            (par,
             (\P'. if P' = P
                   then weil_pair (theta_weil_local (k,m) P)
                          (ring_matrix_1
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers k) P)),
                           ring_mul (completion_fibre (k,m) I P)
                             (semilocal_idele (k,m) I P
                                (theta_local_idele (k,m) P Q1 t1))
                             (ring_inv (completion_fibre (k,m) I P)
                                (semilocal_idele (k,m) I P
                                   (theta_local_idele (k,m) P Q2 t2))))
                          (fam P)
                   else fam P'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `h1 = theta_local_idele (k:A ring,m:A ring) P Q1 t1` THEN
  ABBREV_TAC `h2 = theta_local_idele (k:A ring,m:A ring) P Q2 t2` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring m) (h1:tlhk_adele) /\
    ring_unit (adele_ring m) (h2:tlhk_adele)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h1"; "h2"] THEN CONJ_TAC THEN
    MATCH_MP_TAC TLHK_THETA_LOCAL_IDELE_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(h1:tlhk_adele) IN ring_carrier(adele_ring m) /\
    (h2:tlhk_adele) IN ring_carrier(adele_ring m) /\
    ring_inv (adele_ring m) (h2:tlhk_adele) IN ring_carrier(adele_ring m) /\
    ring_mul (adele_ring m) h2 (ring_inv (adele_ring m) h2) =
    ring_1(adele_ring m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(h1:tlhk_adele) = ring_1(infinite_adele_ring m) /\
    FST(h2:tlhk_adele) = ring_1(infinite_adele_ring m) /\
    (!P'. prime_ideal (ring_of_integers k) P' /\ ~(P' = {ring_0 k}) /\
          ~(P' = P)
          ==> semilocal_idele (k,m) I P' (h1:tlhk_adele) =
              ring_1(completion_fibre (k,m) I P') /\
              semilocal_idele (k,m) I P' (h2:tlhk_adele) =
              ring_1(completion_fibre (k,m) I P'))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h1"; "h2"] THEN
    ASM_SIMP_TAC[TLHK_THETA_LOCAL_IDELE_COMPONENTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `ring_matrix_1(adele_ring (k:A ring)):tlhk_gl`;
    `ring_mul (adele_ring m) (h1:tlhk_adele)
       (ring_inv (adele_ring (m:A ring)) h2)`;
    `par:(A->real)->complex#real#real`;
    `fam:(A->bool)->tlhk_fib->complex`] TLHK_ACT_LOCAL_PAIR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
        THETA_WEIL_COMPONENTS_INFINITE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC [el 0 l; el 2 l; el 3 l; el 10 l; el 11 l] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[TLHK_UNIT_MATRIX_COMPONENTS];
          MP_TAC(SPECL
           [`h2:tlhk_adele`; `ring_inv (adele_ring m) h2:tlhk_adele`]
           (el 9 l)) THEN
          MP_TAC(SPECL
           [`h1:tlhk_adele`; `ring_inv (adele_ring m) h2:tlhk_adele`]
           (el 9 l))]) THEN
      ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]) THEN
      DISCH_THEN(fun th ->
        MP_TAC(CONJUNCT1 th) THEN MP_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
      CONV_TAC COMPLEX_RING;
      X_GEN_TAC `P':A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P':A->bool`]
        THETA_WEIL_COMPONENTS_FINITE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        let l = CONJUNCTS th in
        MP_TAC(SPEC `h2:tlhk_adele` (el 5 l)) THEN
        MP_TAC(SPECL [`h1:tlhk_adele`; `ring_inv (adele_ring m) h2:tlhk_adele`]
                 (el 3 l))) THEN
      ASM_SIMP_TAC[TLHK_UNIT_MATRIX_COMPONENTS; RING_INV_1; RING_MUL_LID;
                   RING_1]];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_COMPONENTS_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      let l = CONJUNCTS th in
      MP_TAC(SPEC `h2:tlhk_adele` (el 5 l)) THEN
      MP_TAC(SPECL [`h1:tlhk_adele`; `ring_inv (adele_ring m) h2:tlhk_adele`]
               (el 3 l))) THEN
    ASM_SIMP_TAC[TLHK_UNIT_MATRIX_COMPONENTS]]);;

(* ========================================================================= *)
(* The vector v0, and the local Hecke identities in the terms of the         *)
(* clauses.                                                                  *)
(* ========================================================================= *)

(* v0 is in the space (the first part of clause K12, here for the use of     *)
(* THETA_WEIL_K1): the indicator of the integers at the good primes          *)
(* (WEIL_SCHWARTZ_INDICATOR), the unit vector at the bad ones                *)
(* (WEIL_UNIT_VECTOR with WEIL_FIBRE_CHARACTER).                             *)
let TLHK_VECTOR_IN_SPACE = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ hecke_character m chi
        ==> theta_weil_vector (k,m) chi IN theta_weil_space (k,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[theta_weil_vector; theta_weil_space; IN_ELIM_PAIR_THM;
              REAL_LT_01] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `chi:tlhk_adele->complex` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `theta_weil_bad (k:A ring,m:A ring) chi` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 3 l; el 4 l; el 5 l; el 6 l; el 8 l]) THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[theta_weil_char] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`; `P:A->bool`;
      `theta_weil_unif (k:A ring) P`;
      `theta_weil_measure (k:A ring,m:A ring) P`] WEIL_FIBRE_CHARACTER) THEN
    ASM_REWRITE_TAC[GSYM theta_weil_local] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC)
                      (K ALL_TAC)))) THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `completion_fibre (k:A ring,m:A ring) I P`;
      `completion_fibre_hom (k:A ring,m:A ring) I P`;
      `adic_completion_abs (ring_of_integers (k:A ring)) P`;
      `theta_weil_unif (k:A ring) P`;
      `standard_local_character (k:A ring) P`;
      `theta_weil_measure (k:A ring,m:A ring) P`;
      `additive_character_level
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P),
          adic_completion_abs (ring_of_integers k) P,
          theta_weil_unif k P)
         (standard_local_character k P)`;
      `product_topology (prime_fibre (k:A ring,m:A ring) I P)
         (\Q. adic_completion_field_topology (ring_of_integers m) Q)`;
      `semilocal_character (k:A ring,m:A ring) I
         (chi:tlhk_adele->complex) P`;
      `c:num`] WEIL_UNIT_VECTOR) THEN
    ASM_REWRITE_TAC[GSYM theta_weil_local; GSYM theta_weil_units] THEN
    SIMP_TAC[];
    REWRITE_TAC[theta_weil_ind] THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `completion_fibre (k:A ring,m:A ring) I P`;
      `completion_fibre_hom (k:A ring,m:A ring) I P`;
      `adic_completion_abs (ring_of_integers (k:A ring)) P`;
      `theta_weil_unif (k:A ring) P`;
      `standard_local_character (k:A ring) P`;
      `theta_weil_measure (k:A ring,m:A ring) P`;
      `additive_character_level
         (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P),
          adic_completion_abs (ring_of_integers k) P,
          theta_weil_unif k P)
         (standard_local_character k P)`;
      `product_topology (prime_fibre (k:A ring,m:A ring) I P)
         (\Q. adic_completion_field_topology (ring_of_integers m) Q)`]
     WEIL_SCHWARTZ_INDICATOR) THEN
    ASM_REWRITE_TAC[GSYM theta_weil_local] THEN
    DISCH_THEN(MP_TAC o SPEC `&0:int` o CONJUNCT1) THEN REWRITE_TAC[]]);;

(* The identity of WEIL_HECKE_INERT at a good prime P with a prime of        *)
(* residue degree 2 above it, with the sum over the representatives c of     *)
(* the integers of k modulo P.                                               *)
let TLHK_LOCAL_HECKE_INERT = prove
 (`!(k:A ring) (m:A ring) P Q c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        P IN theta_weil_good (k,m) /\
        prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
        residue_degree (ring_of_integers k,ring_of_integers m) I Q = 2 /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P)
        ==> !y. theta_weil_ind (k,m) P y +
                vsum c
                 (\b. weil_pair (theta_weil_local (k,m) P)
                        (ring_mat2 (theta_weil_unif k P)
                           (finite_adele_map (ring_of_integers k,k) I b P)
                           (ring_0
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers k) P)))
                           (ring_inv
                             (fraction_ring
                               (adic_completion_ring (ring_of_integers k) P))
                             (theta_weil_unif k P)),
                         ring_1(completion_fibre (k,m) I P))
                        (theta_weil_ind (k,m) P) y) =
                Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TLHK_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
        ==> ramification_index
              (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I Q =
            1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(P:A->bool) IN theta_weil_good (k,m)` THEN
    REWRITE_TAC[theta_weil_good; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q'. prime_ideal (ring_of_integers m) Q' /\ IMAGE I P SUBSET Q'
         ==> Q' = (Q:A->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TLHK_QUADRATIC_UNRAMIFIED_INERT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A->bool`] WEIL_FIBRE_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 1 l) THEN
    ASSUME_TAC(el 2 l) THEN ASSUME_TAC(el 3 l) THEN
    ASSUME_TAC(ISPEC
     `\b:A. finite_adele_map (ring_of_integers k,k) I b (P:A->bool)`
     (MATCH_MP FINITE_IMAGE (el 0 l)))) THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `completion_fibre (k:A ring,m:A ring) I P`;
    `completion_fibre_hom (k:A ring,m:A ring) I P`;
    `adic_completion_abs (ring_of_integers (k:A ring)) P`;
    `theta_weil_unif (k:A ring) P`;
    `standard_local_character (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`;
    `product_topology (prime_fibre (k:A ring,m:A ring) I P)
       (\Q. adic_completion_field_topology (ring_of_integers m) Q)`;
    `IMAGE (\b:A. finite_adele_map (ring_of_integers k,k) I b (P:A->bool))
           c`] WEIL_HECKE_INERT) THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local; FORALL_IN_IMAGE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:tlhk_fib` THEN STRIP_TAC THEN
    MATCH_MP_TAC WEIL_FIBRE_INERT THEN EXISTS_TAC `Q:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`\b:A. finite_adele_map (ring_of_integers k,k) I b (P:A->bool)`;
    `c:A->bool`] TLHK_VSUM_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[theta_weil_ind]);;

(* The identities of WEIL_HECKE_SPLIT at a good prime P with two primes P1,  *)
(* P2 above it: the two functions f1, f2 at P, the sum over c, and the       *)
(* components at P of the local ideles of the uniformizer at P1 and P2.      *)
let TLHK_LOCAL_HECKE_SPLIT = prove
 (`!(k:A ring) (m:A ring) P P1 P2 c.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        P IN theta_weil_good (k,m) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2) /\
        c SUBSET ring_carrier(ring_of_integers k) /\
        (!y. y IN ring_carrier(ring_of_integers k)
             ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P)
        ==> ?f1 f2.
              weil_schwartz (theta_weil_local (k,m) P) f1 /\
              weil_schwartz (theta_weil_local (k,m) P) f2 /\
              (!y. vsum c
                    (\b. weil_pair (theta_weil_local (k,m) P)
                           (ring_mat2 (theta_weil_unif k P)
                              (finite_adele_map (ring_of_integers k,k) I b P)
                              (ring_0
                                (fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers k) P)))
                              (ring_1
                                (fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers k) P))),
                            semilocal_idele (k,m) I P
                              (theta_local_idele (k,m) P P1
                                 (theta_weil_unif k P)))
                           (theta_weil_ind (k,m) P) y) =
                   Cx(sqrt(&(ideal_norm (ring_of_integers k) P))) *
                   (theta_weil_ind (k,m) P y +
                    weil_pair (theta_weil_local (k,m) P)
                      (ring_matrix_1
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) P)),
                       ring_mul (completion_fibre (k,m) I P)
                         (semilocal_idele (k,m) I P
                            (theta_local_idele (k,m) P P1
                               (theta_weil_unif k P)))
                         (ring_inv (completion_fibre (k,m) I P)
                            (semilocal_idele (k,m) I P
                               (theta_local_idele (k,m) P P2
                                  (theta_weil_unif k P)))))
                      f1 y)) /\
              weil_pair (theta_weil_local (k,m) P)
                (ring_mat2
                   (ring_1
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                   (ring_0
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                   (ring_0
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                   (theta_weil_unif k P),
                 semilocal_idele (k,m) I P
                   (theta_local_idele (k,m) P P2 (theta_weil_unif k P)))
                (theta_weil_ind (k,m) P) =
              (\y. Cx(sqrt(&(ideal_norm (ring_of_integers k) P))) * f2 y) /\
              (!y. f1 y + f2 y = theta_weil_ind (k,m) P y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 l; el 3 l; el 5 l]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`; `P2:A->bool`;
    `theta_weil_unif (k:A ring) P`] WEIL_FIBRE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A->bool`] WEIL_FIBRE_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC(el 0 l) THEN ASSUME_TAC(el 1 l) THEN
    ASSUME_TAC(el 2 l) THEN ASSUME_TAC(el 3 l) THEN
    ASSUME_TAC(ISPEC
     `\b:A. finite_adele_map (ring_of_integers k,k) I b (P:A->bool)`
     (MATCH_MP FINITE_IMAGE (el 0 l)))) THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `completion_fibre (k:A ring,m:A ring) I P`;
    `completion_fibre_hom (k:A ring,m:A ring) I P`;
    `adic_completion_abs (ring_of_integers (k:A ring)) P`;
    `theta_weil_unif (k:A ring) P`;
    `standard_local_character (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`;
    `product_topology (prime_fibre (k:A ring,m:A ring) I P)
       (\Q. adic_completion_field_topology (ring_of_integers m) Q)`;
    `RESTRICTION (prime_fibre (k:A ring,m:A ring) I P)
       (\Q. if Q = P1
            then ring_1(fraction_ring
                         (adic_completion_ring (ring_of_integers m) Q))
            else ring_0(fraction_ring
                         (adic_completion_ring (ring_of_integers m) Q)))`;
    `IMAGE (\b:A. finite_adele_map (ring_of_integers k,k) I b (P:A->bool))
           c`] WEIL_HECKE_SPLIT) THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local; FORALL_IN_IMAGE; REAL_INV_INV] THEN
  MP_TAC(ISPECL
   [`\b:A. finite_adele_map (ring_of_integers k,k) I b (P:A->bool)`;
    `c:A->bool`] TLHK_VSUM_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY EXISTS_TAC [rand(concl(el 6 l)); rand(concl(el 7 l))] THEN
    REWRITE_TAC[theta_weil_ind] THEN
    REWRITE_TAC[el 5 l; el 6 l; el 7 l; el 8 l; el 9 l; el 10 l]));;

(* ========================================================================= *)
(* The Hecke clauses from identities at P: for pairs that act at P only,     *)
(* through local operators, a linear relation among the local functions      *)
(* gives the relation of the clause (the linearity of the local operator of  *)
(* the components of p, and the common factor of TLHK_EV_ACT_FACTOR).        *)
(* ========================================================================= *)

let TLHK_HECKE_INERT_FORMAL = prove
 (`!(k:A ring) (m:A ring) chi P par fam g h x (c:C->bool) GG HH qq.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (par,fam) IN theta_weil_space (k,m) /\
        (g,h) IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m) /\
        FINITE c /\
        (!b. b IN c
             ==> (GG b,HH b) IN theta_pairs (k,m) /\
                 (!par' fam'.
                     (par',fam') IN theta_weil_space (k,m)
                     ==> theta_weil_act (k,m) (GG b,HH b) (par',fam') =
                         (par',
                          (\P'. if P' = P
                                then weil_pair (theta_weil_local (k,m) P)
                                       (qq b) (fam' P)
                                else fam' P')))) /\
        (!y. fam P y +
             vsum c (\b. weil_pair (theta_weil_local (k,m) P) (qq b)
                           (fam P) y) = Cx(&0))
        ==> theta_weil_ev (k,m) (theta_weil_act (k,m) (g,h) (par,fam)) x +
            vsum c
             (\b. theta_weil_ev (k,m)
                    (theta_weil_act (k,m)
                       (theta_pair_mul (k,m) (g,h) (GG b,HH b)) (par,fam))
                    x) =
            Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`; `P:A->bool`;
    `par:(A->real)->complex#real#real`;
    `fam:(A->bool)->tlhk_fib->complex`; `g:tlhk_gl`; `h:tlhk_adele`;
    `x:tlhk_adele`] TLHK_EV_ACT_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b"))) THEN
  SUBGOAL_THEN
   `weil_schwartz (theta_weil_local (k,m) P)
      ((fam:(A->bool)->tlhk_fib->complex) P)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(par:(A->real)->complex#real#real,
       fam:(A->bool)->tlhk_fib->complex) IN theta_weil_space (k,m)` THEN
    REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:C. b IN c
          ==> weil_schwartz (theta_weil_local (k,m) P)
                (weil_pair (theta_weil_local (k,m) P)
                   ((qq:C->tlhk_loc^2^2#tlhk_fib) b)
                   ((fam:(A->bool)->tlhk_fib->complex) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC TLHK_ACT_SCHWARTZ THEN
    MAP_EVERY EXISTS_TAC
     [`chi:tlhk_adele->complex`; `par:(A->real)->complex#real#real`;
      `fam:(A->bool)->tlhk_fib->complex`; `(GG:C->tlhk_gl) b`;
      `(HH:C->tlhk_adele) b`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `(fam:(A->bool)->tlhk_fib->complex) P`) THEN
  REWRITE_TAC[ISPECL [`fam:(A->bool)->tlhk_fib->complex`; `P:A->bool`]
                TLHK_UPDATE_SAME] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `vsum c
     (\b:C. theta_weil_ev (k,m)
              (theta_weil_act (k,m)
                 (theta_pair_mul (k,m) (g:tlhk_gl,h:tlhk_adele)
                    ((GG:C->tlhk_gl) b,(HH:C->tlhk_adele) b))
                 (par:(A->real)->complex#real#real,
                  fam:(A->bool)->tlhk_fib->complex))
              (x:tlhk_adele)) =
    vsum c
     (\b. C0 *
          weil_pair (theta_weil_local (k,m) P)
            (ring_matrix_map (\a:tlhk_adele. SND a P) g,
             semilocal_idele (k,m) I P h)
            (weil_pair (theta_weil_local (k,m) P)
               ((qq:C->tlhk_loc^2^2#tlhk_fib) b) (fam P))
            (semilocal_idele (k,m) I P x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "b" (MP_TAC o SPECL
     [`(fam:(A->bool)->tlhk_fib->complex) P`; `(GG:C->tlhk_gl) b`;
      `(HH:C->tlhk_adele) b`; `(qq:C->tlhk_loc^2^2#tlhk_fib) b`]) THEN
    REWRITE_TAC[ISPECL [`fam:(A->bool)->tlhk_fib->complex`; `P:A->bool`]
                  TLHK_UPDATE_SAME] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB; COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TLHK_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `g:tlhk_gl`;
                 `h:tlhk_adele`] TPLC_PAIR_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `completion_fibre (k:A ring,m:A ring) I P`;
    `completion_fibre_hom (k:A ring,m:A ring) I P`;
    `adic_completion_abs (ring_of_integers (k:A ring)) P`;
    `theta_weil_unif (k:A ring) P`;
    `standard_local_character (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`;
    `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P),
        adic_completion_abs (ring_of_integers k) P,
        theta_weil_unif k P)
       (standard_local_character k P)`;
    `product_topology (prime_fibre (k:A ring,m:A ring) I P)
       (\Q. adic_completion_field_topology (ring_of_integers m) Q)`;
    `ring_matrix_map (\a:tlhk_adele. SND a (P:A->bool)) (g:tlhk_gl)`;
    `semilocal_idele (k:A ring,m:A ring) I P (h:tlhk_adele)`;
    `c:C->bool`;
    `\b:C. weil_pair (theta_weil_local (k:A ring,m:A ring) P)
             ((qq:C->tlhk_loc^2^2#tlhk_fib) b)
             ((fam:(A->bool)->tlhk_fib->complex) P)`;
    `(fam:(A->bool)->tlhk_fib->complex) P`]
   TLHK_WEIL_PAIR_ZERO_RELATION) THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local] THEN
  DISCH_THEN(MP_TAC o SPEC
   `semilocal_idele (k:A ring,m:A ring) I P (x:tlhk_adele)`) THEN
  REWRITE_TAC[]);;

let TLHK_HECKE_SPLIT_FORMAL = prove
 (`!(k:A ring) (m:A ring) chi P par fam g h x (c:C->bool)
    GG H1 q1 G2 H2 q2 G3 H3 q3 f1 f2 s.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (par,fam) IN theta_weil_space (k,m) /\
        (g,h) IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m) /\
        FINITE c /\
        (!b. b IN c
             ==> (GG b,H1) IN theta_pairs (k,m) /\
                 (!par' fam'.
                     (par',fam') IN theta_weil_space (k,m)
                     ==> theta_weil_act (k,m) (GG b,H1) (par',fam') =
                         (par',
                          (\P'. if P' = P
                                then weil_pair (theta_weil_local (k,m) P)
                                       (q1 b) (fam' P)
                                else fam' P')))) /\
        (G2,H2) IN theta_pairs (k,m) /\
        (!par' fam'.
            (par',fam') IN theta_weil_space (k,m)
            ==> theta_weil_act (k,m) (G2,H2) (par',fam') =
                (par',
                 (\P'. if P' = P
                       then weil_pair (theta_weil_local (k,m) P) q2 (fam' P)
                       else fam' P'))) /\
        (G3,H3) IN theta_pairs (k,m) /\
        (!par' fam'.
            (par',fam') IN theta_weil_space (k,m)
            ==> theta_weil_act (k,m) (G3,H3) (par',fam') =
                (par',
                 (\P'. if P' = P
                       then weil_pair (theta_weil_local (k,m) P) q3 (fam' P)
                       else fam' P'))) /\
        weil_schwartz (theta_weil_local (k,m) P) f1 /\
        weil_schwartz (theta_weil_local (k,m) P) f2 /\
        (!y. vsum c (\b. weil_pair (theta_weil_local (k,m) P) (q1 b)
                           (fam P) y) =
             s * (fam P y +
                  weil_pair (theta_weil_local (k,m) P) q3 f1 y)) /\
        weil_pair (theta_weil_local (k,m) P) q2 (fam P) = (\y. s * f2 y) /\
        (!y. f1 y + f2 y = fam P y)
        ==> vsum c
             (\b. theta_weil_ev (k,m)
                    (theta_weil_act (k,m)
                       (theta_pair_mul (k,m) (g,h) (GG b,H1)) (par,fam))
                    x) =
            s *
            (theta_weil_ev (k,m) (theta_weil_act (k,m) (g,h) (par,fam)) x +
             theta_weil_ev (k,m)
               (theta_weil_act (k,m) (theta_pair_mul (k,m) (g,h) (G3,H3))
                  (par,(\P'. if P' = P then f1 else fam P'))) x) /\
            theta_weil_ev (k,m)
              (theta_weil_act (k,m) (theta_pair_mul (k,m) (g,h) (G2,H2))
                 (par,fam)) x =
            s *
            theta_weil_ev (k,m)
              (theta_weil_act (k,m) (g,h)
                 (par,(\P'. if P' = P then f2 else fam P'))) x /\
            theta_weil_ev (k,m)
              (theta_weil_act (k,m) (g,h)
                 (par,(\P'. if P' = P then f1 else fam P'))) x +
            theta_weil_ev (k,m)
              (theta_weil_act (k,m) (g,h)
                 (par,(\P'. if P' = P then f2 else fam P'))) x =
            theta_weil_ev (k,m) (theta_weil_act (k,m) (g,h) (par,fam)) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`; `P:A->bool`;
    `par:(A->real)->complex#real#real`;
    `fam:(A->bool)->tlhk_fib->complex`; `g:tlhk_gl`; `h:tlhk_adele`;
    `x:tlhk_adele`] TLHK_EV_ACT_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b"))) THEN
  SUBGOAL_THEN
   `weil_schwartz (theta_weil_local (k,m) P)
      ((fam:(A->bool)->tlhk_fib->complex) P)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(par:(A->real)->complex#real#real,
       fam:(A->bool)->tlhk_fib->complex) IN theta_weil_space (k,m)` THEN
    REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:C. b IN c
          ==> weil_schwartz (theta_weil_local (k,m) P)
                (weil_pair (theta_weil_local (k,m) P)
                   ((q1:C->tlhk_loc^2^2#tlhk_fib) b)
                   ((fam:(A->bool)->tlhk_fib->complex) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC TLHK_ACT_SCHWARTZ THEN
    MAP_EVERY EXISTS_TAC
     [`chi:tlhk_adele->complex`; `par:(A->real)->complex#real#real`;
      `fam:(A->bool)->tlhk_fib->complex`; `(GG:C->tlhk_gl) b`;
      `H1:tlhk_adele`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(par:(A->real)->complex#real#real,
     (\P':A->bool. if P' = P then (f1:tlhk_fib->complex)
                   else (fam:(A->bool)->tlhk_fib->complex) P')) IN
    theta_weil_space (k,m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TLHK_SPACE_UPDATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `weil_schwartz (theta_weil_local (k,m) P)
      (weil_pair (theta_weil_local (k,m) P)
         (q3:tlhk_loc^2^2#tlhk_fib) (f1:tlhk_fib->complex))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TLHK_ACT_SCHWARTZ THEN
    MAP_EVERY EXISTS_TAC
     [`chi:tlhk_adele->complex`; `par:(A->real)->complex#real#real`;
      `\P':A->bool. if P' = P then (f1:tlhk_fib->complex)
                    else (fam:(A->bool)->tlhk_fib->complex) P'`;
      `G3:tlhk_gl`; `H3:tlhk_adele`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TLHK_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `g:tlhk_gl`;
                 `h:tlhk_adele`] TPLC_PAIR_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `gp = ring_matrix_map (\a:tlhk_adele. SND a (P:A->bool)) (g:tlhk_gl)` THEN
  ABBREV_TAC `hp = semilocal_idele (k:A ring,m:A ring) I P (h:tlhk_adele)` THEN
  ABBREV_TAC `y0 = semilocal_idele (k:A ring,m:A ring) I P (x:tlhk_adele)` THEN
  USE_THEN "a" (MP_TAC o SPEC `(fam:(A->bool)->tlhk_fib->complex) P`) THEN
  REWRITE_TAC[ISPECL [`fam:(A->bool)->tlhk_fib->complex`; `P:A->bool`]
                TLHK_UPDATE_SAME] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "a" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "b" (MP_TAC o SPECL
   [`f1:tlhk_fib->complex`; `G3:tlhk_gl`; `H3:tlhk_adele`;
    `q3:tlhk_loc^2^2#tlhk_fib`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "b" (MP_TAC o SPECL
   [`(fam:(A->bool)->tlhk_fib->complex) P`; `G2:tlhk_gl`; `H2:tlhk_adele`;
    `q2:tlhk_loc^2^2#tlhk_fib`]) THEN
  REWRITE_TAC[ISPECL [`fam:(A->bool)->tlhk_fib->complex`; `P:A->bool`]
                TLHK_UPDATE_SAME] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `vsum c
     (\b:C. theta_weil_ev (k,m)
              (theta_weil_act (k,m)
                 (theta_pair_mul (k,m) (g:tlhk_gl,h:tlhk_adele)
                    ((GG:C->tlhk_gl) b,H1:tlhk_adele))
                 (par:(A->real)->complex#real#real,
                  fam:(A->bool)->tlhk_fib->complex))
              (x:tlhk_adele)) =
    vsum c
     (\b. C0 *
          weil_pair (theta_weil_local (k,m) P) (gp,hp)
            (weil_pair (theta_weil_local (k,m) P)
               ((q1:C->tlhk_loc^2^2#tlhk_fib) b) (fam P))
            (y0:tlhk_fib))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "b" (MP_TAC o SPECL
     [`(fam:(A->bool)->tlhk_fib->complex) P`; `(GG:C->tlhk_gl) b`;
      `H1:tlhk_adele`; `(q1:C->tlhk_loc^2^2#tlhk_fib) b`]) THEN
    REWRITE_TAC[ISPECL [`fam:(A->bool)->tlhk_fib->complex`; `P:A->bool`]
                  TLHK_UPDATE_SAME] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `completion_fibre (k:A ring,m:A ring) I P`;
    `completion_fibre_hom (k:A ring,m:A ring) I P`;
    `adic_completion_abs (ring_of_integers (k:A ring)) P`;
    `theta_weil_unif (k:A ring) P`;
    `standard_local_character (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`;
    `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P),
        adic_completion_abs (ring_of_integers k) P,
        theta_weil_unif k P)
       (standard_local_character k P)`;
    `product_topology (prime_fibre (k:A ring,m:A ring) I P)
       (\Q. adic_completion_field_topology (ring_of_integers m) Q)`;
    `gp:tlhk_loc^2^2`; `hp:tlhk_fib`; `c:C->bool`;
    `\b:C. weil_pair (theta_weil_local (k:A ring,m:A ring) P)
             ((q1:C->tlhk_loc^2^2#tlhk_fib) b)
             ((fam:(A->bool)->tlhk_fib->complex) P)`;
    `(fam:(A->bool)->tlhk_fib->complex) P`;
    `weil_pair (theta_weil_local (k:A ring,m:A ring) P)
       (q3:tlhk_loc^2^2#tlhk_fib) (f1:tlhk_fib->complex)`;
    `s:complex`] TLHK_WEIL_PAIR_SUM_RELATION) THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local] THEN
  DISCH_THEN(MP_TAC o SPEC `y0:tlhk_fib`) THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `completion_fibre (k:A ring,m:A ring) I P`;
    `completion_fibre_hom (k:A ring,m:A ring) I P`;
    `adic_completion_abs (ring_of_integers (k:A ring)) P`;
    `theta_weil_unif (k:A ring) P`;
    `standard_local_character (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`;
    `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P),
        adic_completion_abs (ring_of_integers k) P,
        theta_weil_unif k P)
       (standard_local_character k P)`;
    `product_topology (prime_fibre (k:A ring,m:A ring) I P)
       (\Q. adic_completion_field_topology (ring_of_integers m) Q)`;
    `gp:tlhk_loc^2^2`; `hp:tlhk_fib`;
    `(fam:(A->bool)->tlhk_fib->complex) P`;
    `f1:tlhk_fib->complex`; `f2:tlhk_fib->complex`]
   TLHK_WEIL_PAIR_ADD_RELATION) THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local] THEN
  DISCH_THEN(MP_TAC o SPEC `y0:tlhk_fib`) THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `completion_fibre (k:A ring,m:A ring) I P`;
    `completion_fibre_hom (k:A ring,m:A ring) I P`;
    `adic_completion_abs (ring_of_integers (k:A ring)) P`;
    `theta_weil_unif (k:A ring) P`;
    `standard_local_character (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`;
    `additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P),
        adic_completion_abs (ring_of_integers k) P,
        theta_weil_unif k P)
       (standard_local_character k P)`;
    `product_topology (prime_fibre (k:A ring,m:A ring) I P)
       (\Q. adic_completion_field_topology (ring_of_integers m) Q)`;
    `gp:tlhk_loc^2^2`; `hp:tlhk_fib`] WEIL_PAIR_LINEAR) THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local] THEN
  DISCH_THEN(MP_TAC o SPECL [`s:complex`; `f2:tlhk_fib->complex`] o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* The clauses K11 and K10.                                                  *)
(* ========================================================================= *)

(* The common beginning of the two proofs: P is good, w is the uniformizer   *)
(* of the datum at P, v0 = (par0,fam0) is in the space with the indicator    *)
(* of the integers at P, and c is finite with images in the completion.      *)
let TLHK_SETUP_TAC : tactic =
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_order_hecke_character]) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THETA_WEIL_GOOD_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `chi:tlhk_adele->complex` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `w:tlhk_loc` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    rand(concl th) = `hecke_generator (k:A ring) P`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TLHK_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`]
    TLHK_VECTOR_IN_SPACE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[theta_weil_vector] THEN
  ABBREV_TAC `par0 = \v:A->real. (Cx(&0),(&1:real),(&1:real))` THEN
  ABBREV_TAC
   `fam0 = \P:A->bool. if P IN theta_weil_bad (k:A ring,m:A ring) chi
                       then theta_weil_char (k,m) chi P
                       else theta_weil_ind (k,m) P` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(fam0:(A->bool)->tlhk_fib->complex) P = theta_weil_ind (k,m) P`
  ASSUME_TAC THENL
   [EXPAND_TAC "fam0" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `c:A->bool`] WEIL_FIBRE_REPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th)));;

(* Statement: clause K11.                                                    *)
let THETA_WEIL_K11 = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> !P Q w c p x.
              prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN theta_weil_bad (k,m) chi) /\
              prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
              residue_degree (ring_of_integers k,ring_of_integers m) I Q =
              2 /\
              w IN ring_carrier
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P)) /\
              finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 w
                    (ring_0
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P)))
                    (ring_0
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P)))
                    (ring_1
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))))) =
              hecke_generator k P /\
              c SUBSET ring_carrier(ring_of_integers k) /\
              (!y. y IN ring_carrier(ring_of_integers k)
                   ==> ?!b. b IN c /\
                            ring_sub (ring_of_integers k) y b IN P) /\
              p IN theta_pairs (k,m) /\ x IN ring_carrier(adele_ring m)
              ==> theta_weil_ev (k,m)
                    (theta_weil_act (k,m) p (theta_weil_vector (k,m) chi))
                    x +
                  vsum c
                   (\b. theta_weil_ev (k,m)
                          (theta_weil_act (k,m)
                             (theta_pair_mul (k,m) p
                                (finite_gl_embedding k
                                   (local_gl_embedding (ring_of_integers k) P
                                      (ring_mat2 w
                                         (finite_adele_map
                                            (ring_of_integers k,k) I b P)
                                         (ring_0
                                           (fraction_ring
                                             (adic_completion_ring
                                               (ring_of_integers k) P)))
                                         (ring_inv
                                           (fraction_ring
                                             (adic_completion_ring
                                               (ring_of_integers k) P))
                                           w))),
                                 ring_1(adele_ring m)))
                             (theta_weil_vector (k,m) chi))
                          x) =
                  Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`P:A->bool`; `Q:A->bool`; `w:tlhk_loc`; `c:A->bool`;
    `p:tlhk_gl#tlhk_adele`; `x:tlhk_adele`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `p:tlhk_gl#tlhk_adele` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:tlhk_gl`
   (X_CHOOSE_THEN `h:tlhk_adele` SUBST_ALL_TAC)) THEN
  TLHK_SETUP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`; `P:A->bool`;
    `par0:(A->real)->complex#real#real`;
    `fam0:(A->bool)->tlhk_fib->complex`; `g:tlhk_gl`; `h:tlhk_adele`;
    `x:tlhk_adele`; `c:A->bool`;
    `\b:A. finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P
                (ring_mat2 (theta_weil_unif k P)
                   (finite_adele_map (ring_of_integers k,k) I b P)
                   (ring_0
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                   (ring_inv
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))
                     (theta_weil_unif k P))))`;
    `\b:A. ring_1(adele_ring (m:A ring))`;
    `\b:A. (ring_mat2 (theta_weil_unif k P)
              (finite_adele_map (ring_of_integers k,k) I b P)
              (ring_0
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P)))
              (ring_inv
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P))
                (theta_weil_unif k P)),
            ring_1(completion_fibre (k:A ring,m:A ring) I P))`]
   TLHK_HECKE_INERT_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `theta_weil_unif (k:A ring) P`;
      `finite_adele_map (ring_of_integers k,k) I (b:A) (P:A->bool)`]
     TLHK_HECKE_LOCAL_MATRICES) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TLHK_UNIT_PAIR_IN_THETA_PAIRS THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TLHK_ACT_MATRIX_ONE THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `Q:A->bool`;
                   `c:A->bool`] TLHK_LOCAL_HECKE_INERT) THEN
    ASM_REWRITE_TAC[]]);;

(* Statement: clause K10.                                                    *)
let THETA_WEIL_K10 = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi
        ==> !P P1 P2 w c.
              prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN theta_weil_bad (k,m) chi) /\
              prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
              prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
              ~(P1 = P2) /\
              w IN ring_carrier
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P)) /\
              finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                  (ring_mat2 w
                    (ring_0
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P)))
                    (ring_0
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P)))
                    (ring_1
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))))) =
              hecke_generator k P /\
              c SUBSET ring_carrier(ring_of_integers k) /\
              (!y. y IN ring_carrier(ring_of_integers k)
                   ==> ?!b. b IN c /\
                            ring_sub (ring_of_integers k) y b IN P)
              ==> ?v1 v2.
                    v1 IN theta_weil_space (k,m) /\
                    v2 IN theta_weil_space (k,m) /\
                    !p x. p IN theta_pairs (k,m) /\
                          x IN ring_carrier(adele_ring m)
                          ==> vsum c
                               (\b. theta_weil_ev (k,m)
                                      (theta_weil_act (k,m)
                                         (theta_pair_mul (k,m) p
                                            (finite_gl_embedding k
                                               (local_gl_embedding
                                                  (ring_of_integers k) P
                                                  (ring_mat2 w
                                                     (finite_adele_map
                                                        (ring_of_integers k,k)
                                                        I b P)
                                                     (ring_0
                                                       (fraction_ring
                                                         (adic_completion_ring
                                                           (ring_of_integers k)
                                                           P)))
                                                     (ring_1
                                                       (fraction_ring
                                                         (adic_completion_ring
                                                           (ring_of_integers k)
                                                           P))))),
                                             theta_local_idele (k,m) P P1 w))
                                         (theta_weil_vector (k,m) chi))
                                      x) =
                              Cx(sqrt(&(ideal_norm (ring_of_integers k) P))) *
                              (theta_weil_ev (k,m)
                                 (theta_weil_act (k,m) p
                                    (theta_weil_vector (k,m) chi))
                                 x +
                               theta_weil_ev (k,m)
                                 (theta_weil_act (k,m)
                                    (theta_pair_mul (k,m) p
                                       (ring_matrix_1(adele_ring k),
                                        ring_mul (adele_ring m)
                                          (theta_local_idele (k,m) P P1 w)
                                          (ring_inv (adele_ring m)
                                             (theta_local_idele (k,m) P P2
                                                w))))
                                    v1)
                                 x) /\
                              theta_weil_ev (k,m)
                                (theta_weil_act (k,m)
                                   (theta_pair_mul (k,m) p
                                      (finite_gl_embedding k
                                         (local_gl_embedding
                                            (ring_of_integers k) P
                                            (ring_mat2
                                               (ring_1
                                                 (fraction_ring
                                                   (adic_completion_ring
                                                     (ring_of_integers k) P)))
                                               (ring_0
                                                 (fraction_ring
                                                   (adic_completion_ring
                                                     (ring_of_integers k) P)))
                                               (ring_0
                                                 (fraction_ring
                                                   (adic_completion_ring
                                                     (ring_of_integers k) P)))
                                               w)),
                                       theta_local_idele (k,m) P P2 w))
                                   (theta_weil_vector (k,m) chi))
                                x =
                              Cx(sqrt(&(ideal_norm (ring_of_integers k) P))) *
                              theta_weil_ev (k,m) (theta_weil_act (k,m) p v2)
                                            x /\
                              theta_weil_ev (k,m) (theta_weil_act (k,m) p v1)
                                            x +
                              theta_weil_ev (k,m) (theta_weil_act (k,m) p v2)
                                            x =
                              theta_weil_ev (k,m)
                                (theta_weil_act (k,m) p
                                   (theta_weil_vector (k,m) chi))
                                x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`P:A->bool`; `P1:A->bool`; `P2:A->bool`; `w:tlhk_loc`; `c:A->bool`] THEN
  STRIP_TAC THEN TLHK_SETUP_TAC THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
        ==> ramification_index
              (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I Q =
            1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(P:A->bool) IN theta_weil_good (k,m)` THEN
    REWRITE_TAC[theta_weil_good; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                 `P1:A->bool`; `P2:A->bool`]
    TLHK_QUADRATIC_UNRAMIFIED_RESIDUE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ramification_index
      (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P1 = 1 /\
    ramification_index
      (ring_of_integers (k:A ring),ring_of_integers (m:A ring)) I P2 = 1`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`;
                 `P2:A->bool`; `c:A->bool`] TLHK_LOCAL_HECKE_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:tlhk_fib->complex`
   (X_CHOOSE_THEN `f2:tlhk_fib->complex` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`(par0:(A->real)->complex#real#real,
      (\P':A->bool. if P' = P then (f1:tlhk_fib->complex)
                    else (fam0:(A->bool)->tlhk_fib->complex) P'))`;
    `(par0:(A->real)->complex#real#real,
      (\P':A->bool. if P' = P then (f2:tlhk_fib->complex)
                    else (fam0:(A->bool)->tlhk_fib->complex) P'))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLHK_SPACE_UPDATE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLHK_SPACE_UPDATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:tlhk_gl#tlhk_adele`; `x:tlhk_adele`] THEN
  MP_TAC(ISPEC `p:tlhk_gl#tlhk_adele` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:tlhk_gl`
   (X_CHOOSE_THEN `h:tlhk_adele` SUBST_ALL_TAC)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring m)
      (theta_local_idele (k:A ring,m:A ring) P P1 (theta_weil_unif k P)) /\
    ring_unit (adele_ring m)
      (theta_local_idele (k:A ring,m:A ring) P P2 (theta_weil_unif k P)) /\
    idelic_norm (k,m) I
      (theta_local_idele (k:A ring,m:A ring) P P1 (theta_weil_unif k P)) =
    idelic_norm (k,m) I
      (theta_local_idele (k:A ring,m:A ring) P P2 (theta_weil_unif k P))`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[TLHK_THETA_LOCAL_IDELE_UNIT; TLHK_THETA_LOCAL_IDELE_NORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `chi:tlhk_adele->complex`; `P:A->bool`;
    `par0:(A->real)->complex#real#real`;
    `fam0:(A->bool)->tlhk_fib->complex`; `g:tlhk_gl`; `h:tlhk_adele`;
    `x:tlhk_adele`; `c:A->bool`;
    `\b:A. finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P
                (ring_mat2 (theta_weil_unif k P)
                   (finite_adele_map (ring_of_integers k,k) I b P)
                   (ring_0
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))
                   (ring_1
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P)))))`;
    `theta_local_idele (k:A ring,m:A ring) P P1 (theta_weil_unif k P)`;
    `\b:A. (ring_mat2 (theta_weil_unif k P)
              (finite_adele_map (ring_of_integers k,k) I b P)
              (ring_0
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P)))
              (ring_1
                (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P))),
            semilocal_idele (k:A ring,m:A ring) I P
              (theta_local_idele (k,m) P P1 (theta_weil_unif k P)))`;
    `finite_gl_embedding k
       (local_gl_embedding (ring_of_integers k) P
          (ring_mat2
             (ring_1
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))
             (ring_0
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))
             (ring_0
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P)))
             (theta_weil_unif (k:A ring) P)))`;
    `theta_local_idele (k:A ring,m:A ring) P P2 (theta_weil_unif k P)`;
    `(ring_mat2
        (ring_1
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (ring_0
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
        (theta_weil_unif (k:A ring) P),
      semilocal_idele (k:A ring,m:A ring) I P
        (theta_local_idele (k,m) P P2 (theta_weil_unif k P)))`;
    `ring_matrix_1(adele_ring (k:A ring)):tlhk_gl`;
    `ring_mul (adele_ring m)
       (theta_local_idele (k:A ring,m:A ring) P P1 (theta_weil_unif k P))
       (ring_inv (adele_ring m)
          (theta_local_idele (k,m) P P2 (theta_weil_unif k P)))`;
    `(ring_matrix_1
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
        :tlhk_loc^2^2,
      ring_mul (completion_fibre (k:A ring,m:A ring) I P)
        (semilocal_idele (k,m) I P
           (theta_local_idele (k,m) P P1 (theta_weil_unif k P)))
        (ring_inv (completion_fibre (k,m) I P)
           (semilocal_idele (k,m) I P
              (theta_local_idele (k,m) P P2 (theta_weil_unif k P)))))`;
    `f1:tlhk_fib->complex`; `f2:tlhk_fib->complex`;
    `Cx(sqrt(&(ideal_norm (ring_of_integers (k:A ring)) P)))`]
   TLHK_HECKE_SPLIT_FORMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `theta_weil_unif (k:A ring) P`;
    `ring_0(fraction_ring
             (adic_completion_ring (ring_of_integers (k:A ring)) P))`]
   TLHK_HECKE_LOCAL_MATRICES) THEN
  ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `theta_weil_unif (k:A ring) P`;
      `finite_adele_map (ring_of_integers k,k) I (b:A) (P:A->bool)`]
     TLHK_HECKE_LOCAL_MATRICES) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`;
        `ring_mat2 (theta_weil_unif k P)
           (finite_adele_map (ring_of_integers k,k) I (b:A) (P:A->bool))
           (ring_0
             (fraction_ring
               (adic_completion_ring (ring_of_integers (k:A ring)) P)))
           (ring_1
             (fraction_ring
               (adic_completion_ring (ring_of_integers k) P)))`]
       TLHK_LOCAL_PAIR_IN_THETA_PAIRS) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TLHK_ACT_MATRIX_IDELE THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `P:A->bool`; `P2:A->bool`;
      `ring_mat2
         (ring_1
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (ring_0
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (ring_0
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (theta_weil_unif (k:A ring) P)`]
     TLHK_LOCAL_PAIR_IN_THETA_PAIRS) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TLHK_ACT_MATRIX_IDELE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLHK_RATIO_PAIR_IN_THETA_PAIRS THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TLHK_ACT_UNIT_RATIO THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The end of the file: the abbreviations and the interface.                 *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "tlhk_adele";;
remove_type_abbrev "tlhk_gl";;
remove_type_abbrev "tlhk_loc";;
remove_type_abbrev "tlhk_fib";;

the_interface := thetalocalhecke_saved_interface;;
