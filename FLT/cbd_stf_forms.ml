(* ========================================================================= *)
(* Eigenvectors are forms of the level and split into class spaces (the      *)
(* Langlands-Tunnell theorem: cyclic base change for GL2 by a cuspidal       *)
(* simple trace formula).                                                    *)
(*                                                                           *)
(* Setting: k a number field; G = GL2 of the adeles of k; s0 a slab          *)
(* fundamental domain for GL2(k) in G; WM = weighted_measure k s0 md; xc a   *)
(* Hecke character with modulus md; CXI = cbd_cont_members k s0 xc, the      *)
(* continuous automorphic functions with central character xc that are       *)
(* square integrable on s0 and vanish off G, with the pairing                *)
(*   IP u v = the integral over WM of cnj(u x) * v x                         *)
(* (a definite inner product space); lev a level with bad set s; R(f) =      *)
(* conv_op k f; lu fa = cbd_level_unit k lev fa; flat f = spectrum_flat k md *)
(* f; CLS tb = cbd_class_space k s0 xc lev s (cbd_ktypes k) tb.              *)
(*                                                                           *)
(*  STF_EIGEN_FORM: for a test function f of the level that kills constant   *)
(*    terms and lam not 0, every v in CXI with R(f) v = lam v is a finite    *)
(*    sum of such eigenvectors each of which lies in a class space whose     *)
(*    K-type is in cbd_ktypes k.                                             *)
(*  STF_CLASS_ORTHOGONAL: two class spaces of the level (K-types in          *)
(*    cbd_ktypes k) are equal or orthogonal for IP.                          *)
(*  STF_CLASS_DISJOINT: two members of cbd_classes with a common member that *)
(*    is not 0 are equal.                                                    *)
(*  STF_EIGEN_CUSP: an eigenvector of S = OP(flat f) OP(f) on CXI for an     *)
(*    eigenvalue lam not 0 (f annihilated) is cuspidal, right invariant      *)
(*    under the level and an eigenvector of R(flat f * f).                   *)
(*  STF_CLASS_BASIS: for an annihilated test function f there is an          *)
(*    orthonormal family in CXI of eigenvectors of S for eigenvalues other   *)
(*    than 0 that spans every such eigenspace and whose members lie in class *)
(*    spaces on which the archimedean algebra does not act by 0.             *)
(*                                                                           *)
(* The proofs. The eigenspace E of R(f) in CXI for lam not 0 consists of     *)
(* cuspidal functions that are right invariant under the level (v = R(f) v / *)
(* lam), so the sup bound GPS_SUP_DOMAIN on s0 bounds its members by their   *)
(* L2 norms and Godement's lemma with the definiteness of CXI makes E finite *)
(* dimensional (STFF_EIGENSPACE_FINITE_DIMENSIONAL). On the space of the     *)
(* right invariant members of CXI the Hecke operators outside s and the      *)
(* operators R(h), h a test function of the level whose operator commutes    *)
(* with those of all test functions of the level, form a commuting family    *)
(* that is closed under adjoints up to scalars: the adjoint of a Hecke       *)
(* operator is a multiple of itself (GPS_HECKE_ADJOINT), the adjoint of R(h) *)
(* is R(flat h) (the tree), and flat h has the commutation property again    *)
(* (IPS_ADJOINT_PAIR_COMMUTE). The level units lu fa are such h              *)
(* (STA_LEVEL_UNIT_COMM). The family maps E into itself, so E has an         *)
(* orthonormal basis of joint eigenvectors (IPS_COMMUTING_NORMAL_EIGENBASIS  *)
(* of FLT/cbd_hs_findim.ml). A joint eigenvector e that is not 0 lies in a   *)
(* class space (STFF_JOINT_EIGEN_CLASS): the Hecke clause and the character  *)
(* of the archimedean algebra are the eigenvalues; some typed summand fa0 of *)
(* an element of the algebra does not kill e (otherwise R(f) e = 0:          *)
(* STFF_KILLED_GEN, the proof of STF_CLASS_KILLED for a function that need   *)
(* not be in a class space), and e, a multiple of R(lu                       *)
(* fa0) e, has the K-type of fa0 (STFF_CONV_OP_TYPED). This gives the strong *)
(* form STFF_EIGEN_BASIS of STF_EIGEN_FORM, and STF_CLASS_BASIS as the union *)
(* over lam of these bases for flat f * f (eigenspaces of the symmetric S    *)
(* for different eigenvalues are orthogonal). For STF_CLASS_ORTHOGONAL: if   *)
(* members v, v' of two class spaces are not orthogonal, the Hecke           *)
(* eigenvalues agree (GPS_HECKE_ADJOINT), the central clause gives the same  *)
(* b, the K-types agree on the compact groups (right translation is unitary: *)
(* the tree), and the characters of the algebra agree (R(flat(lu fa)) acts   *)
(* on a class space by the conjugate scalar: STF_STABLE, the adjoint         *)
(* identity and definiteness); a class space depends on these data only.     *)
(*                                                                           *)
(* The file loads FLT/cbd_stf_action.ml (it loads                            *)
(* FLT/cbd_stf_testfn.ml) and FLT/cbd_gps_class.ml. The file uses            *)
(* IPS_SPAN_VSUM, IPS_SPACE_SUBSPACE (FLT/cbd_hs_inner.ml);                  *)
(* IPS_COMMUTING_NORMAL_EIGENBASIS (FLT/cbd_hs_findim.ml); GPS_SUP_DOMAIN,   *)
(* ANN_KILLS (FLT/cbd_gps_decay.ml); GPS_DEFINITE, GPS_WEIGHTED_INTEGRAL,    *)
(* GPS_CONT_MEMBERS_IPS_SPACE, GPS_COSET_SYSTEM, GPS_HECKE_ADJOINT           *)
(* (FLT/cbd_gps_domain.ml); STF_OPERATOR_CONV_OP, STF_SPECTRAL               *)
(* (FLT/cbd_stf_operator.ml); ORB_DATA, ORB_VOLUME                           *)
(* (FLT/cbd_orb_characters.ml); STF_FLAT_TEST_FN, STF_CONVOLUTION_TEST_FN    *)
(* (FLT/cbd_stf_convolution.ml). Names: the five statements above have       *)
(* their names; general lemmas (first section) have library names; all       *)
(* other theorems begin with STFF_. No definition. The file pins the         *)
(* numeral priorities after its needs lines and restores the interface at    *)
(* its end.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 53 theorems of this file are kept.  *)

let cbd_stf_forms_saved_tie = !type_invention_error;;
(* The 17 needs lines of FLT/cbd_defs.ml that come before its Fourier        *)
(* file, in its order, then FLT/adele_glhaar.ml (it must be loaded           *)
(* BEFORE Autoformalization/fourier_transform.ml: it uses eta as a           *)
(* variable), then the definitions and the files on the trace formula.       *)
type_invention_error := false;;
needs "FLT/spectralcusp.ml";;
type_invention_error := false;;
needs "FLT/cuttrace.ml";;
type_invention_error := false;;
needs "FLT/unitfactor.ml";;
type_invention_error := false;;
needs "FLT/adelickernel.ml";;
needs "FLT/twistednormclass.ml";;
type_invention_error := false;;
needs "FLT/oddvanishing.ml";;
type_invention_error := false;;
needs "FLT/casimirshift.ml";;
type_invention_error := false;;
needs "FLT/archoccurs.ml";;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_analysis.ml";;
type_invention_error := false;;
needs "FLT/spectralleaves.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspops.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspfd.ml";;
type_invention_error := false;;
needs "FLT/ltlines.ml";;
type_invention_error := false;;
needs "FLT/cfunhaarint.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_defs.ml";;
type_invention_error := false;;
needs "FLT/archorbsplit.ml";;
type_invention_error := false;;
needs "FLT/archabel.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/cfuncompactop.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "FLT/funspanbasis.ml";;
needs "FLT/archsplitk3.ml";;
needs "FLT/adelicprincipalunit.ml";;
needs "FLT/spectralcuspintegral.ml";;
needs "FLT/cuspcyclic.ml";;
needs "FLT/spectralcuspliftconv.ml";;
needs "FLT/convbiisotypic.ml";;
needs "FLT/convlevelcore.ml";;
needs "FLT/convcomm.ml";;
(* IPS_SPAN_VSUM, IPS_SPACE_SUBSPACE.                                        *)
type_invention_error := false;;
needs "FLT/cbd_hs_inner.ml";;
(* IPS_COMMUTING_NORMAL_EIGENBASIS.                                          *)
type_invention_error := false;;
needs "FLT/cbd_hs_findim.ml";;
(* STF_FLAT_TEST_FN, STF_CONVOLUTION_TEST_FN.                                *)
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* GPS_DEFINITE, GPS_WEIGHTED_INTEGRAL, GPS_CONT_MEMBERS_IPS_SPACE,          *)
(* GPS_COSET_SYSTEM, GPS_HECKE_ADJOINT.                                      *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* ORB_DATA, ORB_VOLUME.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
(* GPS_SUP_DOMAIN, ANN_KILLS.                                                *)
type_invention_error := false;;
needs "FLT/cbd_gps_decay.ml";;
(* STF_OPERATOR_CONV_OP, STF_SPECTRAL.                                       *)
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
type_invention_error := true;;

let cbd_stf_forms_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Types of the adeles and of the infinite adeles of k:A ring (parsing only; *)
(* removed at the end of the file).                                          *)

new_type_abbrev("stff_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("stff_ia",`:(A->complex)->complex`);;

(* A statement of the files on Hilbert spaces, or a general lemma of this    *)
(* file, at the type of GL2 of the adeles.                                   *)

let stff_gta th = INST_TYPE [`:stff_ad^2^2`,`:A`] th;;

(* Variables of the statements at their types.                               *)

let stff_pt (n:string) = mk_var(n,`:stff_ad^2^2`);;
let stff_fn (n:string) = mk_var(n,`:stff_ad^2^2->complex`);;
let stff_s0 = `s0:stff_ad^2^2->bool`;;
let stff_xc = `xc:stff_ad->complex`;;
let stff_lev = `lev:stff_ad^2^2->bool`;;
let stff_top =
 `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
  :(stff_ad^2^2)topology`;;
let stff_grp =
 `general_linear_group(adele_ring (k:A ring)):(stff_ad^2^2)group`;;
let stff_haar =
 `(@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring k) (adele_topology k)) m)
  :(stff_ad^2^2)measure_space`;;
let stff_m0 =
 `restrict_measure
    (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
    (s0:stff_ad^2^2->bool)`;;
let stff_cxi = `cbd_cont_members (k:A ring) s0 xc`;;
let stff_ipl =
 `\(u:stff_ad^2^2->complex) (v:stff_ad^2^2->complex).
     measure_integral (weighted_measure (k:A ring) s0 md)
       (\x. cnj(u x) * v x)`;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Inner product spaces of complex functions (FLT/cfunspectral.ml):          *)
(* spans are monotone; if two operators commute and have adjoints, the       *)
(* adjoints commute; a commuting family of operators of a space that is      *)
(* closed under adjoints up to scalars has an orthonormal basis of joint     *)
(* eigenvectors in every finite dimensional subspace that it maps into       *)
(* itself; a union of orthonormal families that are orthogonal to each other *)
(* is orthonormal.                                                           *)
(* ------------------------------------------------------------------------- *)

(* Spans are monotone. This is IPS_SPAN_MONO of FLT/cbd_hs_inner.ml,         *)
(* proved here under a name of this file.                                    *)

let STFF_SPAN_MONO = prove
 (`!(v:(A->complex)->bool) w. v SUBSET w ==> ips_span v SUBSET ips_span w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; ips_span; IN_ELIM_THM] THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let IPS_ADJOINT_PAIR_COMMUTE = prove
 (`!(s:(A->complex)->bool) ip (ta:(A->complex)->(A->complex)) ta' tb tb'.
        ips_space s ip /\
        (!x. x IN s ==> ta x IN s /\ tb x IN s /\ ta' x IN s /\ tb' x IN s) /\
        (!x y. x IN s /\ y IN s ==> ip (ta x) y = ip x (ta' y)) /\
        (!x y. x IN s /\ y IN s ==> ip (tb x) y = ip x (tb' y)) /\
        (!x. x IN s ==> ta(tb x) = tb(ta x))
        ==> !x. x IN s ==> ta'(tb' x) = tb'(ta' x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "st")
   (CONJUNCTS_THEN2 (LABEL_TAC "aa") (CONJUNCTS_THEN2 (LABEL_TAC "ab")
     (LABEL_TAC "com"))))) THEN
  X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN
  USE_THEN "st" (MP_TAC o SPEC `x:A->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "st" (MP_TAC o SPEC
    `(tb':(A->complex)->(A->complex)) x`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "st" (MP_TAC o SPEC
    `(ta':(A->complex)->(A->complex)) x`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!y:A->complex.
       y IN s
       ==> ip y ((ta':(A->complex)->(A->complex)) (tb' x)):complex =
           ip y (tb' (ta' x))`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `y:A->complex` THEN DISCH_TAC THEN
    USE_THEN "st" (MP_TAC o SPEC `y:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "aa" (MP_TAC o SPECL
     [`y:A->complex`; `(tb':(A->complex)->(A->complex)) x`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ab" (MP_TAC o SPECL
     [`(ta:(A->complex)->(A->complex)) y`; `x:A->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ab" (MP_TAC o SPECL
     [`y:A->complex`; `(ta':(A->complex)->(A->complex)) x`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "aa" (MP_TAC o SPECL
     [`(tb:(A->complex)->(A->complex)) y`; `x:A->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "com" (MP_TAC o SPEC `y:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `dv:A->complex =
    \a. (ta':(A->complex)->(A->complex)) (tb' x) a - tb' (ta' x) a` THEN
  SUBGOAL_THEN `(dv:A->complex) IN s` ASSUME_TAC THENL
   [EXPAND_TAC "dv" THEN MATCH_MP_TAC IPS_SPACE_SUB THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(dv:A->complex) = (\a. Cx(&0))` MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [ips_space]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `dv:A->complex`;
      `(ta':(A->complex)->(A->complex)) (tb' (x:A->complex))`;
      `(tb':(A->complex)->(A->complex)) (ta' (x:A->complex))`]
     IPS_INNER_RSUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "eq" (MP_TAC o SPEC `dv:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_SUB_REFL];
    EXPAND_TAC "dv" THEN REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_0]]);;

let IPS_COMMUTING_NORMAL_EIGENBASIS_SUBSPACE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) (fam:((A->complex)->(A->complex))->bool).
        ips_space s ip /\ v SUBSET s /\
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v) /\
        ips_finite_dimensional v /\
        (!t. t IN fam
             ==> ips_linear s t /\ (!x. x IN v ==> t x IN v) /\
                 ?t' c. t' IN fam /\
                        !x y. x IN s /\ y IN s
                              ==> ip (t x) y = c * ip x (t' y)) /\
        (!t t' x. t IN fam /\ t' IN fam /\ x IN s ==> t(t' x) = t'(t x))
        ==> ?b. FINITE b /\ b SUBSET v /\ ips_orthonormal ip b /\
                ips_span b = v /\
                !e t. e IN b /\ t IN fam ==> ?c. t e = (\a. c * e a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "fam") (LABEL_TAC "com")))))))) THEN
  MATCH_MP_TAC IPS_COMMUTING_NORMAL_EIGENBASIS THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUBSPACE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `t:(A->complex)->(A->complex)` THEN DISCH_TAC THEN
    USE_THEN "fam" (MP_TAC o SPEC `t:(A->complex)->(A->complex)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ips_linear] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "add") (LABEL_TAC "mul")))
     (CONJUNCTS_THEN2 (LABEL_TAC "stab") MP_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `t':(A->complex)->(A->complex)`
     (X_CHOOSE_THEN `c:complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "adj")))) THEN
    USE_THEN "sub" (ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "stab" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "add" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "mul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC
       [`t':(A->complex)->(A->complex)`; `c:complex`] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN USE_THEN "adj" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN USE_THEN "com" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "sub" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let IPS_ORTHONORMAL_UNIONS = prove
 (`!(ip:(A->complex)->(A->complex)->complex) (l:K->bool)
    (b:K->(A->complex)->bool).
        (!i. i IN l ==> ips_orthonormal ip (b i)) /\
        (!i j e e'. i IN l /\ j IN l /\ ~(i = j) /\ e IN b i /\ e' IN b j
                    ==> ip e e' = Cx(&0))
        ==> ips_orthonormal ip (UNIONS {b i | i IN l})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_orthonormal] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "on") (LABEL_TAC "og")) THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`e:A->complex`; `e':A->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `(e:A->complex) = e'` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
    USE_THEN "on" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`e:A->complex`; `e:A->complex`]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(i:K) = j` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "on" (MP_TAC o SPEC `j:K`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`e:A->complex`; `e':A->complex`]) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "og" (MP_TAC o SPECL
       [`i:K`; `j:K`; `e:A->complex`; `e':A->complex`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC]]]);;

(* ------------------------------------------------------------------------- *)
(* A linear subspace of L2 of a finite measure space whose members are       *)
(* bounded almost everywhere by a constant times their L2 norm, and in which *)
(* a function that vanishes almost everywhere is 0, is finite dimensional:   *)
(* Godement's lemma (LP_FINITE_DIMENSIONAL_AND_FINRANK_LE_OF_FORALL_AE_NORM_ *)
(* LE_MUL_NORM of FLT/measurelp2.ml) gives a finite subset that spans        *)
(* up to null sets.                                                          *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_SUBSPACE_FINITE_DIMENSIONAL = prove
 (`!(m:A measure_space) (v:(A->complex)->bool) c.
        measure_carrier m IN measure_finite m /\
        v SUBSET measure_lp m (&2) /\
        (\x. Cx(&0)) IN v /\
        (!f h. f IN v /\ h IN v ==> (\x. f x + h x) IN v) /\
        (!a f. f IN v ==> (\x. a * f x) IN v) /\
        (!f. f IN v
             ==> measure_ae m
                   (\x. norm(f x) <= c * measure_lnorm m (&2) f)) /\
        (!f. f IN v /\ measure_ae m (\x. f x = Cx(&0))
             ==> f = (\x. Cx(&0)))
        ==> ips_finite_dimensional v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "z") (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 (LABEL_TAC "bd")
       (LABEL_TAC "def"))))))) THEN
  MP_TAC(ISPECL [`m:A measure_space`; `v:(A->complex)->bool`; `c:real`]
    LP_FINITE_DIMENSIONAL_AND_FINRANK_LE_OF_FORALL_AE_NORM_LE_MUL_NORM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "add" ACCEPT_TAC; USE_THEN "mul" ACCEPT_TAC;
      USE_THEN "bd" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:(A->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bsv")
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "gs") (K ALL_TAC)))))) THEN
  REWRITE_TAC[ips_finite_dimensional] THEN
  EXISTS_TAC `bs:(A->complex)->bool` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "bsv" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; ips_span; IN_ELIM_THM] THEN
    X_GEN_TAC `f:A->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `cf:num->complex`
     (X_CHOOSE_THEN `gf:num->A->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MP_TAC(ISPECL
     [`v:(A->complex)->bool`; `1..p`;
      `\(i:num) (a:A). (cf:num->complex) i * (gf:num->A->complex) i a`]
     COMPLEX_FUNCTION_SUBSPACE_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "z" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "add" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "mul" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "bsv" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:A->complex` THEN DISCH_TAC THEN
  USE_THEN "gs" (MP_TAC o SPEC `f:A->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(A->complex)->complex` (LABEL_TAC "ae")) THEN
  SUBGOAL_THEN
   `(f:A->complex) =
    (\a. vsum bs (\h. (u:(A->complex)->complex) h * h a))`
  SUBST1_TAC THENL
   [ALL_TAC; MATCH_MP_TAC IPS_SPAN_VSUM THEN FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `(\a. vsum bs (\i. (\(h:A->complex) (a:A).
        (u:(A->complex)->complex) h * h a) i a)) IN
    (v:(A->complex)->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC COMPLEX_FUNCTION_SUBSPACE_VSUM THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "z" ACCEPT_TAC; USE_THEN "add" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "mul" MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "bsv" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\a. (f:A->complex) a +
         --Cx(&1) * vsum bs (\h. (u:(A->complex)->complex) h * h a)) IN
    (v:(A->complex)->bool)`
  ASSUME_TAC THENL
   [USE_THEN "add" (MP_TAC o SPECL
     [`f:A->complex`;
      `\a:A. --Cx(&1) *
             vsum bs (\h:A->complex.
                (u:(A->complex)->complex) h * h a)`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "mul" (MP_TAC o SPECL
       [`--Cx(&1)`;
        `\a:A. vsum bs (\h:A->complex.
                (u:(A->complex)->complex) h * h a)`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "def" (MP_TAC o SPEC
   `\a. (f:A->complex) a +
        --Cx(&1) * vsum bs (\h. (u:(A->complex)->complex) h * h a)`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_AE_MONO THEN
    EXISTS_TAC
     `\x. (f:A->complex) x =
          vsum bs (\h. (u:(A->complex)->complex) h * h x)` THEN
    CONJ_TAC THENL [USE_THEN "ae" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC COMPLEX_RING;
    DISCH_THEN(fun th ->
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
      MP_TAC(AP_THM th `a:A`)) THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Eigenvalues of eigenvectors that are not orthogonal. If an operator is    *)
(* adjoint to a multiple of itself, two eigenvectors with a nonzero pairing  *)
(* have the same eigenvalue.                                                 *)
(* ------------------------------------------------------------------------- *)

let IPS_ADJOINT_SCALAR_EIGENVALUES_EQ = prove
 (`!(s:(A->complex)->bool) ip (t:(A->complex)->(A->complex)) c p q x y.
        ips_space s ip /\
        (!u w. u IN s /\ w IN s ==> ip (t u) w = c * ip u (t w)) /\
        x IN s /\ y IN s /\
        t x = (\a. p * x a) /\ t y = (\a. q * y a) /\
        ~(ip x y = Cx(&0))
        ==> p = q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC (el 0 l) THEN LABEL_TAC "adj" (el 1 l) THEN
    ASSUME_TAC (el 2 l) THEN ASSUME_TAC (el 3 l) THEN
    LABEL_TAC "tx" (el 4 l) THEN LABEL_TAC "ty" (el 5 l) THEN
    LABEL_TAC "nz" (el 6 l)) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [ips_space] th) in
    LABEL_TAC "rmul" (el 5 l) THEN LABEL_TAC "def" (el 7 l)) THEN
  SUBGOAL_THEN
   `~((ip:(A->complex)->(A->complex)->complex) y y = Cx(&0))`
  (LABEL_TAC "ny") THENL
   [DISCH_TAC THEN
    REMOVE_THEN "def" (MP_TAC o SPEC `y:A->complex`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    REMOVE_THEN "nz" MP_TAC THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `x:A->complex`] IPS_INNER_ZERO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "adj" (MP_TAC o SPECL [`x:A->complex`; `y:A->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "tx" SUBST1_TAC THEN USE_THEN "ty" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `p:complex`; `x:A->complex`; `y:A->complex`] IPS_INNER_LMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "rmul" (MP_TAC o SPECL
   [`q:complex`; `x:A->complex`; `y:A->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(LABEL_TAC "e1") THEN
  USE_THEN "adj" (MP_TAC o SPECL [`y:A->complex`; `y:A->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "ty" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `q:complex`; `y:A->complex`; `y:A->complex`] IPS_INNER_LMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "rmul" (MP_TAC o SPECL
   [`q:complex`; `y:A->complex`; `y:A->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(LABEL_TAC "e2") THEN
  GEN_REWRITE_TAC I [GSYM CNJ_INJ] THEN
  USE_THEN "ny" MP_TAC THEN USE_THEN "nz" MP_TAC THEN
  USE_THEN "e1" MP_TAC THEN USE_THEN "e2" MP_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

(* If ta has the adjoint ta', acts on a subspace w by the scalar q, and ta'  *)
(* maps w into itself, then ta' acts on w by cnj q (definiteness), so an     *)
(* eigenvector of ta with a nonzero pairing with a member of w has the       *)
(* eigenvalue q.                                                             *)

let IPS_ADJOINT_EIGENVALUES_EQ_ON_SUBSPACE = prove
 (`!(s:(A->complex)->bool) ip (w:(A->complex)->bool)
    (ta:(A->complex)->(A->complex)) ta' p q x y.
        ips_space s ip /\ w SUBSET s /\
        (!u v. u IN w /\ v IN w ==> (\a. u a + v a) IN w) /\
        (!c u. u IN w ==> (\a. c * u a) IN w) /\
        (!u. u IN w ==> ta' u IN w) /\
        (!u v. u IN s /\ v IN s ==> ip (ta u) v = ip u (ta' v)) /\
        (!u. u IN w ==> ta u = (\a. q * u a)) /\
        x IN s /\ ta x = (\a. p * x a) /\ y IN w /\ ~(ip x y = Cx(&0))
        ==> p = q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC (el 0 l) THEN
    LABEL_TAC "ws" (GEN_REWRITE_RULE I [SUBSET] (el 1 l)) THEN
    LABEL_TAC "wadd" (el 2 l) THEN LABEL_TAC "wmul" (el 3 l) THEN
    LABEL_TAC "wt" (el 4 l) THEN LABEL_TAC "adj" (el 5 l) THEN
    LABEL_TAC "tw" (el 6 l) THEN ASSUME_TAC (el 7 l) THEN
    LABEL_TAC "tx" (el 8 l) THEN ASSUME_TAC (el 9 l) THEN
    LABEL_TAC "nz" (el 10 l)) THEN
  FIRST_ASSUM(fun th ->
    let l = CONJUNCTS(GEN_REWRITE_RULE I [ips_space] th) in
    LABEL_TAC "radd" (el 4 l) THEN LABEL_TAC "rmul" (el 5 l) THEN
    LABEL_TAC "def" (el 7 l)) THEN
  SUBGOAL_THEN `(y:A->complex) IN s` ASSUME_TAC THENL
   [USE_THEN "ws" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ta':(A->complex)->(A->complex)) y IN w /\ ta' y IN s`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [USE_THEN "wt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ws" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `dv:A->complex =
    \a. (ta':(A->complex)->(A->complex)) y a + (--(cnj q)) * y a` THEN
  SUBGOAL_THEN `(dv:A->complex) IN w /\ dv IN s` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [EXPAND_TAC "dv" THEN USE_THEN "wadd" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ETA_AX] THEN USE_THEN "wmul" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ws" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\a. (--(cnj q)) * (y:A->complex) a) IN s` ASSUME_TAC THENL
   [USE_THEN "ws" MATCH_MP_TAC THEN USE_THEN "wmul" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* the pairing of a member z of w with dv is 0 *)
  SUBGOAL_THEN
   `!z:A->complex. z IN w ==> ip z (dv:A->complex) = Cx(&0)`
  (LABEL_TAC "zd") THENL
   [X_GEN_TAC `z:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:A->complex) IN s` ASSUME_TAC THENL
     [USE_THEN "ws" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "dv" THEN
    USE_THEN "radd" (MP_TAC o SPECL
     [`z:A->complex`; `(ta':(A->complex)->(A->complex)) y`;
      `\a. (--(cnj q)) * (y:A->complex) a`]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rmul" (MP_TAC o SPECL
     [`--(cnj q)`; `z:A->complex`; `y:A->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "adj" (MP_TAC o SPECL [`z:A->complex`; `y:A->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "tw" (MP_TAC o SPEC `z:A->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `q:complex`; `z:A->complex`; `y:A->complex`] IPS_INNER_LMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  (* so dv = 0, that is, ta' y = cnj q * y *)
  SUBGOAL_THEN `(dv:A->complex) = (\a. Cx(&0))` MP_TAC THENL
   [REMOVE_THEN "def" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "zd" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "dv" THEN REWRITE_TAC[FUN_EQ_THM] THEN
  DISCH_THEN(LABEL_TAC "ty") THEN
  SUBGOAL_THEN
   `(ta':(A->complex)->(A->complex)) y = (\a. cnj q * y a)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `a:A` THEN
    USE_THEN "ty" (MP_TAC o SPEC `a:A`) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "adj" (MP_TAC o SPECL [`x:A->complex`; `y:A->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `p:complex`; `x:A->complex`; `y:A->complex`] IPS_INNER_LMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "rmul" (MP_TAC o SPECL
   [`cnj q`; `x:A->complex`; `y:A->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM CNJ_INJ] THEN
  USE_THEN "nz" MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* If the integral of cnj u * w is not 0, neither u nor w is the zero        *)
(* function.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_CNJ_MUL_NONZERO = prove
 (`!(m:B measure_space) (u:B->complex) w.
        ~(measure_integral m (\x. cnj(u x) * w x) = Cx(&0))
        ==> ~(u = (\x. Cx(&0))) /\ ~(w = (\x. Cx(&0)))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `(a ==> c) /\ (b ==> c) ==> ~c ==> ~a /\ ~b`) THEN
  CONJ_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

(* ========================================================================= *)
(* The continuous members and the operators on them.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A continuous member in the forms in which the statements on kernels and   *)
(* operators take it; compact support in the form of the tree (the closure   *)
(* of the support is compact).                                               *)
(* ------------------------------------------------------------------------- *)

let STFF_CONT_MEMBER = prove
 (`!(k:A ring) s0 xc (v:stff_ad^2^2->complex).
        v IN cbd_cont_members k s0 xc
        ==> is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc v /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) v /\
            v IN measure_lp
                   (restrict_measure
                     (@m. haar_measure (general_linear_group(adele_ring k))
                            (general_linear_topology (adele_ring k)
                                                     (adele_topology k)) m)
                     s0) (&2) /\
            (!x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
                 ==> v x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_cont_members; cont_member_submodule; member_submodule;
              automorphic_function; is_ls_xi_function; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let STFF_COMPACT_SUPPORT_CLOSURE = prove
 (`!(k:A ring) (h:stff_ad^2^2->complex).
        number_field k /\
        (?cpt. compact_in
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 cpt /\
               !pt. ~(pt IN cpt) ==> h pt = Cx(&0))
        ==> compact_in
              (general_linear_topology (adele_ring k) (adele_topology k))
              (general_linear_topology (adele_ring k) (adele_topology k)
               closure_of
               {x | x IN topspace(general_linear_topology (adele_ring k)
                                    (adele_topology k)) /\
                    ~(h x = Cx(&0))})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:stff_ad^2^2->bool` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `cpt:stff_ad^2^2->bool` THEN
  ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
  MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* conv_op of a continuous function with compact support is additive on the  *)
(* continuous functions, and a linear operator of the continuous members.    *)
(* ------------------------------------------------------------------------- *)

let STFF_CONV_OP_ADD = prove
 (`!(k:A ring) (h:stff_ad^2^2->complex) u w.
        number_field k /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) h /\
        (?cpt. compact_in
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 cpt /\
               !pt. ~(pt IN cpt) ==> h pt = Cx(&0)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) u /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) w
        ==> conv_op k h (\a. u a + w a) =
            (\a. conv_op k h u a + conv_op k h w a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `cpt:stff_ad^2^2->bool` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  SUBGOAL_THEN
   `!(q:stff_ad^2^2->complex) gx.
       continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) q /\
       gx IN group_carrier(general_linear_group(adele_ring (k:A ring)))
       ==> measure_integrable
             (@m. haar_measure (general_linear_group(adele_ring k))
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) m)
             (\y. q(group_mul (general_linear_group(adele_ring k)) gx y) *
                  (h:stff_ad^2^2->complex) y)`
  (LABEL_TAC "int") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [stff_grp; stff_top; stff_haar; stff_fn "h"; stff_fn "q";
      `cpt:stff_ad^2^2->bool`; stff_pt "gx"]
     HAAR_MEASURE_CONVOLUTION_INTEGRAND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; conv_op] THEN X_GEN_TAC (stff_pt "gx") THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID] THEN
  REWRITE_TAC[right_convolution; COMPLEX_ADD_RDISTRIB] THEN
  MP_TAC(ISPECL
   [stff_haar;
    `\y. (u:stff_ad^2^2->complex)
           (group_mul (general_linear_group(adele_ring (k:A ring))) gx y) *
         (h:stff_ad^2^2->complex) y`;
    `\y. (w:stff_ad^2^2->complex)
           (group_mul (general_linear_group(adele_ring (k:A ring))) gx y) *
         (h:stff_ad^2^2->complex) y`]
   MEASURE_INTEGRAL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "int" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

let STFF_CONV_OP_LINEAR = prove
 (`!(k:A ring) alpha beta s0 xc md (h:stff_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) h /\
        (?cpt. compact_in
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 cpt /\
               !pt. ~(pt IN cpt) ==> h pt = Cx(&0))
        ==> ips_linear (cbd_cont_members k s0 xc) (conv_op k h)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[ips_linear] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC (stff_fn "x") THEN DISCH_TAC THEN
    MATCH_MP_TAC STF_CONV_OP_CONT_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [stff_fn "x"; stff_fn "y"] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFF_CONT_MEMBER)) THEN
    MATCH_MP_TAC STFF_CONV_OP_ADD THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:complex`; stff_fn "x"] THEN DISCH_TAC THEN
    MATCH_ACCEPT_TAC STA_CONV_OP_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The continuous members that are right invariant under a set lev: with the *)
(* pairing of L2 of the weighted measure a definite inner product space      *)
(* (a subspace of the continuous members: GPS_CONT_MEMBERS_IPS_SPACE).       *)
(* ------------------------------------------------------------------------- *)

let STFF_RINV_IPS_SPACE = prove
 (`!(k:A ring) alpha beta s0 xc md (lev:stff_ad^2^2->bool).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc
        ==> ips_space
              {u | u IN cbd_cont_members k s0 xc /\
                   !x y. x IN group_carrier
                                (general_linear_group(adele_ring k)) /\
                         y IN lev
                         ==> u(ring_matrix_mul (adele_ring k) x y) = u x}
              (\u v. measure_integral (weighted_measure k s0 md)
                       (\x. cnj(u x) * v x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; stff_s0; stff_xc]
    GPSC_CONT_MEMBERS_SUBSPACE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m0")
   (CONJUNCTS_THEN2 (LABEL_TAC "madd") (LABEL_TAC "mmul"))) THEN
  MATCH_MP_TAC(stff_gta IPS_SPACE_SUBSPACE) THEN
  EXISTS_TAC `cbd_cont_members (k:A ring) s0 xc` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPS_CONT_MEMBERS_IPS_SPACE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[];
    USE_THEN "m0" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [stff_fn "u"; stff_fn "w"] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "madd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:complex`; stff_fn "u"] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "mmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The pairing of L2 of the weighted measure as an integral over the slab    *)
(* domain (GPS_WEIGHTED_INTEGRAL), and the adjoint of conv_op of a test      *)
(* function on the continuous members: conv_op of its flat, in both          *)
(* directions (ADJOINT_RIGHT_CONV_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION of   *)
(* FLT/spectralcuspadj.ml and the symmetry of the pairing).                  *)
(* ------------------------------------------------------------------------- *)

let STFF_PAIRING = prove
 (`!(k:A ring) alpha beta s0 md (u:stff_ad^2^2->complex) v.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0
        ==> measure_integral (weighted_measure k s0 md)
              (\x. cnj(u x) * v x) =
            measure_integral
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0)
              (\x. v x * cnj(u x) *
                   Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                      --md))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; `md:real`;
    `\x:stff_ad^2^2. cnj((u:stff_ad^2^2->complex) x) *
                     (v:stff_ad^2^2->complex) x`]
   GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let STFF_CONV_OP_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md s lev s1 (h:stff_ad^2^2->complex) u w.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 h /\
        u IN cbd_cont_members k s0 xc /\ w IN cbd_cont_members k s0 xc
        ==> measure_integral (weighted_measure k s0 md)
              (\x. cnj(conv_op k h u x) * w x) =
            measure_integral (weighted_measure k s0 md)
              (\x. cnj(u x) * conv_op k (spectrum_flat k md h) w x) /\
            measure_integral (weighted_measure k s0 md)
              (\x. cnj(conv_op k (spectrum_flat k md h) u x) * w x) =
            measure_integral (weighted_measure k s0 md)
              (\x. cnj(u x) * conv_op k h w x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s1:(A->bool)->bool`; stff_fn "h"]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev;
                 `s1:(A->bool)->bool`; `md:real`; stff_fn "h"]
    STF_FLAT_TEST_FN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s1:(A->bool)->bool`;
                 `spectrum_flat (k:A ring) md (h:stff_ad^2^2->complex)`]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  (* the identity of the tree, in the pairing of the weighted measure *)
  SUBGOAL_THEN
   `!(a:stff_ad^2^2->complex) b.
       a IN cbd_cont_members k s0 xc /\ b IN cbd_cont_members k s0 xc
       ==> measure_integral (weighted_measure (k:A ring) s0 md)
             (\x. cnj(conv_op k (spectrum_flat k md h) a x) * b x) =
           measure_integral (weighted_measure k s0 md)
             (\x. cnj(a x) * conv_op k h b x)`
  (LABEL_TAC "core") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN
     (STRIP_ASSUME_TAC o MATCH_MP STFF_CONT_MEMBER)) THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0;
                   `md:real`] STFF_PAIRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
                GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
                GEN_REWRITE_RULE I [hecke_character]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
      stff_fn "b"; stff_fn "a"; stff_fn "h"]
     ADJOINT_RIGHT_CONV_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC STFF_COMPACT_SUPPORT_CLOSURE THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC; USE_THEN "core" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  (* the first identity by the symmetry of the pairing *)
  SUBGOAL_THEN
   `conv_op (k:A ring) (h:stff_ad^2^2->complex) u IN
    cbd_cont_members k s0 xc /\
    conv_op k (spectrum_flat k md h) w IN cbd_cont_members k s0 xc`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC STF_CONV_OP_CONT_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc;
                 `md:real`] GPS_CONT_MEMBERS_IPS_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ips_space] THEN
  DISCH_THEN(LABEL_TAC "sym" o el 3 o CONJUNCTS) THEN
  USE_THEN "sym" (MP_TAC o SPECL
   [stff_fn "w"; `conv_op (k:A ring) (h:stff_ad^2^2->complex) u`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sym" (MP_TAC o SPECL
   [`conv_op (k:A ring) (spectrum_flat k md (h:stff_ad^2^2->complex)) w`;
    stff_fn "u"]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  USE_THEN "core" (MP_TAC o SPECL [stff_fn "w"; stff_fn "u"]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* The operators of the commuting family on the right invariant continuous   *)
(* members: the Hecke operators are linear; conv_op of a test function of    *)
(* the level keeps the continuous members and makes them right invariant;    *)
(* conv_op of a level unit commutes with conv_op of every test function of   *)
(* the level (STA_LEVEL_UNIT_COMM); if conv_op of a test function h          *)
(* commutes with conv_op of every test function of the level on the right    *)
(* invariant continuous members, so does conv_op of the flat of h (the       *)
(* adjoints of commuting operators commute).                                 *)
(* ------------------------------------------------------------------------- *)

let STFF_HECKE_OP_LINEAR = prove
 (`!(k:A ring) pr reps (u:stff_ad^2^2->complex) w c.
        cbd_hecke_op k pr reps (\a. u a + w a) =
        (\a. cbd_hecke_op k pr reps u a + cbd_hecke_op k pr reps w a) /\
        cbd_hecke_op k pr reps (\a. c * u a) =
        (\a. c * cbd_hecke_op k pr reps u a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_hecke_op; FUN_EQ_THM] THEN
  CONJ_TAC THEN X_GEN_TAC (stff_pt "gx") THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RZERO; VSUM_ADD_NUMSEG] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG]);;

let STFF_CONV_OP_RINV_MEMBER = prove
 (`!(k:A ring) alpha beta s0 xc md s lev s1 (h:stff_ad^2^2->complex) u.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 h /\
        u IN cbd_cont_members k s0 xc
        ==> conv_op k h u IN cbd_cont_members k s0 xc /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN lev
                   ==> conv_op k h u (ring_matrix_mul (adele_ring k) x y) =
                       conv_op k h u x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s1:(A->bool)->bool`; stff_fn "h"]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STF_CONV_OP_CONT_MEMBER THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC STF_CONV_OP_INVARIANT THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev]
        STF_LEVEL_FACTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MATCH_MP_TAC STF_TEST_FN_BI_INVARIANT THEN
      MAP_EVERY EXISTS_TAC [`cbd_ktypes (k:A ring)`; `s1:(A->bool)->bool`] THEN
      ASM_REWRITE_TAC[]]]);;

let STFF_LEVEL_UNIT_COMMUTES = prove
 (`!(k:A ring) s lev s1 fa (h':stff_ad^2^2->complex) u.
        number_field k /\ cbd_level k s lev /\
        fa IN cbd_arch_algebra k (cbd_ktypes k) /\
        cbd_test_fn k (cbd_ktypes k) lev s1 h' /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) u
        ==> conv_op k (cbd_level_unit k lev fa) (conv_op k h' u) =
            conv_op k h' (conv_op k (cbd_level_unit k lev fa) u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC (stff_pt "gx") THEN
  ASM_CASES_TAC
   `(gx:stff_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THENL
   [MATCH_MP_TAC STA_LEVEL_UNIT_COMM THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `s1:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[conv_op]]);;

(* The space of the right invariant continuous members (a term for the       *)
(* proofs).                                                                  *)

let stff_rinv =
 `{u | u IN cbd_cont_members (k:A ring) s0 xc /\
       !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
             y IN (lev:stff_ad^2^2->bool)
             ==> u(ring_matrix_mul (adele_ring k) x y) = u x}`;;

let STFF_FLAT_COMMUTES = prove
 (`!(k:A ring) alpha beta s0 xc md s lev (h:stff_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s h /\
        (!s1 h' u.
            cbd_test_fn k (cbd_ktypes k) lev s1 h' /\
            u IN cbd_cont_members k s0 xc /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN lev
                   ==> u(ring_matrix_mul (adele_ring k) x y) = u x)
            ==> conv_op k h (conv_op k h' u) = conv_op k h' (conv_op k h u))
        ==> !s1 h' u.
              cbd_test_fn k (cbd_ktypes k) lev s1 h' /\
              u IN cbd_cont_members k s0 xc /\
              (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                     y IN lev
                     ==> u(ring_matrix_mul (adele_ring k) x y) = u x)
              ==> conv_op k (spectrum_flat k md h) (conv_op k h' u) =
                  conv_op k h' (conv_op k (spectrum_flat k md h) u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5]) THEN
    LABEL_TAC "hc" (el 6 l)) THEN
  MAP_EVERY X_GEN_TAC
   [`s1:(A->bool)->bool`; stff_fn "h'"; stff_fn "u"] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "ur"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev;
                 `s:(A->bool)->bool`; `md:real`; stff_fn "h"]
    STF_FLAT_TEST_FN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev;
                 `s1:(A->bool)->bool`; `md:real`; stff_fn "h'"]
    STF_FLAT_TEST_FN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [stff_rinv; stff_ipl;
    `conv_op (k:A ring) (h:stff_ad^2^2->complex)`;
    `conv_op (k:A ring) (spectrum_flat k md (h:stff_ad^2^2->complex))`;
    `conv_op (k:A ring) (spectrum_flat k md (h':stff_ad^2^2->complex))`;
    `conv_op (k:A ring) (h':stff_ad^2^2->complex)`]
   IPS_ADJOINT_PAIR_COMMUTE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC STFF_RINV_IPS_SPACE THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC (stff_fn "a") THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC STFF_CONV_OP_RINV_MEMBER THEN
        MAP_EVERY EXISTS_TAC
         [`alpha:real`; `beta:real`; `md:real`; `s:(A->bool)->bool`;
          `s:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC STFF_CONV_OP_RINV_MEMBER THEN
        MAP_EVERY EXISTS_TAC
         [`alpha:real`; `beta:real`; `md:real`; `s:(A->bool)->bool`;
          `s1:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC STFF_CONV_OP_RINV_MEMBER THEN
        MAP_EVERY EXISTS_TAC
         [`alpha:real`; `beta:real`; `md:real`; `s:(A->bool)->bool`;
          `s:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC STFF_CONV_OP_RINV_MEMBER THEN
        MAP_EVERY EXISTS_TAC
         [`alpha:real`; `beta:real`; `md:real`; `s:(A->bool)->bool`;
          `s1:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [stff_fn "a"; stff_fn "b"] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
        `s:(A->bool)->bool`; stff_lev; `s:(A->bool)->bool`; stff_fn "h";
        stff_fn "a"; stff_fn "b"] STFF_CONV_OP_ADJOINT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [stff_fn "a"; stff_fn "b"] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
        `s:(A->bool)->bool`; stff_lev; `s1:(A->bool)->bool`; stff_fn "h'";
        stff_fn "a"; stff_fn "b"] STFF_CONV_OP_ADJOINT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      ALL_TAC] THEN
    X_GEN_TAC (stff_fn "a") THEN STRIP_TAC THEN
    USE_THEN "hc" MATCH_MP_TAC THEN
    EXISTS_TAC `s1:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC (stff_fn "u")) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "ur" ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC]]);;

(* ========================================================================= *)
(* Functions on which the archimedean algebra acts through a character.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_ARCH_FACTOR and STF_CLASS_KILLED for a function that need not   *)
(* lie in a class space: all that their proofs use of a member is that it is *)
(* continuous, vanishes off GL2 of the adeles, and that the archimedean      *)
(* algebra acts on it by a character cht. The proofs are those of            *)
(* FLT/cbd_stf_testfn.ml (Fubini for the Haar measure; the text from         *)
(* the Haar measures on is copied). The two theorems are the instances at a  *)
(* member of a class space (STF_CLASS_SPACE_MEMBER).                         *)
(* ------------------------------------------------------------------------- *)

let STFF_ARCH_FACTOR_GEN = prove
 (`!(k:A ring) cht s1 fs (v:stff_ad^2^2->complex).
     number_field k /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),
        euclidean) v /\
     (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
           ==> v gx = Cx(&0)) /\
     (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
           ==> cbd_arch_conv k fa v = (\gx. cht fa * v gx))
     ==> ?t. !f fa ffn.
                is_unit_factorization k s1 f fa ffn fs /\
                fa IN cbd_arch_algebra k (cbd_ktypes k)
                ==> !x. x IN group_carrier(general_linear_group(adele_ring k))
                        ==> conv_op k f v x = cht fa * t x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cls")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_HAAR_FUBINI) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `mf:(((A->bool)->(num->A->bool)#
     (num->A->bool)->bool)^2^2)measure_space` (X_CHOOSE_THEN `c:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fub")))))))) THEN
  EXISTS_TAC
   `\x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2. Cx c *
       measure_integral (mf:(((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)^2^2)measure_space)
      (\b. (v:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
             (ring_matrix_mul (adele_ring k) x (finite_gl_embedding k b)) *
           (if !p. prime_ideal (ring_of_integers k) p /\ ~(p =
             {ring_0(ring_of_integers k)}) /\ ~(p IN s1)
                   ==> (lambda i j. (b$i$j) p) IN local_integral_set k p
            then cproduct s1
                  (\p.
                    (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                      complex) p
                         (lambda i j. (b$i$j) p))
            else Cx(&0)))` THEN
  MAP_EVERY X_GEN_TAC
   [`f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
       `fa:((A->complex)->complex)^2^2->complex`;
         `ffn:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2->complex`]
           THEN
  STRIP_TAC THEN X_GEN_TAC `x:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `f:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`; `ffn:((A->bool)->(num->A->bool)#
      (num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
   STF_UNIT_FACT_CONTINUOUS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
       STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring k):((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
       `general_linear_topology (adele_ring k) (adele_topology
         k):((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `(@m. haar_measure (general_linear_group(adele_ring k))
      (general_linear_topology (adele_ring k) (adele_topology k))
        m):((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)measure_space`;
            `f:(((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
                `v:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
                    complex`;
    `cpt:(((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
        `x:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   HAAR_MEASURE_CONVOLUTION_INTEGRAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "u4")
     (CONJUNCTS_THEN2 (LABEL_TAC "u5") (LABEL_TAC "u6")))))) THEN
  (* Fubini for the integrand of conv_op k f v at x. *)
  USE_THEN "fub" (MP_TAC o SPEC
   `\y:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
       (v:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
           complex)(group_mul (general_linear_group(adele_ring k)) x y) * f y`)
             THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[conv_op; right_convolution] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(i1:complex) = a * i2 ==> c * i1 = a * c * i2`) THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2` THEN
    DISCH_TAC THEN
  SUBGOAL_THEN `finite_gl_embedding (k:A ring) (b:((A->bool)->(num->A->bool)#
    (num->A->bool)->bool)^2^2) IN group_carrier
      (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ADELE_GL2_EMBEDDINGS_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)) IN group_carrier
          (general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (arch_haar_gl2 (k:A ring))
     (\a:((A->complex)->complex)^2^2. (ffn:((A->bool)->(num->A->bool)#
       (num->A->bool)->bool)^2^2->complex) b *
          ((v:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
             (ring_matrix_mul (adele_ring k)
               (ring_matrix_mul (adele_ring k) x (finite_gl_embedding k b))
               (arch_gl_embedding k a)) * fa a))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:((A->complex)->complex)^2^2`;
      `b:((A->bool)->(num->A->bool)# (num->A->bool)->bool)^2^2`]
      ADELE_GL2_PAIR_EMBEDDINGS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)))) THEN
    USE_THEN "u6" (MP_TAC o SPEC
     `(lambda i j.
       ((a:((A->complex)->complex)^2^2)$i$j,(b:((A->bool)->(num->A->bool)#
         (num->A->bool)->bool)^2^2)$i$j)):(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_MATRIX_PAIR_COMPONENTS] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `x:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `finite_gl_embedding (k:A ring) (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2)`;
      `arch_gl_embedding (k:A ring) (a:((A->complex)->complex)^2^2)`]
     GENERAL_LINEAR_GROUP_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  USE_THEN "cls" (MP_TAC o SPEC `fa:((A->complex)->complex)^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM
   `ring_matrix_mul (adele_ring (k:A ring)) (x:(((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
      (finite_gl_embedding k (b:((A->bool)->(num->A->bool)#
        (num->A->bool)->bool)^2^2))`) THEN
  REWRITE_TAC[cbd_arch_conv] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(p:complex) = q ==> p * a * w = a * w * q`) THEN
  COND_CASES_TAC THENL
   [REMOVE_THEN "u4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "u5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; GSYM CONJ_ASSOC]]);;

let STFF_KILLED_GEN = prove
 (`!(k:A ring) lev s1 f (v:stff_ad^2^2->complex).
     number_field k /\
     cbd_test_fn k (cbd_ktypes k) lev s1 f /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),
        euclidean) v /\
     (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
           ==> v gx = Cx(&0)) /\
     (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
           ==> cbd_arch_conv k fa v = (\gx. Cx(&0)))
     ==> conv_op k f v = (\x. Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  UNDISCH_TAC
   `cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1
      (f:stff_ad^2^2->complex)` THEN
  REWRITE_TAC[cbd_test_fn] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
    `fj:num->stff_ad^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "pure") SUBST1_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `fj:num->stff_ad^2^2->complex`; stff_fn "v"]
   STF_CONV_OP_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pure" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC (stff_pt "x") THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC
   `(x:stff_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THENL
   [ALL_TAC; ASM_REWRITE_TAC[conv_op]] THEN
  USE_THEN "pure" (MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`fa:stff_ia^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\fa:stff_ia^2^2->complex. Cx(&0)`; `s1:(A->bool)->bool`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    stff_fn "v"] STFF_ARCH_FACTOR_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:stff_ad^2^2->complex` (MP_TAC o SPECL
   [`(fj:num->stff_ad^2^2->complex) j`; `fa:stff_ia^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`]))
  THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC (stff_pt "x")) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO]);;

(* ========================================================================= *)
(* K-types.                                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* conv_op of a function h = fa (x) ffn on GL2 of the adeles whose           *)
(* archimedean factor fa has the type of a character chi of cbd_ktypes k     *)
(* produces functions of the K-type chi: substitute y -> c^-1 * y in the     *)
(* integral over y of v(g * c * y) * h y (the Haar measure is left           *)
(* invariant, h(c^-1 * y) = chi w c * h y by STA_TYPED_ADELIC_LEFT).         *)
(* The K-type passes to scalar multiples.                                    *)
(* ------------------------------------------------------------------------- *)

let STFF_CONV_OP_TYPED = prove
 (`!(k:A ring) chi fa ffn (h:stff_ad^2^2->complex) v w.
        number_field k /\ chi IN cbd_ktypes k /\
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> h x = fa(ring_matrix_map FST x) *
                       ffn(ring_matrix_map SND x)) /\
        w IN infinite_places k
        ==> has_arch_character_at0 k w (chi w) (conv_op k h v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_arch_character_at0] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`c:complex^2^2`; stff_pt "gx"] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:complex^2^2) IN arch_row_isometry0 (k:A ring) w`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    ARCH_ROW_ISOMETRY0_ADJUGATE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:complex^2^2`]
    STA_ARCH_INCL_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`; `w:A->real`;
    `c:complex^2^2`] STA_WEIGHT_TYPE_ADJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ca:complex^2^2 =
    ring_mat2 ((c:complex^2^2)$2$2) (--(c$1$2)) (--(c$2$1)) (c$1$1)` THEN
  DISCH_THEN(LABEL_TAC "w1") THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`; `w:A->real`;
    `ca:complex^2^2`] STA_WEIGHT_TYPE_ADJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "w2")] THEN
  ABBREV_TAC `cg:stff_ad^2^2 = arch_gl_incl_at (k:A ring) w c` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:(A->real)->complex^2^2->complex`;
    `fa:stff_ia^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    stff_fn "h"] STA_TYPED_ADELIC_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`w:A->real`; `ca:complex^2^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hl") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_HAAR_ADELE_GL2) THEN
  SUBGOAL_THEN
   `group_inv (general_linear_group(adele_ring (k:A ring)))
      (cg:stff_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix_mul (adele_ring k) (gx:stff_ad^2^2) cg IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[conv_op; right_convolution] THEN
  MP_TAC(ISPECL
   [stff_grp; stff_top; stff_haar;
    `\x. (v:stff_ad^2^2->complex)
           (group_mul (general_linear_group(adele_ring (k:A ring)))
              (ring_matrix_mul (adele_ring k) (gx:stff_ad^2^2) cg) x) *
         (h:stff_ad^2^2->complex) x`;
    `group_inv (general_linear_group(adele_ring (k:A ring)))
       (cg:stff_ad^2^2)`]
   STF_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stff_pt "x") THEN DISCH_TAC THEN
  REWRITE_TAC[STA_GL_MUL] THEN
  USE_THEN "hl" (MP_TAC o SPEC (stff_pt "x")) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_mul (adele_ring k) (gx:stff_ad^2^2) (cg:stff_ad^2^2))
      (ring_matrix_mul (adele_ring k)
         (group_inv (general_linear_group(adele_ring k)) cg)
         (x:stff_ad^2^2)) =
    ring_matrix_mul (adele_ring k) gx x`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM STA_GL_MUL] THEN
    MATCH_MP_TAC(GROUP_RULE
     `group_mul G (group_mul G a c)
        (group_mul G (group_inv G c) x) = group_mul G a x:A`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "w1" MP_TAC THEN USE_THEN "w2" MP_TAC THEN
  CONV_TAC COMPLEX_RING);;

let STFF_ARCH_CHARACTER_LMUL = prove
 (`!(k:A ring) w chw (u:stff_ad^2^2->complex) c.
        has_arch_character_at0 k w chw u
        ==> has_arch_character_at0 k w chw (\x. c * u x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_arch_character_at0] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP th)) THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Membership in a class space.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The converse of GPS_CLASS_MEMBER: a continuous member that is cuspidal,   *)
(* right invariant under the level, an eigenfunction of a Hecke coset system *)
(* at every prime outside s and of the archimedean algebra, with a K-type,   *)
(* lies in the class space of the table made of its eigenvalues (the clause  *)
(* on the centre holds with b pr = N(pr) * xc(det(hecke_generator k pr)) by  *)
(* the central character). The twelve clauses one by one, as in              *)
(* GPSC_CLASS_SPACE_ZERO.                                                    *)
(* ------------------------------------------------------------------------- *)

let STFF_CLASS_INTRO = prove
 (`!(k:A ring) s0 xc s lev nn a chi cht reps (v:stff_ad^2^2->complex).
        number_field k /\ hecke_character k xc /\ cbd_level k s lev /\
        v IN cbd_cont_members k s0 xc /\
        cuspidal_fn (general_linear_group(adele_ring k))
          (measure_scale
            (inv(measure_value
                  (@m. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) m)
                  (adelic_box k
                    (@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree (subfield_generated k {},k) I)
                           w))))
            (restrict_measure
              (@m. haar_measure (ring_additive_group(adele_ring k))
                     (adele_topology k) m)
              (adelic_box k
                (@w. free_basis (integer_ring,ring_of_integers k)
                       (ring_of_int k)
                       (extension_degree (subfield_generated k {},k) I)
                       w))))
          (\t. ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                         (ring_1(adele_ring k))) v /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> v(ring_matrix_mul (adele_ring k) x y) = v x) /\
        (!pr. prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
              ~(pr IN s)
              ==> hecke_coset_system (general_linear_group(adele_ring k)) lev
                    (hecke_generator k pr)
                    (0..ideal_norm (ring_of_integers k) pr) (reps pr) /\
                  cbd_hecke_op k pr (reps pr) v = (\x. a pr * v x)) /\
        (!w. w IN infinite_places k
             ==> has_arch_character_at0 k w (chi w) v) /\
        (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
              ==> cbd_arch_conv k fa v = (\gx. cht fa * v gx))
        ==> v IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                   ((nn,a,
                     (\pr. Cx(&(ideal_norm (ring_of_integers k) pr)) *
                           xc(ring_matrix_det (adele_ring k)
                                (hecke_generator k pr)))),
                    chi,cht)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "nf" (el 0 l) THEN LABEL_TAC "hc" (el 1 l) THEN
    LABEL_TAC "lv" (el 2 l) THEN LABEL_TAC "vm" (el 3 l) THEN
    LABEL_TAC "vc" (el 4 l) THEN LABEL_TAC "vr" (el 5 l) THEN
    LABEL_TAC "vh" (el 6 l) THEN LABEL_TAC "vk" (el 7 l) THEN
    LABEL_TAC "va" (el 8 l)) THEN
  USE_THEN "lv" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[cbd_level] th) in
    LABEL_TAC "sg" (el 0 ths) THEN LABEL_TAC "op" (el 2 ths) THEN
    LABEL_TAC "fs" (el 3 ths)) THEN
  USE_THEN "hc" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[HECKE_CHARACTER; UNIT_GROUP;
                                     IN_ELIM_THM] th) in
    LABEL_TAC "h1" (el 0 ths) THEN LABEL_TAC "h2" (el 1 ths)) THEN
  USE_THEN "vm" (fun th ->
    let ths = CONJUNCTS(REWRITE_RULE[cbd_cont_members; cont_member_submodule;
                                     member_submodule; IN_ELIM_THM] th) in
    LABEL_TAC "za" (el 0 ths) THEN LABEL_TAC "zc" (el 1 ths) THEN
    LABEL_TAC "z0" (el 2 ths)) THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "h2" ACCEPT_TAC;
    USE_THEN "h1" ACCEPT_TAC;
    USE_THEN "fs" ACCEPT_TAC;
    USE_THEN "z0" ACCEPT_TAC;
    (* 5: the cusp form *)
    REWRITE_TAC[adelic_cusp_form] THEN CONJ_TAC THENL
     [USE_THEN "za" ACCEPT_TAC;
      USE_THEN "vc" (ACCEPT_TAC o REWRITE_RULE[cuspidal_fn])];
    (* 6: smoothness, with the level as the open set *)
    EXISTS_TAC stff_lev THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM GPSC_FINITE_ADELIC_GL_SUBGROUP] THEN
      USE_THEN "op" ACCEPT_TAC;
      MATCH_MP_TAC IN_SUBGROUP_ID THEN USE_THEN "sg" ACCEPT_TAC;
      USE_THEN "vr" ACCEPT_TAC];
    (* 7, 8 *)
    USE_THEN "zc" ACCEPT_TAC;
    USE_THEN "vr" ACCEPT_TAC;
    (* 9: the Hecke clause *)
    X_GEN_TAC `pr:A->bool` THEN STRIP_TAC THEN
    USE_THEN "vh" (MP_TAC o SPEC `pr:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[hecke_coset_system] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "heq")) THEN
    EXISTS_TAC `(reps:(A->bool)->num->stff_ad^2^2) pr` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC (stff_pt "gx") THEN DISCH_TAC THEN
    REMOVE_THEN "heq" (MP_TAC o C AP_THM (stff_pt "gx")) THEN
    ASM_REWRITE_TAC[cbd_hecke_op];
    (* 10: the clause on the centre *)
    MAP_EVERY X_GEN_TAC [`pr:A->bool`; stff_pt "gx"] THEN STRIP_TAC THEN
    USE_THEN "za" (MP_TAC o SPECL
     [`ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k pr)`;
      stff_pt "gx"] o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[automorphic_function]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`]
      NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr)) = Cx(&0))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    SPEC_TAC(`Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr))`,
             `nc:complex`) THEN
    GEN_TAC THEN CONV_TAC COMPLEX_FIELD;
    (* 11, 12 *)
    USE_THEN "vk" ACCEPT_TAC;
    USE_THEN "va" ACCEPT_TAC]);;

(* ========================================================================= *)
(* The eigenspaces of a test function that kills constant terms.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An eigenvector of conv_op k f in the continuous members for an eigenvalue *)
(* lam other than 0 is cuspidal (f kills constant terms) and right invariant *)
(* under the level (f is bi-invariant): v = conv_op k f v / lam.             *)
(* ------------------------------------------------------------------------- *)

let STFF_EIGEN_CUSP_RINV = prove
 (`!(k:A ring) s0 xc s lev s1 f lam (v:stff_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        cbd_kills_constant_terms k xc f /\
        v IN cbd_cont_members k s0 xc /\ ~(lam = Cx(&0)) /\
        conv_op k f v = (\x. lam * v x)
        ==> cuspidal_fn (general_linear_group(adele_ring k))
              (measure_scale
                (inv(measure_value
                      (@m. haar_measure (ring_additive_group(adele_ring k))
                             (adele_topology k) m)
                      (adelic_box k
                        (@w. free_basis (integer_ring,ring_of_integers k)
                               (ring_of_int k)
                               (extension_degree
                                 (subfield_generated k {},k) I) w))))
                (restrict_measure
                  (@m. haar_measure (ring_additive_group(adele_ring k))
                         (adele_topology k) m)
                  (adelic_box k
                    (@w. free_basis (integer_ring,ring_of_integers k)
                           (ring_of_int k)
                           (extension_degree
                             (subfield_generated k {},k) I) w))))
              (\t. ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                             (ring_1(adele_ring k))) v /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN lev
                   ==> v(ring_matrix_mul (adele_ring k) x y) = v x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5]) THEN
    LABEL_TAC "eig" (el 6 l)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFF_CONT_MEMBER) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC (stff_fn "v") o
      GEN_REWRITE_RULE I [cbd_kills_constant_terms]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "eig" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[cuspidal_fn; constant_term;
                MEASURE_INTEGRAL_COMPLEX_LMUL_GEN; COMPLEX_ENTIRE] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; stff_lev; stff_fn "f"; stff_fn "v"]
      STF_CONV_OP_INVARIANT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev]
          STF_LEVEL_FACTS) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MATCH_MP_TAC STF_TEST_FN_BI_INVARIANT THEN
        MAP_EVERY EXISTS_TAC
         [`cbd_ktypes (k:A ring)`; `s1:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "eig" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL]]]);;

(* ------------------------------------------------------------------------- *)
(* The eigenspace is finite dimensional: its members are bounded on the slab *)
(* domain by a constant times their L2 norm (GPS_SUP_DOMAIN for the cuspidal *)
(* v = conv_op k f v / lam; measure data and the volume from ORB_DATA,       *)
(* ORB_VOLUME), the slab domain has finite measure, and a continuous member  *)
(* that vanishes almost everywhere on it is 0 (GPS_DEFINITE):                *)
(* MEASURE_LP_2_SUBSPACE_FINITE_DIMENSIONAL.                                 *)
(* ------------------------------------------------------------------------- *)

let STFF_EIGENSPACE_FINITE_DIMENSIONAL = prove
 (`!(k:A ring) alpha beta s0 xc md s lev s1 f lam.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        cbd_kills_constant_terms k xc f /\ ~(lam = Cx(&0))
        ==> ips_finite_dimensional
              (ips_eigenspace (cbd_cont_members k s0 xc) (conv_op k f) lam)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* measure data of the ideles (ORB_DATA) and the volume (ORB_VOLUME) *)
  MP_TAC(ISPEC `k:A ring` ORB_DATA) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[cbd_measure_data; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`al:real`; `be:real`; `sd:stff_ad^2^2->bool`;
    `nuz:(stff_ad)measure_space`; `omega:stff_ad->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `cbd_measure_data (k:A ring) alpha beta s0 nuz omega`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[cbd_measure_data]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0;
    `nuz:(stff_ad)measure_space`; `omega:stff_ad->bool`] ORB_VOLUME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s1:(A->bool)->bool`; stff_fn "f"]
    STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s1:(A->bool)->bool`; stff_fn "f"]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0;
    `nuz:(stff_ad)measure_space`; `omega:stff_ad->bool`; stff_xc;
    stff_fn "f"] GPS_SUP_DOMAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "sup")) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0]
    GPSC_SLAB_DOMAIN_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") (LABEL_TAC "fin")) THEN
  MP_TAC(ISPECL
   [stff_cxi; stff_ipl; `conv_op (k:A ring) (f:stff_ad^2^2->complex)`;
    `lam:complex`] IPS_EIGENSPACE_SUBSPACE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GPS_CONT_MEMBERS_IPS_SPACE THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC STFF_CONV_OP_LINEAR THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "es")
   (CONJUNCTS_THEN2 (LABEL_TAC "e0")
     (CONJUNCTS_THEN2 (LABEL_TAC "eadd") (LABEL_TAC "emul")))) THEN
  MATCH_MP_TAC(stff_gta MEASURE_LP_2_SUBSPACE_FINITE_DIMENSIONAL) THEN
  MAP_EVERY EXISTS_TAC [stff_m0; `bd / norm(lam:complex)`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "fin" ACCEPT_TAC;
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC (stff_fn "v") THEN DISCH_TAC THEN
    USE_THEN "es" (MP_TAC o SPEC (stff_fn "v") o
                   GEN_REWRITE_RULE I [SUBSET]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP STFF_CONT_MEMBER) THEN SIMP_TAC[];
    USE_THEN "e0" ACCEPT_TAC;
    USE_THEN "eadd" ACCEPT_TAC;
    USE_THEN "emul" ACCEPT_TAC;
    (* the bound *)
    X_GEN_TAC (stff_fn "v") THEN
    REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eig")) THEN
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC (stff_pt "gx") THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
      `s1:(A->bool)->bool`; stff_fn "f"; `lam:complex`; stff_fn "v"]
     STFF_EIGEN_CUSP_RINV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFF_CONT_MEMBER) THEN
    MATCH_MP_TAC GPSC_REAL_LE_DIV_MUL THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_NZ] THEN
    USE_THEN "sup" (MP_TAC o SPECL [stff_fn "v"; stff_pt "gx"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "eig" (fun th -> REWRITE_TAC[th; COMPLEX_NORM_MUL]);
    (* definiteness *)
    X_GEN_TAC (stff_fn "v") THEN
    REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc;
                   stff_fn "v"] GPS_DEFINITE) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Joint eigenvectors lie in class spaces.                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The level unit is additive in its archimedean factor; an eigenvector of   *)
(* conv_op of the level unit of fa is an eigenvector of the archimedean      *)
(* convolution with fa (STF_LEVEL_UNIT: on the right invariant continuous    *)
(* functions the first is a positive constant times the second).             *)
(* ------------------------------------------------------------------------- *)

let STFF_LEVEL_UNIT_VSUM = prove
 (`!(k:A ring) lev (m:num) (faj:num->stff_ia^2^2->complex).
        cbd_level_unit k lev (\x. vsum {j | j < m} (\j. faj j x)) =
        (\gx. vsum {j | j < m} (\j. cbd_level_unit k lev (faj j) gx))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level_unit; FUN_EQ_THM] THEN
  X_GEN_TAC (stff_pt "gx") THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]);;

let STFF_LEVEL_UNIT_ARCH = prove
 (`!(k:A ring) s lev.
        number_field k /\ cbd_level k s lev
        ==> ?c0. ~(c0 = Cx(&0)) /\
                 !fa (e:stff_ad^2^2->complex) cv.
                    fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                    continuous_map
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k),
                       euclidean) e /\
                    (!x. ~(x IN group_carrier
                                  (general_linear_group(adele_ring k)))
                         ==> e x = Cx(&0)) /\
                    (!x y. x IN group_carrier
                                  (general_linear_group(adele_ring k)) /\
                           y IN lev
                           ==> e(ring_matrix_mul (adele_ring k) x y) = e x) /\
                    conv_op k (cbd_level_unit k lev fa) e = (\x. cv * e x)
                    ==> cbd_arch_conv k fa e = (\gx. (inv c0 * cv) * e gx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP STF_LEVEL_UNIT) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lu"))) THEN
  SUBGOAL_THEN `~(Cx c = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  EXISTS_TAC `Cx c` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`fa:stff_ia^2^2->complex`; stff_fn "e"; `cv:complex`] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2]) THEN
    LABEL_TAC "er" (el 3 l) THEN LABEL_TAC "ee" (el 4 l)) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC (stff_pt "gx") THEN
  ASM_CASES_TAC
   `(gx:stff_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))` THENL
   [USE_THEN "lu" (MP_TAC o SPECL
     [`fa:stff_ia^2^2->complex`; stff_fn "e"; stff_pt "gx"]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "er" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ee" (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `~(Cx c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ASM_REWRITE_TAC[cbd_arch_conv] THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* An eigenvector e (not 0) of conv_op k f for an eigenvalue other than 0    *)
(* that is an eigenvector of the level units of the whole archimedean        *)
(* algebra, with eigenvalues cf fa: some cf fa is not 0, since otherwise     *)
(* the algebra kills e and so does f (STFF_KILLED_GEN).                      *)
(* ------------------------------------------------------------------------- *)

let STFF_EIGEN_ALGEBRA_NONZERO = prove
 (`!(k:A ring) s lev s1 f lam cf (e:stff_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\ ~(lam = Cx(&0)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) e /\
        (!x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
             ==> e x = Cx(&0)) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN lev
               ==> e(ring_matrix_mul (adele_ring k) x y) = e x) /\
        conv_op k f e = (\x. lam * e x) /\ ~(e = (\x. Cx(&0))) /\
        (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
              ==> conv_op k (cbd_level_unit k lev fa) e =
                  (\x. cf fa * e x))
        ==> ?fa. fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                 ~(cf fa = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5]) THEN
    LABEL_TAC "er" (el 6 l) THEN LABEL_TAC "eig" (el 7 l) THEN
    LABEL_TAC "ne" (el 8 l) THEN LABEL_TAC "cf" (el 9 l)) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "all0" o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  SUBGOAL_THEN
   `!fa. fa IN cbd_arch_algebra (k:A ring) (cbd_ktypes k)
         ==> conv_op k (cbd_level_unit k lev fa)
                     (e:stff_ad^2^2->complex) =
             (\x. Cx(&0) * e x)`
  (LABEL_TAC "z") THENL
   [X_GEN_TAC `fa:stff_ia^2^2->complex` THEN DISCH_TAC THEN
    USE_THEN "cf" (MP_TAC o SPEC `fa:stff_ia^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "all0" (MP_TAC o SPEC `fa:stff_ia^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev]
    STFF_LEVEL_UNIT_ARCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "la"))) THEN
  MP_TAC(ISPECL [`k:A ring`; stff_lev; `s1:(A->bool)->bool`; stff_fn "f";
                 stff_fn "e"] STFF_KILLED_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `fa:stff_ia^2^2->complex` THEN DISCH_TAC THEN
    USE_THEN "la" (MP_TAC o SPECL
     [`fa:stff_ia^2^2->complex`; stff_fn "e"; `Cx(&0)`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; USE_THEN "er" ACCEPT_TAC;
        USE_THEN "z" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  USE_THEN "eig" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_ENTIRE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN REMOVE_THEN "ne" MP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* If cf fa is not 0 for an element fa of the archimedean algebra, it is not *)
(* 0 for one of its typed summands: the level unit is additive in fa and     *)
(* conv_op is additive in the test function (STF_CONV_OP_VSUM).              *)
(* ------------------------------------------------------------------------- *)

let STFF_EIGEN_TYPED_NONZERO = prove
 (`!(k:A ring) s lev fa cf (e:stff_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\
        fa IN cbd_arch_algebra k (cbd_ktypes k) /\ ~(cf fa = Cx(&0)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) e /\
        ~(e = (\x. Cx(&0))) /\
        (!fb. fb IN cbd_arch_algebra k (cbd_ktypes k)
              ==> conv_op k (cbd_level_unit k lev fb) e =
                  (\x. cf fb * e x))
        ==> ?chi fb. chi IN cbd_ktypes k /\ is_arch_test_factor k fb /\
                     is_arch_factor_bi_finite k (arch_type_of_char chi) fb /\
                     ~(cf fb = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4]) THEN
    LABEL_TAC "ne" (el 5 l) THEN LABEL_TAC "cf" (el 6 l) THEN
    MP_TAC (el 2 l)) THEN
  REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
    `faj:num->stff_ia^2^2->complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "typ") (LABEL_TAC "fsum")))) THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> (faj:num->stff_ia^2^2->complex) j IN
            cbd_arch_algebra (k:A ring) (cbd_ktypes k)`
  (LABEL_TAC "alg") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "typ" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC STA_TYPED_IN_ALGEBRA THEN
    EXISTS_TAC `chi:(A->real)->complex^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "no" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!j. j < m
        ==> (cf:(stff_ia^2^2->complex)->complex)
              ((faj:num->stff_ia^2^2->complex) j) = Cx(&0)`
  (LABEL_TAC "z") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "typ" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
      STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "no" (MP_TAC o SPECL
     [`chi:(A->real)->complex^2^2->complex`;
      `(faj:num->stff_ia^2^2->complex) j`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `conv_op (k:A ring) (cbd_level_unit k lev fa)
            (e:stff_ad^2^2->complex) = (\gx. Cx(&0))`
  MP_TAC THENL
   [USE_THEN "fsum" SUBST1_TAC THEN
    REWRITE_TAC[STFF_LEVEL_UNIT_VSUM] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:num`;
      `\j. cbd_level_unit (k:A ring) lev
             ((faj:num->stff_ia^2^2->complex) j)`;
      stff_fn "e"] STF_CONV_OP_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC STF_LEVEL_UNIT_CONTINUOUS_COMPACT THEN
      EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "alg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC (stff_pt "gx") THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN
    DISCH_TAC THEN
    USE_THEN "cf" (MP_TAC o SPEC `(faj:num->stff_ia^2^2->complex) j`) THEN
    ANTS_TAC THENL
     [USE_THEN "alg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "z" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  USE_THEN "cf" (MP_TAC o SPEC `fa:stff_ia^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_ENTIRE] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN REMOVE_THEN "ne" MP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* An eigenvector, for an eigenvalue other than 0, of the level unit of a    *)
(* typed factor has the K-type of the factor (STFF_CONV_OP_TYPED; the level  *)
(* unit is a tensor: STA_LEVEL_UNIT_TENSOR).                                 *)
(* ------------------------------------------------------------------------- *)

let STFF_EIGEN_KTYPE = prove
 (`!(k:A ring) s lev chi fa cv (e:stff_ad^2^2->complex) w.
        number_field k /\ cbd_level k s lev /\ chi IN cbd_ktypes k /\
        is_arch_factor_bi_finite k (arch_type_of_char chi) fa /\
        ~(cv = Cx(&0)) /\
        conv_op k (cbd_level_unit k lev fa) e = (\x. cv * e x) /\
        w IN infinite_places k
        ==> has_arch_character_at0 k w (chi w) e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;6]) THEN
    LABEL_TAC "ee" (el 5 l)) THEN
  SUBGOAL_THEN
   `(e:stff_ad^2^2->complex) =
    (\x. inv cv * conv_op (k:A ring) (cbd_level_unit k lev fa) e x)`
  SUBST1_TAC THENL
   [USE_THEN "ee" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    UNDISCH_TAC `~(cv = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC STFF_ARCH_CHARACTER_LMUL THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC STFF_CONV_OP_TYPED THEN
  MAP_EVERY EXISTS_TAC
   [`fa:stff_ia^2^2->complex`;
    `\b. if finite_gl_embedding (k:A ring) b IN (lev:stff_ad^2^2->bool)
         then Cx(&1) else Cx(&0)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC STA_LEVEL_UNIT_TENSOR THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A joint eigenvector (not 0) of the Hecke operators outside s and of the   *)
(* level units of the archimedean algebra that is an eigenvector of          *)
(* conv_op k f for an eigenvalue other than 0 lies in a class space whose    *)
(* K-type is in cbd_ktypes k and on which the algebra does not act by 0.     *)
(* ------------------------------------------------------------------------- *)

let STFF_JOINT_EIGEN_CLASS = prove
 (`!(k:A ring) s0 xc s lev s1 f lam reps (e:stff_ad^2^2->complex).
        number_field k /\ hecke_character k xc /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        cbd_kills_constant_terms k xc f /\ ~(lam = Cx(&0)) /\
        e IN cbd_cont_members k s0 xc /\
        conv_op k f e = (\x. lam * e x) /\ ~(e = (\x. Cx(&0))) /\
        (!pr. prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
              ~(pr IN s)
              ==> hecke_coset_system (general_linear_group(adele_ring k)) lev
                    (hecke_generator k pr)
                    (0..ideal_norm (ring_of_integers k) pr) (reps pr) /\
                  ?c. cbd_hecke_op k pr (reps pr) e = (\x. c * e x)) /\
        (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
              ==> ?c. conv_op k (cbd_level_unit k lev fa) e =
                      (\x. c * e x))
        ==> ?ev chi cht fa.
              chi IN cbd_ktypes k /\
              fa IN cbd_arch_algebra k (cbd_ktypes k) /\
              ~(cht fa = Cx(&0)) /\
              e IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                     (ev,chi,cht)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;6]) THEN
    LABEL_TAC "eig" (el 7 l) THEN LABEL_TAC "ne" (el 8 l) THEN
    MP_TAC (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (el 10 l)) THEN
    MP_TAC (REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM;
                         SKOLEM_THM] (el 9 l))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(A->bool)->complex` (LABEL_TAC "vh")) THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:(stff_ia^2^2->complex)->complex`
    (LABEL_TAC "cf")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFF_CONT_MEMBER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
    `s1:(A->bool)->bool`; stff_fn "f"; `lam:complex`; stff_fn "e"]
   STFF_EIGEN_CUSP_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "er"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev]
    STFF_LEVEL_UNIT_ARCH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "la"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; stff_lev; `s1:(A->bool)->bool`;
    stff_fn "f"; `lam:complex`; `cf:(stff_ia^2^2->complex)->complex`;
    stff_fn "e"] STFF_EIGEN_ALGEBRA_NONZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa1:stff_ia^2^2->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; stff_lev; `fa1:stff_ia^2^2->complex`;
    `cf:(stff_ia^2^2->complex)->complex`; stff_fn "e"]
   STFF_EIGEN_TYPED_NONZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi0:(A->real)->complex^2^2->complex`
   (X_CHOOSE_THEN `fa0:stff_ia^2^2->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(fa0:stff_ia^2^2->complex) IN cbd_arch_algebra (k:A ring) (cbd_ktypes k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STA_TYPED_IN_ALGEBRA THEN
    EXISTS_TAC `chi0:(A->real)->complex^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`({}:A->bool),(a:(A->bool)->complex),
     (\pr. Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr)) *
           (xc:stff_ad->complex)
             (ring_matrix_det (adele_ring k) (hecke_generator k pr)))`;
    `chi0:(A->real)->complex^2^2->complex`;
    `\fa:stff_ia^2^2->complex.
        inv c0 * (cf:(stff_ia^2^2->complex)->complex) fa`;
    `fa0:stff_ia^2^2->complex`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_INV_EQ_0] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC STFF_CLASS_INTRO THEN
  EXISTS_TAC `reps:(A->bool)->num->stff_ad^2^2` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; USE_THEN "er" ACCEPT_TAC;
    USE_THEN "vh" ACCEPT_TAC;
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC STFF_EIGEN_KTYPE THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`; stff_lev; `fa0:stff_ia^2^2->complex`;
      `(cf:(stff_ia^2^2->complex)->complex) fa0`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "cf" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `fa:stff_ia^2^2->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "la" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; USE_THEN "er" ACCEPT_TAC;
      USE_THEN "cf" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ========================================================================= *)
(* The commuting family on an eigenspace, and the eigenbasis.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A Hecke operator outside s: linear on the right invariant continuous      *)
(* members, into the eigenspace of conv_op k f from itself (it commutes with *)
(* conv_op k f: STA_HECKE_COMMUTE_ST1A), and adjoint to a multiple of itself *)
(* (GPS_HECKE_ADJOINT).                                                      *)
(* ------------------------------------------------------------------------- *)

let STFF_FAMILY_HECKE = prove
 (`!(k:A ring) alpha beta s0 xc md s lev s1 f lam pr reps.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        cbd_kills_constant_terms k xc f /\ ~(lam = Cx(&0)) /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
        ~(pr IN s) /\
        hecke_coset_system (general_linear_group(adele_ring k)) lev
          (hecke_generator k pr) (0..ideal_norm (ring_of_integers k) pr) reps
        ==> ips_linear
              {u | u IN cbd_cont_members k s0 xc /\
                   !x y. x IN group_carrier
                                (general_linear_group(adele_ring k)) /\
                         y IN lev
                         ==> u(ring_matrix_mul (adele_ring k) x y) = u x}
              (cbd_hecke_op k pr reps) /\
            (!v. v IN ips_eigenspace (cbd_cont_members k s0 xc)
                        (conv_op k f) lam
                 ==> cbd_hecke_op k pr reps v IN
                     ips_eigenspace (cbd_cont_members k s0 xc)
                        (conv_op k f) lam) /\
            (!v w. (v IN cbd_cont_members k s0 xc /\
                    (!x y. x IN group_carrier
                                  (general_linear_group(adele_ring k)) /\
                           y IN lev
                           ==> v(ring_matrix_mul (adele_ring k) x y) =
                               v x)) /\
                   (w IN cbd_cont_members k s0 xc /\
                    (!x y. x IN group_carrier
                                  (general_linear_group(adele_ring k)) /\
                           y IN lev
                           ==> w(ring_matrix_mul (adele_ring k) x y) =
                               w x))
                   ==> measure_integral (weighted_measure k s0 md)
                         (\x. cnj(cbd_hecke_op k pr reps v x) * w x) =
                       (Cx(&(ideal_norm (ring_of_integers k) pr) rpow
                           (--md)) *
                        inv(xc(ring_matrix_det (adele_ring k)
                                 (hecke_generator k pr)))) *
                       measure_integral (weighted_measure k s0 md)
                         (\x. cnj(v x) * cbd_hecke_op k pr reps w x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    `s:(A->bool)->bool`; stff_lev; `pr:A->bool`;
    `reps:num->stff_ad^2^2`] GPS_HECKE_ADJOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hk") THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ips_linear; IN_ELIM_THM; STFF_HECKE_OP_LINEAR] THEN
    X_GEN_TAC (stff_fn "v") THEN STRIP_TAC THEN
    USE_THEN "hk" (MP_TAC o SPECL [stff_fn "v"; stff_fn "v"]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    X_GEN_TAC (stff_fn "v") THEN
    REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe")) THEN
    MP_TAC(ISPECL
     [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
      `s1:(A->bool)->bool`; stff_fn "f"; `lam:complex`; stff_fn "v"]
     STFF_EIGEN_CUSP_RINV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFF_CONT_MEMBER) THEN
    CONJ_TAC THENL
     [USE_THEN "hk" (MP_TAC o SPECL [stff_fn "v"; stff_fn "v"]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL
       [`k:A ring`; `s:(A->bool)->bool`; stff_lev; `s1:(A->bool)->bool`;
        `pr:A->bool`; `reps:num->stff_ad^2^2`; stff_fn "f"; stff_fn "v"]
       STF_HECKE_COMMUTE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "xe" SUBST1_TAC THEN REWRITE_TAC[STFF_HECKE_OP_LINEAR]];
    MAP_EVERY X_GEN_TAC [stff_fn "v"; stff_fn "w"] THEN STRIP_TAC THEN
    USE_THEN "hk" (MP_TAC o SPECL [stff_fn "v"; stff_fn "w"]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* conv_op of a test function h of the level whose operator commutes with    *)
(* those of all test functions of the level: linear on the right invariant   *)
(* continuous members, into the eigenspace of conv_op k f from itself, and   *)
(* adjoint to conv_op of the flat of h.                                      *)
(* ------------------------------------------------------------------------- *)

let STFF_FAMILY_CONV = prove
 (`!(k:A ring) alpha beta s0 xc md s lev s1 f lam (h:stff_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        cbd_kills_constant_terms k xc f /\ ~(lam = Cx(&0)) /\
        cbd_test_fn k (cbd_ktypes k) lev s h /\
        (!s2 h' u.
            cbd_test_fn k (cbd_ktypes k) lev s2 h' /\
            u IN cbd_cont_members k s0 xc /\
            (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                   y IN lev
                   ==> u(ring_matrix_mul (adele_ring k) x y) = u x)
            ==> conv_op k h (conv_op k h' u) = conv_op k h' (conv_op k h u))
        ==> ips_linear
              {u | u IN cbd_cont_members k s0 xc /\
                   !x y. x IN group_carrier
                                (general_linear_group(adele_ring k)) /\
                         y IN lev
                         ==> u(ring_matrix_mul (adele_ring k) x y) = u x}
              (conv_op k h) /\
            (!v. v IN ips_eigenspace (cbd_cont_members k s0 xc)
                        (conv_op k f) lam
                 ==> conv_op k h v IN
                     ips_eigenspace (cbd_cont_members k s0 xc)
                        (conv_op k f) lam) /\
            (!v w. (v IN cbd_cont_members k s0 xc /\
                    (!x y. x IN group_carrier
                                  (general_linear_group(adele_ring k)) /\
                           y IN lev
                           ==> v(ring_matrix_mul (adele_ring k) x y) =
                               v x)) /\
                   (w IN cbd_cont_members k s0 xc /\
                    (!x y. x IN group_carrier
                                  (general_linear_group(adele_ring k)) /\
                           y IN lev
                           ==> w(ring_matrix_mul (adele_ring k) x y) =
                               w x))
                   ==> measure_integral (weighted_measure k s0 md)
                         (\x. cnj(conv_op k h v x) * w x) =
                       measure_integral (weighted_measure k s0 md)
                         (\x. cnj(v x) *
                              conv_op k (spectrum_flat k md h) w x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;6;7;8]) THEN
    LABEL_TAC "hc" (el 9 l)) THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s:(A->bool)->bool`; stff_fn "h"]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ips_linear; IN_ELIM_THM; STA_CONV_OP_LMUL] THEN
    CONJ_TAC THENL
     [X_GEN_TAC (stff_fn "v") THEN STRIP_TAC THEN
      MATCH_MP_TAC STFF_CONV_OP_RINV_MEMBER THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; `md:real`; `s:(A->bool)->bool`;
        `s:(A->bool)->bool`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [stff_fn "v"; stff_fn "w"] THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
                           MATCH_MP STFF_CONT_MEMBER)) THEN
      MATCH_MP_TAC STFF_CONV_OP_ADD THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC (stff_fn "v") THEN
    REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe")) THEN
    MP_TAC(ISPECL
     [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
      `s1:(A->bool)->bool`; stff_fn "f"; `lam:complex`; stff_fn "v"]
     STFF_EIGEN_CUSP_RINV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
        `s:(A->bool)->bool`; stff_lev; `s:(A->bool)->bool`; stff_fn "h";
        stff_fn "v"] STFF_CONV_OP_RINV_MEMBER) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "hc" (MP_TAC o SPECL
       [`s1:(A->bool)->bool`; stff_fn "f"; stff_fn "v"]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "xe" SUBST1_TAC THEN REWRITE_TAC[STA_CONV_OP_LMUL]];
    MAP_EVERY X_GEN_TAC [stff_fn "v"; stff_fn "w"] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
      `s:(A->bool)->bool`; stff_lev; `s:(A->bool)->bool`; stff_fn "h";
      stff_fn "v"; stff_fn "w"] STFF_CONV_OP_ADJOINT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]]);;

(* ------------------------------------------------------------------------- *)
(* The strong form of STF_EIGEN_FORM: the eigenspace of conv_op k f in the   *)
(* continuous members for an eigenvalue other than 0 has a finite            *)
(* orthonormal basis whose members lie in class spaces (K-type in            *)
(* cbd_ktypes k, the archimedean algebra not acting by 0). The family: the   *)
(* Hecke operators of a system of representatives rp at the primes outside   *)
(* s (GPS_COSET_SYSTEM), and conv_op k h for the test functions h of the     *)
(* level whose operator commutes with those of all test functions of the     *)
(* level on the right invariant continuous members.                          *)
(* ------------------------------------------------------------------------- *)

let stff_op (n:string) =
  mk_var(n,`:(stff_ad^2^2->complex)->(stff_ad^2^2->complex)`);;

let stff_fam =
 `{t | (?pr. prime_ideal (ring_of_integers (k:A ring)) pr /\
             ~(pr = {ring_0 k}) /\ ~(pr IN s) /\
             t = cbd_hecke_op k pr ((rp:(A->bool)->num->stff_ad^2^2) pr)) \/
       (?h. cbd_test_fn k (cbd_ktypes k) lev s h /\
            (!s2 h' u.
                cbd_test_fn k (cbd_ktypes k) lev s2 h' /\
                u IN cbd_cont_members k s0 xc /\
                (!x y. x IN group_carrier
                              (general_linear_group(adele_ring k)) /\
                       y IN lev
                       ==> u(ring_matrix_mul (adele_ring k) x y) = u x)
                ==> conv_op k h (conv_op k h' u) =
                    conv_op k h' (conv_op k h u)) /\
            t = conv_op k h)}`;;

(* The Hecke case and the conv_op case of the hypothesis on the members of   *)
(* the family (linear, into the eigenspace, adjoint in the family).          *)

let (STFF_FAM_HECKE_TAC:tactic) =
  USE_THEN "rp" (MP_TAC o SPEC `pr:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    `s:(A->bool)->bool`; stff_lev; `s1:(A->bool)->bool`; stff_fn "f";
    `lam:complex`; `pr:A->bool`;
    `(rp:(A->bool)->num->stff_ad^2^2) pr`] STFF_FAMILY_HECKE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)] THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  MAP_EVERY EXISTS_TAC
   [`cbd_hecke_op (k:A ring) pr ((rp:(A->bool)->num->stff_ad^2^2) pr)`;
    `Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr) rpow (--md)) *
     inv((xc:stff_ad->complex)
           (ring_matrix_det (adele_ring k) (hecke_generator k pr)))`] THEN
  CONJ_TAC THENL
   [DISJ1_TAC THEN EXISTS_TAC `pr:A->bool` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC];;

let (STFF_FAM_CONV_TAC:tactic) =
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    `s:(A->bool)->bool`; stff_lev; `s1:(A->bool)->bool`; stff_fn "f";
    `lam:complex`; stff_fn "h"] STFF_FAMILY_CONV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)] THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  MAP_EVERY EXISTS_TAC
   [`conv_op (k:A ring) (spectrum_flat k md (h:stff_ad^2^2->complex))`;
    `Cx(&1)`] THEN
  REWRITE_TAC[COMPLEX_MUL_LID] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN
    EXISTS_TAC `spectrum_flat (k:A ring) md (h:stff_ad^2^2->complex)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC STF_FLAT_TEST_FN THEN
      EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC STFF_FLAT_COMMUTES THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; `s:(A->bool)->bool`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC];;

(* Two members of the family commute on a right invariant continuous member  *)
(* u: Hecke with Hecke (STF_HECKE_HECKE_COMMUTE), Hecke with conv_op         *)
(* (STA_HECKE_COMMUTE_ST1A), conv_op with conv_op (the defining property).   *)

let (STFF_FAM_COMMUTE_TAC:tactic) =
  let hecke_rep p =
    USE_THEN "rp" (MP_TAC o SPEC p) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] in
  let hecke_conv_tac =
    MATCH_MP_TAC STF_HECKE_COMMUTE THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->bool)->bool`; stff_lev; `s:(A->bool)->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC in
  REMOVE_THEN "d1" (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `p1:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
   (X_CHOOSE_THEN (stff_fn "h1")
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "c1") SUBST1_TAC)))) THEN
  REMOVE_THEN "d2" (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `p2:A->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
   (X_CHOOSE_THEN (stff_fn "h2")
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "c2") SUBST1_TAC)))) THENL
   [hecke_rep `p1:A->bool` THEN hecke_rep `p2:A->bool` THEN
    MATCH_MP_TAC STF_HECKE_HECKE_COMMUTE THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; stff_lev] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    hecke_rep `p1:A->bool` THEN hecke_conv_tac;
    hecke_rep `p2:A->bool` THEN CONV_TAC SYM_CONV THEN hecke_conv_tac;
    USE_THEN "c1" MATCH_MP_TAC THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* From the eigenbasis b of the family to the statement: a member e of b is  *)
(* not 0 (it has norm 1) and is a joint eigenvector of the Hecke operators   *)
(* and of the level units of the archimedean algebra (which belong to the    *)
(* family: STFF_LEVEL_UNIT_COMMUTES): STFF_JOINT_EIGEN_CLASS.                *)

let (STFF_EIGEN_BASIS_FINISH_TAC:tactic) =
  DISCH_THEN(X_CHOOSE_THEN `b:(stff_ad^2^2->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bs")
     (CONJUNCTS_THEN2 (LABEL_TAC "on")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "jt")))))) THEN
  EXISTS_TAC `b:(stff_ad^2^2->complex)->bool` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "bs" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "on" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC (stff_fn "e") THEN DISCH_TAC THEN
  USE_THEN "bs" (MP_TAC o SPEC (stff_fn "e") o
                 GEN_REWRITE_RULE I [SUBSET]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe")) THEN
  SUBGOAL_THEN `~((e:stff_ad^2^2->complex) = (\x. Cx(&0)))`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "on" (MP_TAC o SPECL
     [`(\x. Cx(&0)):stff_ad^2^2->complex`;
      `(\x. Cx(&0)):stff_ad^2^2->complex`] o
      REWRITE_RULE[ips_orthonormal]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC STFF_JOINT_EIGEN_CLASS THEN
  MAP_EVERY EXISTS_TAC
   [`s1:(A->bool)->bool`; stff_fn "f"; `lam:complex`;
    `rp:(A->bool)->num->stff_ad^2^2`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; USE_THEN "xe" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `pr:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "rp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "jt" (MP_TAC o SPECL
       [stff_fn "e";
        `cbd_hecke_op (k:A ring) pr
           ((rp:(A->bool)->num->stff_ad^2^2) pr)`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISJ1_TAC THEN EXISTS_TAC `pr:A->bool` THEN ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]];
    X_GEN_TAC `fa:stff_ia^2^2->complex` THEN DISCH_TAC THEN
    USE_THEN "jt" (MP_TAC o SPECL
     [stff_fn "e";
      `conv_op (k:A ring)
         (cbd_level_unit k lev (fa:stff_ia^2^2->complex))`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISJ2_TAC THEN
      EXISTS_TAC
       `cbd_level_unit (k:A ring) lev (fa:stff_ia^2^2->complex)` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC STF_LEVEL_UNIT_TEST_FN THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC
         [`s2:(A->bool)->bool`; stff_fn "h'"; stff_fn "u"] THEN
        STRIP_TAC THEN MATCH_MP_TAC STFF_LEVEL_UNIT_COMMUTES THEN
        MAP_EVERY EXISTS_TAC
         [`s:(A->bool)->bool`; `s2:(A->bool)->bool`] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o MATCH_MP STFF_CONT_MEMBER) THEN
        SIMP_TAC[]];
      DISCH_THEN ACCEPT_TAC]];;

let STFF_EIGEN_BASIS = prove
 (`!(k:A ring) alpha beta s0 xc md s lev s1 f lam.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        cbd_kills_constant_terms k xc f /\ ~(lam = Cx(&0))
        ==> ?b. FINITE b /\
                b SUBSET ips_eigenspace (cbd_cont_members k s0 xc)
                           (conv_op k f) lam /\
                ips_orthonormal
                  (\u v. measure_integral (weighted_measure k s0 md)
                           (\x. cnj(u x) * v x)) b /\
                ips_span b =
                ips_eigenspace (cbd_cont_members k s0 xc) (conv_op k f) lam /\
                !e. e IN b
                    ==> ?ev chi cht fa.
                          chi IN cbd_ktypes k /\
                          fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                          ~(cht fa = Cx(&0)) /\
                          e IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                                 (ev,chi,cht)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  (* a system of representatives at every prime outside s *)
  SUBGOAL_THEN
   `!pr. ?rr. prime_ideal (ring_of_integers (k:A ring)) pr /\
              ~(pr = {ring_0 k}) /\ ~(pr IN s)
              ==> hecke_coset_system (general_linear_group(adele_ring k))
                    (lev:stff_ad^2^2->bool) (hecke_generator k pr)
                    (0..ideal_norm (ring_of_integers k) pr) rr`
  MP_TAC THENL
   [X_GEN_TAC `pr:A->bool` THEN
    ASM_CASES_TAC
     `prime_ideal (ring_of_integers (k:A ring)) pr /\
      ~(pr = {ring_0 k}) /\ ~(pr IN (s:(A->bool)->bool))` THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPS_COSET_SYSTEM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `rr:num->stff_ad^2^2` THEN
    DISCH_THEN(MP_TAC o SPECL [`s:(A->bool)->bool`; stff_lev] o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `rp:(A->bool)->num->stff_ad^2^2`
      (LABEL_TAC "rp") o REWRITE_RULE[SKOLEM_THM])] THEN
  (* the eigenspace is a subspace of the continuous members *)
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s1:(A->bool)->bool`; stff_fn "f"]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [stff_cxi; stff_ipl; `conv_op (k:A ring) (f:stff_ad^2^2->complex)`;
    `lam:complex`] IPS_EIGENSPACE_SUBSPACE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GPS_CONT_MEMBERS_IPS_SPACE THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC STFF_CONV_OP_LINEAR THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `md:real`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "e0")
     (CONJUNCTS_THEN2 (LABEL_TAC "eadd") (LABEL_TAC "emul")))) THEN
  MP_TAC(ISPECL
   [stff_rinv; stff_ipl;
    `ips_eigenspace (cbd_cont_members (k:A ring) s0 xc)
       (conv_op k (f:stff_ad^2^2->complex)) lam`;
    stff_fam]
   (stff_gta IPS_COMMUTING_NORMAL_EIGENBASIS_SUBSPACE)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC STFF_RINV_IPS_SPACE THEN
      MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; ips_eigenspace; IN_ELIM_THM] THEN
      X_GEN_TAC (stff_fn "v") THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe")) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
        `s1:(A->bool)->bool`; stff_fn "f"; `lam:complex`; stff_fn "v"]
       STFF_EIGEN_CUSP_RINV) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      USE_THEN "e0" ACCEPT_TAC;
      USE_THEN "eadd" ACCEPT_TAC;
      USE_THEN "emul" ACCEPT_TAC;
      MATCH_MP_TAC STFF_EIGENSPACE_FINITE_DIMENSIONAL THEN
      MAP_EVERY EXISTS_TAC
       [`alpha:real`; `beta:real`; `md:real`; `s:(A->bool)->bool`; stff_lev;
        `s1:(A->bool)->bool`] THEN
      ASM_REWRITE_TAC[];
      (* the members of the family *)
      X_GEN_TAC (stff_op "t") THEN
      DISCH_THEN(DISJ_CASES_THEN2
       (X_CHOOSE_THEN `pr:A->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
       (X_CHOOSE_THEN (stff_fn "h")
         (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "hc") SUBST1_TAC)))) THENL
       [STFF_FAM_HECKE_TAC; STFF_FAM_CONV_TAC];
      (* they commute *)
      MAP_EVERY X_GEN_TAC [stff_op "t"; stff_op "t'"; stff_fn "u"] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1")
       (CONJUNCTS_THEN2 (LABEL_TAC "d2") STRIP_ASSUME_TAC)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFF_CONT_MEMBER) THEN
      STFF_FAM_COMMUTE_TAC];
    ALL_TAC] THEN
  STFF_EIGEN_BASIS_FINISH_TAC);;

(* ========================================================================= *)
(* Class spaces are equal or orthogonal.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What a member of a class space says about its table: it is an             *)
(* eigenfunction of the Hecke operator of EVERY coset system at a prime      *)
(* outside s with the eigenvalue a pr (STA_HECKE_OP_SYSTEM_EQ), and if it    *)
(* is not 0 then b pr = N(pr) * xc(det(hecke_generator k pr)) (the central   *)
(* character).                                                               *)
(* ------------------------------------------------------------------------- *)

let STFF_CLASS_HECKE_EIGEN = prove
 (`!(k:A ring) s0 xc s lev chis nn a b chi cht pr reps
    (v:stff_ad^2^2->complex).
        number_field k /\ cbd_level k s lev /\
        v IN cbd_class_space k s0 xc lev s chis ((nn,a,b),chi,cht) /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
        ~(pr IN s) /\
        hecke_coset_system (general_linear_group(adele_ring k)) lev
          (hecke_generator k pr) (0..ideal_norm (ring_of_integers k) pr) reps
        ==> cbd_hecke_op k pr reps v = (\x. a pr * v x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;3;4;5;6]) THEN
    MP_TAC (el 2 l)) THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "z0" (el 3 l) THEN LABEL_TAC "vr" (el 7 l) THEN
    MP_TAC(SPEC `pr:A->bool` (el 8 l))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:num->stff_ad^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "he"))))) THEN
  SUBGOAL_THEN
   `hecke_coset_system (general_linear_group(adele_ring (k:A ring)))
      (lev:stff_ad^2^2->bool) (hecke_generator k pr)
      (0..ideal_norm (ring_of_integers k) pr) (rr:num->stff_ad^2^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[hecke_coset_system] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; stff_lev; `pr:A->bool`; `reps:num->stff_ad^2^2`;
    `rr:num->stff_ad^2^2`; stff_fn "v"] STA_HECKE_OP_SYSTEM_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev]
        STF_LEVEL_FACTS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "vr" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; cbd_hecke_op] THEN X_GEN_TAC (stff_pt "gx") THEN
  COND_CASES_TAC THENL
   [USE_THEN "he" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "z0" (MP_TAC o SPEC (stff_pt "gx")) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

let STFF_CLASS_CENTRAL_EIGEN = prove
 (`!(k:A ring) s0 xc s lev chis nn a b chi cht pr
    (v:stff_ad^2^2->complex).
        number_field k /\
        v IN cbd_class_space k s0 xc lev s chis ((nn,a,b),chi,cht) /\
        ~(v = (\x. Cx(&0))) /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
        ~(pr IN s)
        ==> b pr = Cx(&(ideal_norm (ring_of_integers k) pr)) *
                   xc(ring_matrix_det (adele_ring k) (hecke_generator k pr))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;3;4;5]) THEN
    MP_TAC (el 2 l) THEN MP_TAC (el 1 l)) THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              adelic_cusp_form; automorphic_function; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "z0" (el 3 l) THEN LABEL_TAC "ce" (el 5 l) THEN
    LABEL_TAC "cc" (el 12 l)) THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC (stff_pt "gx")) THEN
  SUBGOAL_THEN
   `(gx:stff_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `!q p. (~p ==> q) /\ ~q ==> p`) THEN
    EXISTS_TAC `(v:stff_ad^2^2->complex) gx = Cx(&0)` THEN
    CONJ_TAC THENL
     [USE_THEN "z0" MATCH_ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "cc" (MP_TAC o SPECL [`pr:A->bool`; stff_pt "gx"]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ce" (MP_TAC o SPECL
   [`ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k pr)`;
    stff_pt "gx"]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_NZ) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr)) = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  UNDISCH_TAC `~((v:stff_ad^2^2->complex) gx = Cx(&0))` THEN
  SPEC_TAC(`Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr))`,
           `nc:complex`) THEN
  GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Right translation by an element of the compact group at an infinite       *)
(* place and the pairing (RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_ *)
(* XI_FUNCTION of FLT/spectralcuspops.ml): for continuous members u, v       *)
(* with characters cu, cv at the place w and m in the compact group,         *)
(*   cu m * P(u,v) = |det|^md * cnj(cv(adj m)) * P(u,v),                     *)
(* P(u,v) the integral over the slab domain of u * cnj v * |det|^(-md).      *)
(* ------------------------------------------------------------------------- *)

let STFF_KTYPE_PAIRING = prove
 (`!(k:A ring) alpha beta s0 xc md w cu cv mt (u:stff_ad^2^2->complex) v.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\
        u IN cbd_cont_members k s0 xc /\ v IN cbd_cont_members k s0 xc /\
        w IN infinite_places k /\ mt IN arch_row_isometry0 k w /\
        has_arch_character_at0 k w cu u /\ has_arch_character_at0 k w cv v
        ==> cu mt *
            measure_integral
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0)
              (\x. u x * cnj(v x) *
                   Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                      --md)) =
            Cx(idele_norm k
                 (ring_matrix_det (adele_ring k) (arch_gl_incl_at k w mt))
               rpow md) *
            cnj(cv(ring_mat2 (mt$2$2) (--(mt$1$2)) (--(mt$2$1)) (mt$1$1))) *
            measure_integral
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0)
              (\x. u x * cnj(v x) *
                   Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                      --md))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;6;7]) THEN
    LABEL_TAC "ku" (REWRITE_RULE[has_arch_character_at0] (el 8 l)) THEN
    LABEL_TAC "kv" (REWRITE_RULE[has_arch_character_at0] (el 9 l))) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `mt:complex^2^2`]
    ARCH_ROW_ISOMETRY0_ADJUGATE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `mt:complex^2^2`]
    STA_ARCH_INCL_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ma:complex^2^2 =
    ring_mat2 ((mt:complex^2^2)$2$2) (--(mt$1$2)) (--(mt$2$1)) (mt$1$1)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "xg" (GEN_REWRITE_RULE I [SUBSET]
                     (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
  (* the characters on the slab domain *)
  SUBGOAL_THEN
   `(!x. x IN s0
         ==> (u:stff_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) x
                  (arch_gl_incl_at (k:A ring) w mt)) =
             cu (mt:complex^2^2) * u x) /\
    (!x. x IN s0
         ==> (v:stff_ad^2^2->complex)
               (ring_matrix_mul (adele_ring k) x
                  (arch_gl_incl_at (k:A ring) w ma)) =
             cv (ma:complex^2^2) * v x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC (stff_pt "x") THEN DISCH_TAC THENL
     [USE_THEN "ku" MATCH_MP_TAC THEN
      UNDISCH_TAC `(mt:complex^2^2) IN arch_row_isometry0 (k:A ring) w`;
      USE_THEN "kv" MATCH_MP_TAC THEN
      UNDISCH_TAC `(ma:complex^2^2) IN arch_row_isometry0 (k:A ring) w`] THEN
    REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "xg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [hecke_character]) THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFF_CONT_MEMBER)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    stff_fn "u"; stff_fn "v"; `arch_gl_incl_at (k:A ring) w mt`]
   RIGHT_TRANSLATE_ADJOINT_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(i1:complex) = a * p /\ i2 = b * p
    ==> i1 = d * i2 ==> a * p = d * b * p`) THEN
  CONJ_TAC THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stff_pt "x") THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CNJ_MUL] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A class space depends only on the values a pr, b pr at the primes outside *)
(* s, on the K-type on the compact groups at the infinite places, and on the *)
(* character on the archimedean algebra: under these agreements one class    *)
(* space lies in the other (the twelve clauses; eight do not mention the     *)
(* table).                                                                   *)
(* ------------------------------------------------------------------------- *)

let STFF_CLASS_SPACE_MONO = prove
 (`!(k:A ring) s0 xc lev s chis nn a b chi cht nn' a' b' chi' cht'.
        (!pr. prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
              ~(pr IN s)
              ==> a pr = a' pr /\ b pr = b' pr) /\
        (!w mt. w IN infinite_places k /\ mt IN arch_row_isometry0 k w
                ==> chi w mt = chi' w mt) /\
        (!fa. fa IN cbd_arch_algebra k chis ==> cht fa = cht' fa)
        ==> !f. f IN cbd_class_space k s0 xc lev s chis ((nn,a,b),chi,cht)
                ==> f IN cbd_class_space k s0 xc lev s chis
                           ((nn',a',b'),chi',cht')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab")
   (CONJUNCTS_THEN2 (LABEL_TAC "ch") (LABEL_TAC "ct"))) THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              has_arch_character_at0; IN_ELIM_THM] THEN
  X_GEN_TAC (stff_fn "f") THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(el 0 l); ACCEPT_TAC(el 1 l); ACCEPT_TAC(el 2 l);
      ACCEPT_TAC(el 3 l); ACCEPT_TAC(el 4 l); ACCEPT_TAC(el 5 l);
      ACCEPT_TAC(el 6 l); ACCEPT_TAC(el 7 l);
      (* the Hecke clause *)
      X_GEN_TAC `pr:A->bool` THEN DISCH_TAC THEN
      MP_TAC(SPEC `pr:A->bool` (el 8 l)) THEN
      REMOVE_THEN "ab" (MP_TAC o SPEC `pr:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) THEN
      REWRITE_TAC[];
      (* the clause on the centre *)
      MAP_EVERY X_GEN_TAC [`pr:A->bool`; stff_pt "gx"] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`pr:A->bool`; stff_pt "gx"] (el 9 l)) THEN
      REMOVE_THEN "ab" (MP_TAC o SPEC `pr:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC) THEN
      REWRITE_TAC[];
      (* the K-type *)
      X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`mt:complex^2^2`; stff_pt "gx"] THEN
      DISCH_THEN(fun cth ->
        MP_TAC(MATCH_MP (SPECL [`mt:complex^2^2`; stff_pt "gx"]
                 (MATCH_MP (el 10 l)
                           (ASSUME `(w:A->real) IN infinite_places k`)))
               cth) THEN
        ASSUME_TAC
         (CONJ (CONJUNCT1 cth)
            (CONJ (CONJUNCT1(CONJUNCT2 cth))
                  (CONJUNCT1(CONJUNCT2(CONJUNCT2 cth)))))) THEN
      DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "ch" (MP_TAC o SPECL [`w:A->real`; `mt:complex^2^2`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[arch_row_isometry0; IN_ELIM_THM] THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN REFL_TAC];
      (* the character of the algebra *)
      X_GEN_TAC `fa:stff_ia^2^2->complex` THEN DISCH_TAC THEN
      MP_TAC(SPEC `fa:stff_ia^2^2->complex` (el 11 l)) THEN
      REMOVE_THEN "ct" (MP_TAC o SPEC `fa:stff_ia^2^2->complex`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Two members v, v' of two class spaces with a nonzero pairing: the tables  *)
(* agree where the class space depends on them. First the Hecke eigenvalues  *)
(* (the Hecke operator of one coset system is adjoint to a multiple of       *)
(* itself: GPS_HECKE_ADJOINT) and the values b pr (the central character).   *)
(* ------------------------------------------------------------------------- *)

let STFF_SELF_PAIRING_NONZERO = prove
 (`!(k:A ring) alpha beta s0 xc md (v:stff_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ v IN cbd_cont_members k s0 xc /\
        ~(v = (\x. Cx(&0)))
        ==> ~(measure_integral (weighted_measure k s0 md)
                (\x. cnj(v x) * v x) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3]) THEN
    MP_TAC (el 4 l)) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`]
   GPS_CONT_MEMBERS_IPS_SPACE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ips_space] THEN
  DISCH_THEN(MP_TAC o SPEC (stff_fn "v") o el 7 o CONJUNCTS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The variables of the statements on two class spaces, at their types.      *)

let stff_pairv =
 [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
  `s:(A->bool)->bool`; stff_lev;
  `nn:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
  `chi:(A->real)->complex^2^2->complex`;
  `cht:(stff_ia^2^2->complex)->complex`;
  `nn':A->bool`; `a':(A->bool)->complex`; `b':(A->bool)->complex`;
  `chi':(A->real)->complex^2^2->complex`;
  `cht':(stff_ia^2^2->complex)->complex`;
  stff_fn "v"; stff_fn "v'"];;

let stff_tbl =
 `((nn:A->bool,a:(A->bool)->complex,b:(A->bool)->complex),
   (chi:(A->real)->complex^2^2->complex),
   (cht:(stff_ia^2^2->complex)->complex))`;;

let stff_tbl' =
 `((nn':A->bool,a':(A->bool)->complex,b':(A->bool)->complex),
   (chi':(A->real)->complex^2^2->complex),
   (cht':(stff_ia^2^2->complex)->complex))`;;

let STFF_CLASS_PAIR_HECKE = prove
 (`!(k:A ring) alpha beta s0 xc md s lev nn a b chi cht nn' a' b' chi' cht'
    (v:stff_ad^2^2->complex) v' pr.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
               ((nn,a,b),chi,cht) /\
        v' IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                ((nn',a',b'),chi',cht') /\
        ~(measure_integral (weighted_measure k s0 md)
            (\x. cnj(v x) * v' x) = Cx(&0)) /\
        prime_ideal (ring_of_integers k) pr /\ ~(pr = {ring_0 k}) /\
        ~(pr IN s)
        ==> a pr = a' pr /\ b pr = b' pr`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;6;7;8;9;10]) THEN
    STRIP_ASSUME_TAC(MATCH_MP GPS_CLASS_MEMBER (el 5 l)) THEN
    STRIP_ASSUME_TAC(MATCH_MP GPS_CLASS_MEMBER (el 6 l)) THEN
    STRIP_ASSUME_TAC(MATCH_MP MEASURE_INTEGRAL_CNJ_MUL_NONZERO (el 7 l))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    (* b: the central character *)
    MP_TAC(ISPECL
     [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
      `cbd_ktypes (k:A ring)`; `nn:A->bool`; `a:(A->bool)->complex`;
      `b:(A->bool)->complex`; `chi:(A->real)->complex^2^2->complex`;
      `cht:(stff_ia^2^2->complex)->complex`; `pr:A->bool`; stff_fn "v"]
     STFF_CLASS_CENTRAL_EIGEN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
      `cbd_ktypes (k:A ring)`; `nn':A->bool`; `a':(A->bool)->complex`;
      `b':(A->bool)->complex`; `chi':(A->real)->complex^2^2->complex`;
      `cht':(stff_ia^2^2->complex)->complex`; `pr:A->bool`; stff_fn "v'"]
     STFF_CLASS_CENTRAL_EIGEN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REFL_TAC]] THEN
  (* a: one coset system for the prime *)
  MP_TAC(ISPECL [`k:A ring`; `pr:A->bool`] GPS_COSET_SYSTEM) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:num->stff_ad^2^2`
   (MP_TAC o SPECL [`s:(A->bool)->bool`; stff_lev] o CONJUNCT2)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [stff_rinv; stff_ipl;
    `cbd_hecke_op (k:A ring) pr (rr:num->stff_ad^2^2)`;
    `Cx(&(ideal_norm (ring_of_integers (k:A ring)) pr) rpow (--md)) *
     inv((xc:stff_ad->complex)
           (ring_matrix_det (adele_ring k) (hecke_generator k pr)))`;
    `(a:(A->bool)->complex) pr`; `(a':(A->bool)->complex) pr`;
    stff_fn "v"; stff_fn "v'"] IPS_ADJOINT_SCALAR_EIGENVALUES_EQ) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC STFF_RINV_IPS_SPACE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [stff_fn "u"; stff_fn "w"] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
      `s:(A->bool)->bool`; stff_lev; `pr:A->bool`;
      `rr:num->stff_ad^2^2`; stff_fn "u"; stff_fn "w"]
     GPS_HECKE_ADJOINT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
      `cbd_ktypes (k:A ring)`; `nn:A->bool`; `a:(A->bool)->complex`;
      `b:(A->bool)->complex`; `chi:(A->real)->complex^2^2->complex`;
      `cht:(stff_ia^2^2->complex)->complex`; `pr:A->bool`;
      `rr:num->stff_ad^2^2`; stff_fn "v"] STFF_CLASS_HECKE_EIGEN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(ISPECL
     [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev;
      `cbd_ktypes (k:A ring)`; `nn':A->bool`; `a':(A->bool)->complex`;
      `b':(A->bool)->complex`; `chi':(A->real)->complex^2^2->complex`;
      `cht':(stff_ia^2^2->complex)->complex`; `pr:A->bool`;
      `rr:num->stff_ad^2^2`; stff_fn "v'"] STFF_CLASS_HECKE_EIGEN) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The K-types agree on the compact groups at the infinite places: right     *)
(* translation by mt for the pairs (v',v) and (v,v) (STFF_KTYPE_PAIRING)     *)
(* gives chi' w mt = D * cnj(chi w (adj mt)) = chi w mt, the two pairings    *)
(* being nonzero.                                                            *)
(* ------------------------------------------------------------------------- *)

let STFF_CLASS_PAIR_KTYPE = prove
 (`!(k:A ring) alpha beta s0 xc md s lev nn a b chi cht nn' a' b' chi' cht'
    (v:stff_ad^2^2->complex) v' w mt.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
               ((nn,a,b),chi,cht) /\
        v' IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                ((nn',a',b'),chi',cht') /\
        ~(measure_integral (weighted_measure k s0 md)
            (\x. cnj(v x) * v' x) = Cx(&0)) /\
        w IN infinite_places k /\ mt IN arch_row_isometry0 k w
        ==> chi w mt = chi' w mt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;8;9]) THEN
    LABEL_TAC "nz" (el 7 l) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP GPS_CLASS_MEMBER (el 5 l))) THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP GPS_CLASS_MEMBER (el 6 l))) THEN
    ASSUME_TAC(CONJUNCT1
     (MATCH_MP MEASURE_INTEGRAL_CNJ_MUL_NONZERO (el 7 l))) THEN
    MP_TAC(SPEC `w:A->real` (CONJUNCT1(CONJUNCT2
      (REWRITE_RULE[cbd_class_space; IN_ELIM_THM] (el 6 l))))) THEN
    MP_TAC(SPEC `w:A->real` (CONJUNCT1(CONJUNCT2
      (REWRITE_RULE[cbd_class_space; IN_ELIM_THM] (el 5 l)))))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the two pairings as integrals over the slab domain, both nonzero *)
  USE_THEN "nz" MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; `md:real`;
    stff_fn "v"; stff_fn "v'"] STFF_PAIRING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(LABEL_TAC "n1") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    stff_fn "v"] STFF_SELF_PAIRING_NONZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; `md:real`;
    stff_fn "v"; stff_fn "v"] STFF_PAIRING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(LABEL_TAC "n2") THEN
  (* right translation by mt in the two pairings *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    `w:A->real`; `(chi':(A->real)->complex^2^2->complex) w`;
    `(chi:(A->real)->complex^2^2->complex) w`; `mt:complex^2^2`;
    stff_fn "v'"; stff_fn "v"] STFF_KTYPE_PAIRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    `w:A->real`; `(chi:(A->real)->complex^2^2->complex) w`;
    `(chi:(A->real)->complex^2^2->complex) w`; `mt:complex^2^2`;
    stff_fn "v"; stff_fn "v"] STFF_KTYPE_PAIRING) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "n1" MP_TAC THEN USE_THEN "n2" MP_TAC THEN
  MATCH_ACCEPT_TAC(COMPLEX_FIELD
   `~(p2 = Cx(&0)) ==> ~(p1 = Cx(&0))
    ==> c2 * p2 = d * e * p2 ==> c1 * p1 = d * e * p1 ==> c2 = c1`));;

(* ------------------------------------------------------------------------- *)
(* The characters of the archimedean algebra agree: the operator of a level  *)
(* unit acts on a class space by the scalar c * cht fa                       *)
(* (GPS_CLASS_LEVEL_UNIT), its adjoint is the operator of the flat           *)
(* (STFF_CONV_OP_ADJOINT), which maps the class space of v' into itself      *)
(* (STF_STABLE).                                                             *)
(* ------------------------------------------------------------------------- *)

let STFF_CLASS_PAIR_ALGEBRA = prove
 (`!(k:A ring) alpha beta s0 xc md s lev nn a b chi cht nn' a' b' chi' cht'
    (v:stff_ad^2^2->complex) v' fa.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        v IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
               ((nn,a,b),chi,cht) /\
        v' IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                ((nn',a',b'),chi',cht') /\
        ~(measure_integral (weighted_measure k s0 md)
            (\x. cnj(v x) * v' x) = Cx(&0)) /\
        fa IN cbd_arch_algebra k (cbd_ktypes k)
        ==> cht fa = cht' fa`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC l THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP GPS_CLASS_MEMBER (el 5 l)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev]
    GPS_CLASS_LEVEL_UNIT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lu"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; stff_lev;
    `fa:stff_ia^2^2->complex`] STF_LEVEL_UNIT_TEST_FN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; stff_lev; `s:(A->bool)->bool`;
    `md:real`;
    `cbd_level_unit (k:A ring) (lev:stff_ad^2^2->bool)
       (fa:stff_ia^2^2->complex)`] STF_FLAT_TEST_FN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; stff_s0; stff_xc; `s:(A->bool)->bool`; stff_lev; stff_tbl']
   GPS_CLASS_SUBSPACE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "wadd") (LABEL_TAC "wmul"))) THEN
  SUBGOAL_THEN `~(Cx c0 = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN UNDISCH_TAC `&0 < c0` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [stff_cxi; stff_ipl;
    mk_comb(`cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)`,
            stff_tbl');
    `conv_op (k:A ring)
       (cbd_level_unit k (lev:stff_ad^2^2->bool)
          (fa:stff_ia^2^2->complex))`;
    `conv_op (k:A ring)
       (spectrum_flat k md
          (cbd_level_unit k (lev:stff_ad^2^2->bool)
             (fa:stff_ia^2^2->complex)))`;
    `Cx c0 * (cht:(stff_ia^2^2->complex)->complex) fa`;
    `Cx c0 * (cht':(stff_ia^2^2->complex)->complex) fa`;
    stff_fn "v"; stff_fn "v'"] IPS_ADJOINT_EIGENVALUES_EQ_ON_SUBSPACE) THEN
  ANTS_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL]] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GPS_CONT_MEMBERS_IPS_SPACE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SUBSET] THEN GEN_TAC THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP GPS_CLASS_MEMBER);
    USE_THEN "wadd" ACCEPT_TAC;
    USE_THEN "wmul" ACCEPT_TAC;
    X_GEN_TAC (stff_fn "u") THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
      stff_lev; `s:(A->bool)->bool`; `s:(A->bool)->bool`; stff_tbl';
      `spectrum_flat (k:A ring) md
         (cbd_level_unit k (lev:stff_ad^2^2->bool)
            (fa:stff_ia^2^2->complex))`;
      stff_fn "u"] STF_STABLE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [stff_fn "u"; stff_fn "w"] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
      `s:(A->bool)->bool`; stff_lev; `s:(A->bool)->bool`;
      `cbd_level_unit (k:A ring) (lev:stff_ad^2^2->bool)
         (fa:stff_ia^2^2->complex)`;
      stff_fn "u"; stff_fn "w"] STFF_CONV_OP_ADJOINT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    X_GEN_TAC (stff_fn "u") THEN DISCH_TAC THEN
    USE_THEN "lu" (MP_TAC o ISPECL
     [stff_s0; stff_xc; rand(rator stff_tbl');
      `chi':(A->real)->complex^2^2->complex`;
      `cht':(stff_ia^2^2->complex)->complex`;
      `fa:stff_ia^2^2->complex`; stff_fn "u"]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "lu" (MP_TAC o ISPECL
     [stff_s0; stff_xc; rand(rator stff_tbl);
      `chi:(A->real)->complex^2^2->complex`;
      `cht:(stff_ia^2^2->complex)->complex`;
      `fa:stff_ia^2^2->complex`; stff_fn "v"]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_ORTHOGONAL: if two class spaces are not orthogonal, the tables  *)
(* agree where it matters (the three lemmas above), so the spaces are equal  *)
(* (STFF_CLASS_SPACE_MONO in both directions).                               *)
(* ------------------------------------------------------------------------- *)

let STFF_CLASS_ORTHOGONAL_COMPONENTS = prove
 (`!(k:A ring) alpha beta s0 xc md s lev nn a b chi cht nn' a' b' chi' cht'.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        chi IN cbd_ktypes k /\ chi' IN cbd_ktypes k
        ==> cbd_class_space k s0 xc lev s (cbd_ktypes k)
              ((nn,a,b),chi,cht) =
            cbd_class_space k s0 xc lev s (cbd_ktypes k)
              ((nn',a',b'),chi',cht') \/
            (!v v'. v IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                           ((nn,a,b),chi,cht) /\
                    v' IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                            ((nn',a',b'),chi',cht')
                    ==> measure_integral (weighted_measure k s0 md)
                          (\x. cnj(v x) * v' x) = Cx(&0))`,
  let pair_tac th extra =
    MP_TAC(ISPECL (stff_pairv @ extra) th) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> p \/ q`) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN (stff_fn "v") (X_CHOOSE_THEN (stff_fn "v'")
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(!pr. prime_ideal (ring_of_integers (k:A ring)) pr /\
          ~(pr = {ring_0 k}) /\ ~(pr IN s)
          ==> (a:(A->bool)->complex) pr = a' pr /\
              (b:(A->bool)->complex) pr = b' pr) /\
    (!w mt. w IN infinite_places k /\ mt IN arch_row_isometry0 k w
            ==> (chi:(A->real)->complex^2^2->complex) w mt = chi' w mt) /\
    (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
          ==> (cht:(stff_ia^2^2->complex)->complex) fa = cht' fa)`
  (CONJUNCTS_THEN2 (LABEL_TAC "e1")
    (CONJUNCTS_THEN2 (LABEL_TAC "e3") (LABEL_TAC "e4"))) THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `pr:A->bool` THEN STRIP_TAC THEN
      pair_tac STFF_CLASS_PAIR_HECKE [`pr:A->bool`];
      MAP_EVERY X_GEN_TAC [`w:A->real`; `mt:complex^2^2`] THEN
      STRIP_TAC THEN
      pair_tac STFF_CLASS_PAIR_KTYPE [`w:A->real`; `mt:complex^2^2`];
      X_GEN_TAC `fa:stff_ia^2^2->complex` THEN STRIP_TAC THEN
      pair_tac STFF_CLASS_PAIR_ALGEBRA [`fa:stff_ia^2^2->complex`]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[SUBSET] THEN CONJ_TAC THEN
  MATCH_MP_TAC STFF_CLASS_SPACE_MONO THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    FIRST (map (fun l -> USE_THEN l (fun e -> REWRITE_TAC[MATCH_MP e th]))
               ["e1"; "e3"; "e4"])));;

let STF_CLASS_ORTHOGONAL = prove
 (`!(k:A ring) alpha beta s0 xc md s lev tb tb'.
    number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\
    has_modulus k xc md /\ cbd_level k s lev /\
    FST(SND tb) IN (cbd_ktypes k) /\ FST(SND tb') IN (cbd_ktypes k)
    ==> (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) = (cbd_class_space
        k s0 xc lev s (cbd_ktypes k) tb') \/
        (!v v'. v IN (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) /\ v'
            IN (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb')
                ==> measure_integral (weighted_measure k s0 md) (\x. cnj(v x)
                    * v' x) = Cx(&0))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC STFF_CLASS_ORTHOGONAL_COMPONENTS);;

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_DISJOINT: two classes with a common nonzero member are equal:   *)
(* otherwise they are orthogonal, and the member is orthogonal to itself.    *)
(* ------------------------------------------------------------------------- *)

let STF_CLASS_DISJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md s lev W1 W2
     (v:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex).
      number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
      hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
      W1 IN cbd_classes k s0 xc lev s (cbd_ktypes k) /\
      W2 IN cbd_classes k s0 xc lev s (cbd_ktypes k) /\
      v IN W1 /\ v IN W2 /\ ~(v = (\g. Cx(&0)))
      ==> W1 = W2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4]) THEN
    MAP_EVERY MP_TAC [el 9 l; el 8 l; el 7 l] THEN
    MP_TAC (el 6 l) THEN MP_TAC (el 5 l)) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
   (X_CHOOSE_THEN `chi1:(A->real)->complex^2^2->complex`
     (X_CHOOSE_THEN `cht1:(stff_ia^2^2->complex)->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
   (X_CHOOSE_THEN `chi2:(A->real)->complex^2^2->complex`
     (X_CHOOSE_THEN `cht2:(stff_ia^2^2->complex)->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)))))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT1(MATCH_MP GPS_CLASS_MEMBER th))) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    `s:(A->bool)->bool`; stff_lev;
    `(ev1:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
     (chi1:(A->real)->complex^2^2->complex),
     (cht1:(stff_ia^2^2->complex)->complex)`;
    `(ev2:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
     (chi2:(A->real)->complex^2^2->complex),
     (cht2:(stff_ia^2^2->complex)->complex)`] STF_CLASS_ORTHOGONAL) THEN
  REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
   (MP_TAC o SPECL [stff_fn "v"; stff_fn "v"])) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
    stff_fn "v"] STFF_SELF_PAIRING_NONZERO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_ACCEPT_TAC(TAUT `~p ==> p ==> q`));;

(* ========================================================================= *)
(* The operator S = R(flat f) R(f) of an annihilated test function.          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* STF_EIGEN_CUSP: an eigenvector of S for a nonzero eigenvalue is           *)
(* cuspidal, right invariant under the level and an eigenvector of           *)
(* conv_op k (flat f * f).                                                   *)
(* ------------------------------------------------------------------------- *)

let stff_nuz = `nuz:stff_ad measure_space`;;
let stff_omega = `omega:stff_ad->bool`;;
let stff_fl = `spectrum_flat (k:A ring) md (f:stff_ad^2^2->complex)`;;

(* ------------------------------------------------------------------------- *)
(* The convolution of two test functions kills constant terms if the first   *)
(* does (the operator of the convolution is the composition; right           *)
(* convolution keeps the left invariance and the central character:          *)
(* IS_LS_XI_FUNCTION_CONV_OP of FLT/spectralcuspintegral.ml).                *)
(* ------------------------------------------------------------------------- *)

let STFF_CONVOLUTION_KILLS = prove
 (`!(k:A ring) xc lev s1 (h1:stff_ad^2^2->complex) h2.
        number_field k /\
        cbd_test_fn k (cbd_ktypes k) lev s1 h1 /\
        cbd_test_fn k (cbd_ktypes k) lev s1 h2 /\
        cbd_kills_constant_terms k xc h1
        ==> cbd_kills_constant_terms k xc (cbd_convolution k h1 h2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC (el 0 l) THEN
    CONJUNCTS_THEN ASSUME_TAC
     (MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT (el 1 l)) THEN
    CONJUNCTS_THEN ASSUME_TAC
     (MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT (el 2 l)) THEN
    LABEL_TAC "kl"
     (GEN_REWRITE_RULE I [cbd_kills_constant_terms] (el 3 l))) THEN
  REWRITE_TAC[cbd_kills_constant_terms] THEN
  X_GEN_TAC (stff_fn "ph") THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; stff_fn "h1"; stff_fn "h2"; stff_fn "ph"]
    STF_CONVOLUTION_CONV_OP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "kl" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC IS_LS_XI_FUNCTION_CONV_OP THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    MATCH_MP_TAC STA_CONV_OP_CONTINUOUS THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* On the continuous members the operator S = R(flat f) R(f) of the          *)
(* statements is the operator of the convolution flat f * f                  *)
(* (STF_OPERATOR_CONV_OP, STF_CONVOLUTION_CONV_OP), so the eigenspaces       *)
(* are the same.                                                             *)
(* ------------------------------------------------------------------------- *)

let stff_sop =
 `\u. integral_operator (weighted_measure (k:A ring) s0 md)
        (cbd_weighted_kernel k nuz omega alpha beta xc md
           (spectrum_flat k md f))
        (integral_operator (weighted_measure k s0 md)
           (cbd_weighted_kernel k nuz omega alpha beta xc md f) u)`;;

let stff_sopv =
 [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_nuz; stff_omega;
  stff_xc; `md:real`; `s:(A->bool)->bool`; stff_lev; `s1:(A->bool)->bool`;
  stff_fn "f"];;

let STFF_SOP_CONV_OP = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md s lev s1 f u.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        &0 < cbd_central_volume k nuz omega alpha beta /\
        cbd_level k s lev /\ cbd_test_fn k (cbd_ktypes k) lev s1 f /\
        u IN cbd_cont_members k s0 xc
        ==> integral_operator (weighted_measure k s0 md)
              (cbd_weighted_kernel k nuz omega alpha beta xc md
                 (spectrum_flat k md f))
              (integral_operator (weighted_measure k s0 md)
                 (cbd_weighted_kernel k nuz omega alpha beta xc md f) u) =
            conv_op k (cbd_convolution k (spectrum_flat k md f) f) u`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `is_slab_fundamental_domain (k:A ring) alpha beta s0`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; stff_s0; stff_xc; stff_fn "u"]
    STFF_CONT_MEMBER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev;
                 `s1:(A->bool)->bool`; `md:real`; stff_fn "f"]
    STF_FLAT_TEST_FN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s1:(A->bool)->bool`; stff_fn "f"]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                 `s1:(A->bool)->bool`; stff_fl]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc;
                 `md:real`; stff_fn "f"; stff_fn "u"]
    STF_CONV_OP_CONT_MEMBER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_nuz;
                 stff_omega; stff_xc; `md:real`; stff_fn "f"; stff_fn "u"]
    STF_OPERATOR_CONV_OP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_nuz;
                 stff_omega; stff_xc; `md:real`; stff_fl;
                 `conv_op (k:A ring) (f:stff_ad^2^2->complex)
                    (u:stff_ad^2^2->complex)`]
    STF_OPERATOR_CONV_OP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC STF_CONVOLUTION_CONV_OP THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let STFF_SOP_EIGENSPACE = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md s lev s1 f.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        &0 < cbd_central_volume k nuz omega alpha beta /\
        cbd_level k s lev /\ cbd_test_fn k (cbd_ktypes k) lev s1 f
        ==> !lam. ips_eigenspace (cbd_cont_members k s0 xc)
                    (\u. integral_operator (weighted_measure k s0 md)
                           (cbd_weighted_kernel k nuz omega alpha beta xc md
                              (spectrum_flat k md f))
                           (integral_operator (weighted_measure k s0 md)
                              (cbd_weighted_kernel k nuz omega alpha beta
                                 xc md f) u)) lam =
                  ips_eigenspace (cbd_cont_members k s0 xc)
                    (conv_op k (cbd_convolution k (spectrum_flat k md f) f))
                    lam`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN GEN_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN
  X_GEN_TAC (stff_fn "u") THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL (stff_sopv @ [stff_fn "u"]) STFF_SOP_CONV_OP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_BASIS: the union over the nonzero eigenvalues lam of the        *)
(* eigenbases of STFF_EIGEN_BASIS for F = flat f * f. Distinct eigenspaces   *)
(* of S are orthogonal because S is symmetric (STF_SPECTRAL).                *)
(* ------------------------------------------------------------------------- *)

let stff_cf =
 `cbd_convolution (k:A ring) (spectrum_flat k md f)
    (f:stff_ad^2^2->complex)`;;

let STF_CLASS_BASIS = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a s lev s1 f.
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f /\
    cbd_annihilated k a md f
    ==> ?bas. bas SUBSET (cbd_cont_members k s0 xc) /\
              ips_orthonormal (\u v. measure_integral (weighted_measure k s0
                  md) (\x. cnj(u x) * v x)) bas /\
              (!e. e IN bas
                   ==> ?lam. ~(lam = Cx(&0)) /\
                         e IN ips_eigenspace (cbd_cont_members k s0 xc) (\u.
                             (integral_operator (weighted_measure k s0 md)
                             (cbd_weighted_kernel k nuz omega alpha beta xc
                             md (spectrum_flat k md f))) ((integral_operator
                             (weighted_measure k s0 md) (cbd_weighted_kernel
                             k nuz omega alpha beta xc md f)) u)) lam) /\
              (!lam. ~(lam = Cx(&0))
                     ==> ips_eigenspace (cbd_cont_members k s0 xc) (\u.
                         (integral_operator (weighted_measure k s0 md)
                         (cbd_weighted_kernel k nuz omega alpha beta xc md
                         (spectrum_flat k md f))) ((integral_operator
                         (weighted_measure k s0 md) (cbd_weighted_kernel k
                         nuz omega alpha beta xc md f)) u)) lam SUBSET
                         ips_span bas) /\
              (!e. e IN bas
                   ==> ?ev chi cht fa.
                         chi IN (cbd_ktypes k) /\ fa IN cbd_arch_algebra k
                             (cbd_ktypes k) /\
                         ~(cht fa = Cx(&0)) /\
                         e IN (cbd_class_space k s0 xc lev s (cbd_ktypes k)
                             (ev,chi,cht)))`,
  let bf_tac lam ttac =
    USE_THEN "bf" (MP_TAC o SPEC lam) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ttac] in
  let mem_tac lam e =
    bf_tac lam (MP_TAC o SPEC e o GEN_REWRITE_RULE I [SUBSET] o
                CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `is_slab_fundamental_domain (k:A ring) alpha beta s0`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_annihilated]) THEN
  (* flat f and F = flat f * f are test functions *)
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev;
                 `s1:(A->bool)->bool`; `md:real`; stff_fn "f"]
    STF_FLAT_TEST_FN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; stff_lev;
                 `s1:(A->bool)->bool`; stff_fl; stff_fn "f"]
    STF_CONVOLUTION_TEST_FN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* F kills constant terms, as flat f does *)
  MP_TAC(ISPECL [`k:A ring`; stff_xc; `a:A`; stff_fl] ANN_KILLS) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stff_lev;
                   `s1:(A->bool)->bool`; stff_fl]
      STF_TEST_FN_CONTINUOUS_COMPACT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; stff_xc; stff_lev; `s1:(A->bool)->bool`;
                 stff_fl; stff_fn "f"] STFF_CONVOLUTION_KILLS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the space and the symmetry of S *)
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_nuz;
                 stff_omega; stff_xc; `md:real`; `a:A`; stff_fn "f"]
    STF_SPECTRAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC STF_TEST_FN_FACTORIZABLE THEN
    MAP_EVERY EXISTS_TAC
     [`cbd_ktypes (k:A ring)`; stff_lev; `s1:(A->bool)->bool`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)))] THEN
  (* the eigenspaces of S are those of conv_op k F *)
  MP_TAC(ISPECL stff_sopv STFF_SOP_EIGENSPACE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "es")] THEN
  USE_THEN "es" (fun th -> REWRITE_TAC[th]) THEN
  (* an eigenbasis bf lam of each eigenspace *)
  MP_TAC(GEN_REWRITE_RULE I [SKOLEM_THM]
   (GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]
     (GEN `lam:complex` (ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; stff_s0; stff_xc; `md:real`;
        `s:(A->bool)->bool`; stff_lev; `s1:(A->bool)->bool`; stff_cf;
        `lam:complex`] STFF_EIGEN_BASIS)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:complex->(stff_ad^2^2->complex)->bool`
   (LABEL_TAC "bf")) THEN
  EXISTS_TAC
   `UNIONS {(bf:complex->(stff_ad^2^2->complex)->bool) lam |
            lam IN {z | ~(z = Cx(&0))}}` THEN
  REPEAT CONJ_TAC THENL
   [(* in the continuous members *)
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC (stff_fn "e") THEN
    DISCH_THEN(X_CHOOSE_THEN `lam:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    bf_tac `lam:complex`
     (MP_TAC o SPEC (stff_fn "e") o GEN_REWRITE_RULE I [SUBSET] o
      CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN SIMP_TAC[];
    (* orthonormal *)
    MP_TAC(ISPECL
     [stff_ipl; `{z | ~(z = Cx(&0))}`;
      `bf:complex->(stff_ad^2^2->complex)->bool`]
     IPS_ORTHONORMAL_UNIONS) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `lam:complex` THEN DISCH_TAC THEN
      bf_tac `lam:complex` (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2);
      MAP_EVERY X_GEN_TAC
       [`lam:complex`; `lam':complex`; stff_fn "e"; stff_fn "e'"] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL
       [stff_cxi; stff_ipl; stff_sop; `lam:complex`; `lam':complex`;
        stff_fn "e"; stff_fn "e'"]
       IPS_SYMMETRIC_EIGENSPACES_ORTHOGONAL) THEN
      ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
      USE_THEN "es" (fun th -> REWRITE_TAC[th]) THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        mem_tac `lam:complex` (stff_fn "e");
        mem_tac `lam':complex` (stff_fn "e'");
        FIRST_ASSUM ACCEPT_TAC]];
    (* the members are eigenvectors *)
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC (stff_fn "e") THEN
    DISCH_THEN(X_CHOOSE_THEN `lam:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `lam:complex` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; mem_tac `lam:complex` (stff_fn "e")];
    (* the eigenspaces are in the span *)
    X_GEN_TAC `lam:complex` THEN DISCH_TAC THEN
    bf_tac `lam:complex`
     (SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC STFF_SPAN_MONO THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC (stff_fn "e") THEN DISCH_TAC THEN
    EXISTS_TAC `lam:complex` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* the members lie in class spaces *)
    REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC (stff_fn "e") THEN
    DISCH_THEN(X_CHOOSE_THEN `lam:complex`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    bf_tac `lam:complex`
     (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The state of the parser as it was.                                        *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "stff_ad";;
remove_type_abbrev "stff_ia";;
the_interface := cbd_stf_forms_saved_interface;;
type_invention_error := cbd_stf_forms_saved_tie;;
