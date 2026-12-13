(* ========================================================================= *)
(* The diagonal of the kernel and the simple trace formula in class form     *)
(* (the Langlands-Tunnell theorem: cyclic base change for GL2 by a cuspidal  *)
(* simple trace formula; the untwisted trace formula STF_UNTWISTED).         *)
(*                                                                           *)
(* Setting: k a number field; G = GL2 of the adeles of k; s0 a slab          *)
(* fundamental domain of G modulo GL2(k); WM the weighted measure of s0 (the *)
(* Haar measure on s0 with the density |det x|^(-md)); xc a Hecke character  *)
(* of modulus md; KER(f,x,y) the kernel with central character xc of a test  *)
(* function f (cbd_kernel); KW(f) the kernel of R(f) = conv_op k f on L2 of  *)
(* WM (cbd_weighted_kernel); VOL the central volume; f1 * f2 the             *)
(* convolution (cbd_convolution).                                            *)
(*                                                                           *)
(*  STF_DIAGONAL: for annihilated finite sums f1, f2 of factorizable test    *)
(*    functions and an orthonormal family bas of continuous members that     *)
(*    carries the rows of KW(f2), the diagonal terms <e, R(f1) R(f2) e>,     *)
(*    e in bas, are summable (unordered) with the sum                        *)
(*    VOL^-1 * (the integral over s0 of KER(f1 * f2,x,x))                    *)
(*    (INTEGRAL_OPERATOR_TRACE_PRODUCT of FLT/cbd_hs_trace.ml at the         *)
(*    kernels KW(f1), KW(f2); in the iterated integral the weights cancel    *)
(*    and the inner integral is GPS_KERNEL_COMPOSE at (x,x)).                *)
(*  STF_ELLIPTIC_DIAGONAL: for a continuous f of compact support whose       *)
(*    kernel has only elliptic terms on the diagonal (cbd_elliptic_only),    *)
(*    the elliptic side is the integral over s0 of KER(f,x,x)                *)
(*    (GPS_KERNEL_PARTS at the points (x, z.x)).                             *)
(*  STF_CLASS_TRACE: for test functions f1, f2 of a level, annihilated, and  *)
(*    an orthonormal family bas of eigenvectors of R(flat f2) R(f2) for the  *)
(*    eigenvalues other than 0 that spans these eigenspaces and whose        *)
(*    members lie in class spaces, the guarded trace conv_trace_on of        *)
(*    f1 * f2 on a class W is the finite sum of the diagonal terms over the  *)
(*    members of bas in W. (A class that meets bas has a finite basis by     *)
(*    GPS_FINDIM; the trace is taken over a finite orthonormal spanning set  *)
(*    of W, IPS_MODULE_TRACE_ORTHONORMAL; a member of W orthogonal to the    *)
(*    members of bas in W is orthogonal to all of bas, because different     *)
(*    classes are orthogonal, and is killed by R(f2), by the last clause of  *)
(*    STF_SPECTRAL. A class without a finite basis does not meet bas and its *)
(*    guarded trace is 0.)                                                   *)
(*  STF_UNTWISTED_SPECTRAL: the class traces of f1 * f2 are summable over    *)
(*    the classes and VOL times their sum is the integral over s0 of         *)
(*    KER(f1 * f2,x,x) (the basis of STF_CLASS_BASIS for f2; STF_ROWS and    *)
(*    STF_DIAGONAL give the sum over the basis; it is regrouped by classes,  *)
(*    FAMILY_SUMS_PARTITION, and each block is a class trace).               *)
(*  STF_UNTWISTED: under cbd_elliptic_only for f1 * f2 that integral is the  *)
(*    elliptic side: the simple trace formula.                               *)
(*  STF_HS_SUMMABLE: the class traces of (flat f) * f are summable.          *)
(*                                                                           *)
(* In the order of the file: general lemmas (finite orthonormal spanning     *)
(* sets in an inner product space: IPS_ORTHONORMAL_SPAN_INNER,               *)
(* IPS_ORTHONORMAL_SUBSET_FINITE, IPS_SEMI_INNER_VSUM_INDEXED,               *)
(* IPS_LINEAR_VSUM_INDEXED, IPS_TRACE_ORTHONORMAL_SUBFAMILY, which           *)
(* FLT/cbd_stf_twisted_spectral.ml uses too); shared terms and small         *)
(* facts; the diagonal; the elliptic diagonal; the class trace; the three    *)
(* derived statements.                                                       *)
(*                                                                           *)
(* It builds on FLT/cbd_gps_decay.ml and FLT/cbd_gps_domain.ml               *)
(* (helper facts on GL2 of the adeles, the slab domains, the weighted        *)
(* measure and the continuous members), the kernel                           *)
(* (FLT/cbd_gps_kernel.ml, cbd_gps_kernel_folded.ml), the class spaces       *)
(* (FLT/cbd_gps_class.ml), the test functions                                *)
(* (FLT/cbd_stf_testfn.ml, cbd_stf_convolution.ml), STF_STABLE               *)
(* (FLT/cbd_stf_action.ml), the operator R(f) and its spectrum               *)
(* (FLT/cbd_stf_operator.ml) and the files on Hilbert spaces.                *)
(*                                                                           *)
(* The file uses ORB_VOLUME (FLT/cbd_orb_characters.ml);                     *)
(* STF_CLASS_ORTHOGONAL, STF_CLASS_BASIS (FLT/cbd_stf_forms.ml).             *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(* ========================================================================= *)

let cbd_stf_trace_saved_tie = !type_invention_error;;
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
needs "FLT/measurel2operator.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspadj.ml";;
type_invention_error := false;;
needs "FLT/idelemaxcompact.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_decay.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* The files on Hilbert spaces: inner product spaces                         *)
(* (IPS_SPACE_IMP_SEMI_SPACE, IPS_SPACE_SUBSPACE, IPS_SEMI_INNER_ZERO,       *)
(* IPS_SEMI_INNER_SELF, IPS_SEMI_INNER_RSUB, IPS_SEMI_SUB,                   *)
(* IPS_CLOSURE_SUBSET, IPS_ORTHONORMAL_BASIS_INNER,                          *)
(* IPS_BESSEL_INEQUALITY_FINITE), finite dimension and the trace             *)
(* (IPS_FINITE_DIMENSIONAL_MODULE_BASIS,                                     *)
(* IPS_FINITE_DIMENSIONAL_ORTHONORMAL_BASIS, IPS_MODULE_TRACE_ORTHONORMAL),  *)
(* INTEGRAL_OPERATOR_TRACE_PRODUCT.                                          *)
type_invention_error := false;;
needs "FLT/cbd_hs_inner.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_findim.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_trace.ml";;
(* GPS_KERNEL_PARTS and the lemmas GPSK_ADET_POS, GPSK_COMPACT_IN_CARRIER;   *)
(* GPS_KERNEL_COMPOSE, GPS_CONVOLUTION_CONTINUOUS_COMPACT (the last two in   *)
(* the constants of FLT/cbd_defs.ml).                                        *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_kernel_folded.ml";;
(* STF_TEST_FN_CONTINUOUS_COMPACT, STF_TEST_FN_FACTORIZABLE,                 *)
(* STF_CONVOLUTION_CONV_OP, STF_FLAT_ANNIHILATED and the lemma               *)
(* MEASURE_INTEGRAL_EQ_ON_CARRIER; STF_FLAT_TEST_FN.                         *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* GPS_CLASS_MEMBER, GPS_CLASS_SUBSPACE, GPS_FINDIM.                         *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* STF_STABLE.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
(* STF_OPERATOR_KERNEL, STF_OPERATOR_CONV_OP, STF_SPECTRAL, STF_ROWS and the *)
(* small facts STFOP_WEIGHT_CANCEL, STFOP_INV_CANCEL.                        *)
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
(* ORB_VOLUME.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
(* STF_CLASS_ORTHOGONAL, STF_CLASS_BASIS.                                    *)
type_invention_error := false;;
needs "FLT/cbd_stf_forms.ml";;
(* SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS and CONV_OP_ADD_CMUL_OF_CONTINUOUS   *)
(* (loaded by the lines above already; named here because this file uses     *)
(* them).                                                                    *)
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspliftconv.ml";;
type_invention_error := true;;

let cbd_stf_trace_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The type of the adeles of k:A ring (parsing only; removed at the end of   *)
(* the file).                                                                *)

new_type_abbrev("stftr_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* x IN s from two assumptions x IN c and c SUBSET s.                        *)

let (STFTR_IN_SUBSET_TAC:tactic) =
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if is_comb tm && is_comb(rator tm) && is_const(rator(rator tm)) &&
       fst(dest_const(rator(rator tm))) = "SUBSET"
    then MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET] th) THEN
         FIRST_ASSUM ACCEPT_TAC
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* A space with a finite orthonormal spanning set b: Parseval for the form,  *)
(* and every orthonormal subset is finite (Bessel for its finite subsets     *)
(* against the members of b).                                                *)
(* ------------------------------------------------------------------------- *)

let IPS_ORTHONORMAL_SPAN_INNER = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) b x y.
        ips_semi_space s ip /\ FINITE b /\ b SUBSET s /\
        ips_orthonormal ip b /\ ips_span b = s /\ x IN s /\ y IN s
        ==> vsum b (\e. ip x e * ip e y) = ip x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `x:A->complex`; `y:A->complex`]
    IPS_ORTHONORMAL_BASIS_INNER) THEN
  ASM_SIMP_TAC[FAMILY_SUMS_FINITE_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ips_orthonormal_basis] THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `s:(A->complex)->bool`] IPS_CLOSURE_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN SET_TAC[]);;

let IPS_ORTHONORMAL_SUBSET_FINITE = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) b c.
        ips_semi_space s ip /\ FINITE b /\ b SUBSET s /\
        ips_orthonormal ip b /\ ips_span b = s /\
        c SUBSET s /\ ips_orthonormal ip c
        ==> FINITE c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:A->complex. x IN s /\ y IN s
                     ==> (ip:(A->complex)->(A->complex)->complex) y x =
                         cnj(ip x y)`
  (LABEL_TAC "sym") THENL
   [FIRST_ASSUM(ACCEPT_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [ips_semi_space]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:(A->complex)->bool.
        FINITE t /\ t SUBSET c ==> CARD t <= CARD(b:(A->complex)->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:(A->complex)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!e':A->complex.
        e' IN t
        ==> sum b (\e. norm((ip:(A->complex)->(A->complex)->complex) e' e)
                       pow 2) = &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `e':A->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(e':A->complex) IN c /\ e' IN s` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `b:(A->complex)->bool`; `e':A->complex`; `e':A->complex`]
        IPS_ORTHONORMAL_SPAN_INNER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(ip:(A->complex)->(A->complex)->complex) e' e' = Cx(&1)`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) c` THEN
        REWRITE_TAC[ips_orthonormal] THEN
        DISCH_THEN(MP_TAC o SPECL [`e':A->complex`; `e':A->complex`]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `vsum b (\e:A->complex.
                  (ip:(A->complex)->(A->complex)->complex) e' e * ip e e') =
        vsum b (\e. Cx(norm(ip e' e) pow 2))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `(e:A->complex) IN s` ASSUME_TAC THENL
         [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
        USE_THEN "sym" (MP_TAC o SPECL [`e':A->complex`; `e:A->complex`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[COMPLEX_MUL_CNJ; CX_POW];
        REWRITE_TAC[VSUM_CX; CX_INJ]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e:A->complex.
        e IN b
        ==> sum t (\e'. norm((ip:(A->complex)->(A->complex)->complex) e' e)
                        pow 2) <= &1`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(e:A->complex) IN s` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `t:(A->complex)->bool`; `e:A->complex`]
        IPS_BESSEL_INEQUALITY_FINITE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
        UNDISCH_TAC
         `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) c` THEN
        REWRITE_TAC[ips_orthonormal] THEN DISCH_TAC THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SMT_TAC[SUBSET];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `b = &1 ==> a <= b ==> a <= &1`) THEN
      MP_TAC(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `e:A->complex`] IPS_SEMI_INNER_SELF) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) b` THEN
      REWRITE_TAC[ips_orthonormal] THEN
      DISCH_THEN(MP_TAC o SPECL [`e:A->complex`; `e:A->complex`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[CX_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "sym" (K ALL_TAC) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    ASM_SIMP_TAC[CARD_EQ_SUM] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum t (\e':A->complex.
        sum b (\e. norm((ip:(A->complex)->(A->complex)->complex) e' e)
                   pow 2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\(e':A->complex) (e:A->complex).
         norm((ip:(A->complex)->(A->complex)->complex) e' e) pow 2`;
      `t:(A->complex)->bool`; `b:(A->complex)->bool`] SUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`CARD(b:(A->complex)->bool) + 1`; `c:(A->complex)->bool`]
    CHOOSE_SUBSET_STRONG) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(A->complex)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:(A->complex)->bool`) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The form and a linear operator on finite linear combinations of an        *)
(* indexed family.                                                           *)
(* ------------------------------------------------------------------------- *)

let IPS_SEMI_INNER_VSUM_INDEXED = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (cf:B->complex) (fam:B->A->complex) x k.
        ips_semi_space s ip /\ x IN s /\ FINITE k /\
        (!i. i IN k ==> fam i IN s)
        ==> (\a. vsum k (\i. cf i * fam i a)) IN s /\
            ip x (\a. vsum k (\i. cf i * fam i a)) =
            vsum k (\i. cf i * ip x (fam i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `x:A->complex`] IPS_SEMI_INNER_ZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ips_semi_space]);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:B`; `k:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP (CONJUNCT2 VSUM_CLAUSES) th]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o
    ISPECL [`(cf:B->complex) j`; `(fam:B->A->complex) j`] o
    el 2 o CONJUNCTS o GEN_REWRITE_RULE I [ips_semi_space]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    ISPECL [`\a:A. (cf:B->complex) j * (fam:B->A->complex) j a`;
            `\a:A. vsum k (\i. (cf:B->complex) i * (fam:B->A->complex) i a)`] o
    el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ips_semi_space]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    ISPECL [`x:A->complex`;
            `\a:A. (cf:B->complex) j * (fam:B->A->complex) j a`;
            `\a:A. vsum k (\i. (cf:B->complex) i * (fam:B->A->complex) i a)`] o
    el 4 o CONJUNCTS o GEN_REWRITE_RULE I [ips_semi_space]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    ISPECL [`(cf:B->complex) j`; `x:A->complex`; `(fam:B->A->complex) j`] o
    el 5 o CONJUNCTS o GEN_REWRITE_RULE I [ips_semi_space]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

let IPS_LINEAR_VSUM_INDEXED = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (t:(A->complex)->(A->complex)) (cf:B->complex) (fam:B->A->complex) k.
        ips_semi_space s ip /\ ips_linear s t /\ FINITE k /\
        (!i. i IN k ==> fam i IN s)
        ==> t (\a. vsum k (\i. cf i * fam i a)) =
            (\a. vsum k (\i. cf i * t (fam i) a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\a:A. Cx(&0)) IN (s:(A->complex)->bool)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ips_semi_space]);
    ALL_TAC] THEN
  SPEC_TAC(`k:B->bool`,`k:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    FIRST_ASSUM(MP_TAC o
      ISPECL [`Cx(&0)`; `\a:A. Cx(&0)`] o
      el 2 o CONJUNCTS o GEN_REWRITE_RULE I [ips_linear]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:B`; `k:B->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `cf:B->complex`; `fam:B->A->complex`; `\a:A. Cx(&0)`; `k:B->bool`]
    IPS_SEMI_INNER_VSUM_INDEXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP (CONJUNCT2 VSUM_CLAUSES) th]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o
    ISPECL [`(cf:B->complex) j`; `(fam:B->A->complex) j`] o
    el 2 o CONJUNCTS o GEN_REWRITE_RULE I [ips_semi_space]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    ISPECL [`\a:A. (cf:B->complex) j * (fam:B->A->complex) j a`;
            `\a:A. vsum k (\i. (cf:B->complex) i * (fam:B->A->complex) i a)`] o
    el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ips_linear]) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    ISPECL [`(cf:B->complex) j`; `(fam:B->A->complex) j`] o
    el 2 o CONJUNCTS o GEN_REWRITE_RULE I [ips_linear]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sum of ip e (t e) over a finite orthonormal spanning set b equals     *)
(* the sum over an orthonormal subfamily c when the linear operator t        *)
(* kills every vector orthogonal to c: with p the projection of x on the     *)
(* span of c, t x = t p.                                                     *)
(* ------------------------------------------------------------------------- *)

let IPS_TRACE_ORTHONORMAL_SUBFAMILY = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex) b c
    (t:(A->complex)->(A->complex)).
        ips_semi_space s ip /\ FINITE b /\ b SUBSET s /\
        ips_orthonormal ip b /\ ips_span b = s /\
        FINITE c /\ c SUBSET s /\ ips_orthonormal ip c /\
        ips_linear s t /\
        (!n. n IN s /\ (!e. e IN c ==> ip e n = Cx(&0))
             ==> t n = (\a. Cx(&0)))
        ==> vsum b (\e. ip e (t e)) = vsum c (\e. ip e (t e))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "kill" o check (is_forall o concl)) THEN
  SUBGOAL_THEN
   `!x:A->complex. x IN s ==> (t:(A->complex)->(A->complex)) x IN s`
  (LABEL_TAC "ts") THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ips_linear]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A->complex.
        x IN s
        ==> (t:(A->complex)->(A->complex)) x =
            (\a. vsum c (\e'. (ip:(A->complex)->(A->complex)->complex) e' x *
                              t e' a))`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `x:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\a:A. vsum c (\e':A->complex.
         (ip:(A->complex)->(A->complex)->complex) e' x * e' a)) IN s /\
      (!y:A->complex.
         y IN s
         ==> ip y (\a:A. vsum c (\e':A->complex. ip e' x * e' a)) =
             vsum c (\e'. ip e' x * ip y e'))`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pv")) THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
          `\e':A->complex.
              (ip:(A->complex)->(A->complex)->complex) e' x`;
          `\e':A->complex. e'`; `x:A->complex`; `c:(A->complex)->bool`]
          IPS_SEMI_INNER_VSUM_INDEXED) THEN
        REWRITE_TAC[] THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; SIMP_TAC[]];
        X_GEN_TAC `y:A->complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
          `\e':A->complex.
              (ip:(A->complex)->(A->complex)->complex) e' x`;
          `\e':A->complex. e'`; `y:A->complex`; `c:(A->complex)->bool`]
          IPS_SEMI_INNER_VSUM_INDEXED) THEN
        REWRITE_TAC[] THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM SUBSET]; SIMP_TAC[]]];
      ALL_TAC] THEN
    ABBREV_TAC
     `p = \a:A. vsum c (\e':A->complex.
            (ip:(A->complex)->(A->complex)->complex) e' x * e' a)` THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `x:A->complex`; `p:A->complex`] IPS_SEMI_SUB) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `!e:A->complex.
        e IN c
        ==> (ip:(A->complex)->(A->complex)->complex) e
              (\a:A. x a - p a) = Cx(&0)`
    ASSUME_TAC THENL
     [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(e:A->complex) IN s` ASSUME_TAC THENL
       [STFTR_IN_SUBSET_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
        `e:A->complex`; `x:A->complex`; `p:A->complex`]
        IPS_SEMI_INNER_RSUB) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "pv" (MP_TAC o SPEC `e:A->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `vsum c (\e':A->complex.
          (ip:(A->complex)->(A->complex)->complex) e' x * ip e e') =
        ip e x`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `vsum c (\e':A->complex.
            if e' = e
            then (ip:(A->complex)->(A->complex)->complex) e x
            else vec 0)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e':A->complex` THEN
          DISCH_TAC THEN REWRITE_TAC[] THEN
          UNDISCH_TAC
           `ips_orthonormal (ip:(A->complex)->(A->complex)->complex) c` THEN
          REWRITE_TAC[ips_orthonormal] THEN
          DISCH_THEN(MP_TAC o SPECL [`e:A->complex`; `e':A->complex`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          ASM_CASES_TAC `e':A->complex = e` THEN
          ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO;
                          COMPLEX_VEC_0];
          ASM_REWRITE_TAC[VSUM_DELTA]];
        REWRITE_TAC[COMPLEX_SUB_REFL]];
      ALL_TAC] THEN
    USE_THEN "kill" (MP_TAC o SPEC `\a:A. (x:A->complex) a - p a`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o
      ISPECL [`p:A->complex`; `\a:A. (x:A->complex) a - p a`] o
      el 1 o CONJUNCTS o GEN_REWRITE_RULE I [ips_linear]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(\a:A. (p:A->complex) a + (x a - p a)) = x`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_RID; ETA_AX] THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `t:(A->complex)->(A->complex)`;
      `\e':A->complex. (ip:(A->complex)->(A->complex)->complex) e' x`;
      `\e':A->complex. e'`; `c:(A->complex)->bool`]
      IPS_LINEAR_VSUM_INDEXED) THEN
    ASM_REWRITE_TAC[GSYM SUBSET];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum b (\e:A->complex.
      vsum c (\e':A->complex.
        (ip:(A->complex)->(A->complex)->complex) e' e *
        ip e ((t:(A->complex)->(A->complex)) e')))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e:A->complex) IN s` ASSUME_TAC THENL
     [STFTR_IN_SUBSET_TAC; ALL_TAC] THEN
    USE_THEN "key" (MP_TAC o SPEC `e:A->complex`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])] THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `\e':A->complex. (ip:(A->complex)->(A->complex)->complex) e' e`;
      `t:(A->complex)->(A->complex)`; `e:A->complex`;
      `c:(A->complex)->bool`] IPS_SEMI_INNER_VSUM_INDEXED) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `e':A->complex` THEN DISCH_TAC THEN
      USE_THEN "ts" MATCH_MP_TAC THEN STFTR_IN_SUBSET_TAC;
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(e:A->complex) (e':A->complex).
       (ip:(A->complex)->(A->complex)->complex) e' e *
       ip e ((t:(A->complex)->(A->complex)) e')`;
    `b:(A->complex)->bool`; `c:(A->complex)->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e':A->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(e':A->complex) IN s` ASSUME_TAC THENL
   [STFTR_IN_SUBSET_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(t:(A->complex)->(A->complex)) e' IN s` ASSUME_TAC THENL
   [USE_THEN "ts" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `e':A->complex`;
    `(t:(A->complex)->(A->complex)) e'`] IPS_ORTHONORMAL_SPAN_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* Shared terms and small facts.                                             *)
(* ========================================================================= *)

(* Terms shared by the proofs below: the variables of the statements at      *)
(* their types, and the chosen Haar measure of GL2 of the adeles of k        *)
(* restricted to the slab domain.                                            *)

let stftr_pt (n:string) = mk_var(n,`:stftr_ad^2^2`);;
let stftr_fn (n:string) = mk_var(n,`:stftr_ad^2^2->complex`);;
let stftr_s0 = `s0:stftr_ad^2^2->bool`;;
let stftr_xc = `xc:stftr_ad->complex`;;
let stftr_nuz = `nuz:(stftr_ad)measure_space`;;
let stftr_omega = `omega:stftr_ad->bool`;;
let stftr_m0 =
 `restrict_measure
    (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
    (s0:stftr_ad^2^2->bool)`;;

(* x IN t from assumptions x IN s and s SUBSET t, and the like.              *)

let (STFTR_SUBSET_TAC:tactic) =
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[];;

(* ------------------------------------------------------------------------- *)
(* A function that vanishes off a compact set of GL2 of the adeles vanishes  *)
(* off the group.                                                            *)
(* ------------------------------------------------------------------------- *)

let STFTR_COMPACT_SUPPORT_ZERO_OFF = prove
 (`!(k:A ring) (f:stftr_ad^2^2->complex).
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
        ==> !x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
                ==> f x = Cx(&0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[GPSK_COMPACT_IN_CARRIER]);;

(* ========================================================================= *)
(* STF_DIAGONAL: the trace of R(f1) composed with R(f2).                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inner integral: for x in G the integral over the weighted measure of  *)
(* y |-> KW(f1)(x,y) * KW(f2)(y,x) is the kernel of the convolution at       *)
(* (x,x), up to the weight of x and the central volume (the weights of y     *)
(* cancel; GPS_KERNEL_COMPOSE at (x,x)).                                     *)
(* ------------------------------------------------------------------------- *)

let STFTR_DIAGONAL_INNER = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md
    (f1:stftr_ad^2^2->complex) (f2:stftr_ad^2^2->complex) x.
        number_field k /\
        cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        &0 < cbd_central_volume k nuz omega alpha beta /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f1 /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f1 pt = Cx(&0)) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f2 /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f2 pt = Cx(&0)) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> measure_integral (weighted_measure k s0 md)
              (\y. cbd_weighted_kernel k nuz omega alpha beta xc md f1
                     (x,y) *
                   cbd_weighted_kernel k nuz omega alpha beta xc md f2
                     (y,x)) =
            Cx(inv(cbd_central_volume k nuz omega alpha beta)) *
            Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow md) *
            cbd_kernel k nuz omega xc (cbd_convolution k f1 f2) x x`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; `md:real`;
    `\y:stftr_ad^2^2.
        cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md f1 (x,y) *
        cbd_weighted_kernel k nuz omega alpha beta xc md f2 (y,x)`]
    GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   (mk_comb(mk_comb(
     `measure_integral:(stftr_ad^2^2)measure_space->
                       (stftr_ad^2^2->complex)->complex`,stftr_m0),
    `\y:stftr_ad^2^2.
        (Cx(inv(cbd_central_volume (k:A ring) nuz omega alpha beta)) *
         Cx(inv(cbd_central_volume k nuz omega alpha beta)) *
         Cx(idele_norm k (ring_matrix_det (adele_ring k) (x:stftr_ad^2^2))
            rpow md)) *
        (cbd_kernel k nuz omega xc f1 x y *
         cbd_kernel k nuz omega xc f2 y x)`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC (stftr_pt "y") THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:stftr_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL [STFTR_SUBSET_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[cbd_weighted_kernel] THEN
    MP_TAC(ISPECL
     [`idele_norm (k:A ring)
         (ring_matrix_det (adele_ring k) (y:stftr_ad^2^2))`; `md:real`]
     STFOP_WEIGHT_CANCEL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz; stftr_omega;
    stftr_xc; stftr_fn "f1"; stftr_fn "f2"; stftr_pt "x"; stftr_pt "x"]
   GPS_KERNEL_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPEC `cbd_central_volume (k:A ring) nuz omega alpha beta`
    STFOP_INV_CANCEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* STF_DIAGONAL: INTEGRAL_OPERATOR_TRACE_PRODUCT of FLT/cbd_hs_trace.ml      *)
(* at the kernels KW(f1), KW(f2) (in L2 of the product by                    *)
(* STF_OPERATOR_KERNEL), then the iterated integral by GPS_WEIGHTED_INTEGRAL *)
(* and the inner integral above. The rows are asked at every point           *)
(* (INTEGRAL_OPERATOR_TRACE_PRODUCT needs them almost everywhere only).      *)
(* ------------------------------------------------------------------------- *)

let STF_DIAGONAL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a a'
     (f1:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex))
     (f2:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)) bas.
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ (?(m:num) fj. (!j. j
        < m ==> is_factorizable_test_fn k (fj j)) /\ f1 = (\x. vsum {j | j <
        m} (\j. fj j x))) /\ (?(m:num) fj. (!j. j < m ==>
        is_factorizable_test_fn k (fj j)) /\ f2 = (\x. vsum {j | j < m} (\j.
        fj j x))) /\
    cbd_annihilated_by k a f1 /\ cbd_annihilated_by k a' f2 /\
    bas SUBSET (cbd_cont_members k s0 xc) /\ ips_orthonormal (\u v.
        measure_integral (weighted_measure k s0 md) (\x. cnj(u x) * v x)) bas
        /\
    (!x. (\y. cnj((cbd_weighted_kernel k nuz omega alpha beta xc md f2)
        (x,y))) IN
         ips_closure (measure_lp (weighted_measure k s0 md) (&2)) (\u v.
             measure_integral (weighted_measure k s0 md) (\x. cnj(u x) * v
             x)) (ips_span bas))
    ==> ((\e. measure_integral (weighted_measure k s0 md) (\x. cnj(e x) *
        (integral_operator (weighted_measure k s0 md) (cbd_weighted_kernel k
        nuz omega alpha beta xc md f1)) ((integral_operator (weighted_measure
        k s0 md) (cbd_weighted_kernel k nuz omega alpha beta xc md f2)) e)
        x))
         family_sums
         (Cx(inv((cbd_central_volume k nuz omega alpha beta))) *
          measure_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) s0)
            (\x. (cbd_kernel k nuz omega xc (cbd_convolution k f1 f2) x x))))
                bas`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; stftr_fn "f1"] GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; stftr_fn "f2"] GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz; stftr_omega;
    stftr_xc; `md:real`; `a:A`; stftr_fn "f1"] STF_OPERATOR_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz; stftr_omega;
    stftr_xc; `md:real`; `a':A`; stftr_fn "f2"] STF_OPERATOR_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `(bas:(stftr_ad^2^2->complex)->bool) SUBSET
    measure_lp (weighted_measure (k:A ring) s0 md) (&2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `cbd_cont_members (k:A ring) s0 xc` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc;
                   `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`weighted_measure (k:A ring) s0 md`; `weighted_measure (k:A ring) s0 md`;
    `cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md f1`;
    `cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md f2`;
    `bas:(stftr_ad^2^2->complex)->bool`]
   INTEGRAL_OPERATOR_TRACE_PRODUCT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; `md:real`;
    `\x:stftr_ad^2^2.
        measure_integral (weighted_measure (k:A ring) s0 md)
          (\y. cbd_weighted_kernel k nuz omega alpha beta xc md f1 (x,y) *
               cbd_weighted_kernel k nuz omega alpha beta xc md f2 (y,x))`]
    GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stftr_pt "x") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:stftr_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [STFTR_SUBSET_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz; stftr_omega;
    stftr_xc; `md:real`; stftr_fn "f1"; stftr_fn "f2"; stftr_pt "x"]
   STFTR_DIAGONAL_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`idele_norm (k:A ring)
       (ring_matrix_det (adele_ring k) (x:stftr_ad^2^2))`; `md:real`]
   STFOP_WEIGHT_CANCEL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* STF_ELLIPTIC_DIAGONAL: for a function whose kernel has only elliptic      *)
(* terms at the points (x, z.x), the elliptic side is the integral over the  *)
(* slab domain of the kernel with central character on the diagonal. The two *)
(* iterated integrals have the same integrand at every point x of s0 and z   *)
(* of omega: the kernel is the sum of its four parts (GPS_KERNEL_PARTS), and *)
(* three of them vanish.                                                     *)
(* ========================================================================= *)

let STF_ELLIPTIC_DIAGONAL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)).
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ continuous_map (general_linear_topology
        (adele_ring k) (adele_topology k),euclidean) f /\ (?cpt. compact_in
        (general_linear_topology (adele_ring k) (adele_topology k)) cpt /\
        !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
    cbd_elliptic_only k f
    ==> cbd_elliptic_side k s0 nuz omega xc f =
        measure_integral (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring k)) (general_linear_topology
            (adele_ring k) (adele_topology k)) m) s0) (\x. (cbd_kernel k nuz
            omega xc f x x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
                 stftr_omega] GPSD_OMEGA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[cbd_elliptic_side; cbd_kernel] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stftr_pt "x") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:stftr_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [STFTR_SUBSET_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:stftr_ad` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) (z:stftr_ad)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring))
      (ring_matrix_scalar (adele_ring k) (z:stftr_ad)) (x:stftr_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:stftr_ad` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; stftr_fn "f"; stftr_pt "x";
    `ring_matrix_mul (adele_ring (k:A ring))
       (ring_matrix_scalar (adele_ring k) (z:stftr_ad)) (x:stftr_ad^2^2)`]
   GPS_KERNEL_PARTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [stftr_pt "x"; `z:stftr_ad`] o
    GEN_REWRITE_RULE I [cbd_elliptic_only]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; COMPLEX_ADD_LID]));;

(* ========================================================================= *)
(* STF_CLASS_TRACE: the guarded trace of f1 * f2 on a class is the sum of    *)
(* the diagonal terms over the members of the basis in the class.            *)
(* ========================================================================= *)

(* Terms shared by the proofs below: the continuous members, the pairing of  *)
(* L2 of the weighted measure, the class space of a table tb.                *)

let stftr_cxi = `cbd_cont_members (k:A ring) s0 xc`;;
let stftr_ipl =
 `\u v. measure_integral (weighted_measure (k:A ring) s0 md)
          (\x. cnj(u x) * v x)`;;
let stftr_lev = `lev:stftr_ad^2^2->bool`;;
let stftr_clsf = `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)`;;
let stftr_tb = mk_var("tb",fst(dest_fun_ty(type_of stftr_clsf)));;
let stftr_cls = mk_comb(stftr_clsf,stftr_tb);;

(* ------------------------------------------------------------------------- *)
(* A class space lies in the continuous members, is an inner product space   *)
(* for the pairing of L2 of the weighted measure, and is a linear subspace   *)
(* (GPS_CLASS_MEMBER, GPS_CLASS_SUBSPACE, GPS_CONT_MEMBERS_IPS_SPACE,        *)
(* IPS_SPACE_SUBSPACE).                                                      *)
(* ------------------------------------------------------------------------- *)

let STFTR_CLASS_SPACE_FACTS = prove
 (`!(k:A ring) alpha beta s0 xc md s lev tb.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s lev
        ==> cbd_class_space k s0 xc lev s (cbd_ktypes k) tb SUBSET
            cbd_cont_members k s0 xc /\
            ips_space (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
              (\u v. measure_integral (weighted_measure k s0 md)
                       (\x. cnj(u x) * v x)) /\
            (\a. Cx(&0)) IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
            (!x y. x IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
                   y IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                   ==> (\a. x a + y a) IN
                       cbd_class_space k s0 xc lev s (cbd_ktypes k) tb) /\
            (!c x. x IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
                   ==> (\a. c * x a) IN
                       cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; stftr_s0; stftr_xc; `s:(A->bool)->bool`;
                 stftr_lev; stftr_tb] GPS_CLASS_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb SUBSET
    cbd_cont_members k s0 xc`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC (stftr_fn "v") THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; stftr_s0; stftr_xc; stftr_lev; `s:(A->bool)->bool`;
      `cbd_ktypes (k:A ring)`; stftr_tb; stftr_fn "v"] GPS_CLASS_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc;
                 `md:real`] GPS_CONT_MEMBERS_IPS_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [stftr_cxi; stftr_ipl; stftr_cls] IPS_SPACE_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The members of a class space are continuous members.                      *)
(* ------------------------------------------------------------------------- *)

let STFTR_CLASS_CONTINUOUS = prove
 (`!(k:A ring) s0 xc lev s chis tb v.
        v IN cbd_class_space k s0 xc lev s chis tb
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean) v /\
            v IN cbd_cont_members k s0 xc`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; stftr_s0; stftr_xc; stftr_lev; `s:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    mk_var("tb",type_of stftr_tb); stftr_fn "v"] GPS_CLASS_MEMBER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GPSD_CONT_MEMBERS]) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* conv_op of a continuous function of compact support is additive and       *)
(* homogeneous on continuous functions (CONV_OP_ADD_CMUL_OF_CONTINUOUS of    *)
(* FLT/spectralcuspliftconv.ml).                                             *)
(* ------------------------------------------------------------------------- *)

let STFTR_CONV_OP_LINEAR = prove
 (`!(k:A ring) (f:stftr_ad^2^2->complex) u v c.
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) u /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v
        ==> conv_op k f (\a. u a + v a) =
            (\a. conv_op k f u a + conv_op k f v a) /\
            conv_op k f (\a. c * u a) = (\a. c * conv_op k f u a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; stftr_fn "f"; stftr_fn "u"; stftr_fn "v"; `c:complex`]
   CONV_OP_ADD_CMUL_OF_CONTINUOUS) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GPSD_CSUPP_TREE THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* On a class space the operator of f1 * f2 is R(f1) after R(f2) as integral *)
(* operators, and both steps stay in the class space                         *)
(* (STF_CONVOLUTION_CONV_OP; STF_STABLE and STF_OPERATOR_CONV_OP twice).     *)
(* ------------------------------------------------------------------------- *)

let STFTR_CLASS_CONV_OP = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md s lev s1 f1 f2 tb u.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        &0 < cbd_central_volume k nuz omega alpha beta /\
        cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f1 /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f2 /\
        u IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> conv_op k (cbd_convolution k f1 f2) u =
            integral_operator (weighted_measure k s0 md)
              (cbd_weighted_kernel k nuz omega alpha beta xc md f1)
              (integral_operator (weighted_measure k s0 md)
                 (cbd_weighted_kernel k nuz omega alpha beta xc md f2) u) /\
            integral_operator (weighted_measure k s0 md)
              (cbd_weighted_kernel k nuz omega alpha beta xc md f2) u IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
            integral_operator (weighted_measure k s0 md)
              (cbd_weighted_kernel k nuz omega alpha beta xc md f1)
              (integral_operator (weighted_measure k s0 md)
                 (cbd_weighted_kernel k nuz omega alpha beta xc md f2) u) IN
            cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`,
  let f1 = stftr_fn "f1" and f2 = stftr_fn "f2" and u = stftr_fn "u" in
  let u2 = `conv_op (k:A ring) f2 u` in
  let member v =
    MP_TAC(ISPECL
     [`k:A ring`; stftr_s0; stftr_xc; stftr_lev; `s:(A->bool)->bool`;
      `cbd_ktypes (k:A ring)`; stftr_tb; v] STFTR_CLASS_CONTINUOUS) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)]
  and stable f v =
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc; `md:real`;
      stftr_lev; `s:(A->bool)->bool`; `s1:(A->bool)->bool`; stftr_tb; f; v]
     STF_STABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]
  and operator f v =
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
      stftr_omega; stftr_xc; `md:real`; f; v] STF_OPERATOR_CONV_OP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]
  and cc f =
    MP_TAC(ISPECL
     [`k:A ring`; `cbd_ktypes (k:A ring)`; stftr_lev; `s1:(A->bool)->bool`;
      f] STF_TEST_FN_CONTINUOUS_COMPACT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  cc f1 THEN cc f2 THEN member u THEN
  stable f2 u THEN member u2 THEN operator f2 u THEN
  stable f1 u2 THEN operator f1 u2 THEN
  MP_TAC(ISPECL [`k:A ring`; f1; f2; u] STF_CONVOLUTION_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* conv_op of f1 * f2 is a linear map of every class space of the level into *)
(* itself (the convolution is continuous with compact support:               *)
(* GPS_CONVOLUTION_CONTINUOUS_COMPACT; the members are continuous).          *)
(* ------------------------------------------------------------------------- *)

let STFTR_CLASS_LINEAR = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md s lev s1 f1 f2 tb.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        &0 < cbd_central_volume k nuz omega alpha beta /\
        cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f1 /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f2
        ==> ips_linear (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)
                       (conv_op k (cbd_convolution k f1 f2))`,
  let f1 = stftr_fn "f1" and f2 = stftr_fn "f2"
  and x = stftr_fn "x" and y = stftr_fn "y" and v = stftr_fn "v" in
  let cv = `cbd_convolution (k:A ring) f1 f2` in
  let cc f =
    MP_TAC(ISPECL
     [`k:A ring`; `cbd_ktypes (k:A ring)`; stftr_lev; `s1:(A->bool)->bool`;
      f] STF_TEST_FN_CONTINUOUS_COMPACT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)]
  and lin u w c =
    MP_TAC(ISPECL [`k:A ring`; cv; u; w; c] STFTR_CONV_OP_LINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  cc f1 THEN cc f2 THEN
  MP_TAC(ISPECL [`k:A ring`; f1; f2] GPS_CONVOLUTION_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!v. v IN cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean) v`
  ASSUME_TAC THENL
   [X_GEN_TAC v THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; stftr_s0; stftr_xc; stftr_lev; `s:(A->bool)->bool`;
      `cbd_ktypes (k:A ring)`; stftr_tb; v] STFTR_CLASS_CONTINUOUS) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ips_linear] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC x THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
      stftr_omega; stftr_xc; `md:real`; `s:(A->bool)->bool`; stftr_lev;
      `s1:(A->bool)->bool`; f1; f2; stftr_tb; x] STFTR_CLASS_CONV_OP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    MAP_EVERY X_GEN_TAC [x; y] THEN STRIP_TAC THEN
    lin x y `Cx(&0)` THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    MAP_EVERY X_GEN_TAC [`c:complex`; x] THEN DISCH_TAC THEN
    lin x x `c:complex` THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* A member n of a class space that is orthogonal to the members of the      *)
(* basis in that class space is killed by R(f): the other members of the     *)
(* basis lie in other class spaces, which are orthogonal to this one         *)
(* (STF_CLASS_ORTHOGONAL), so n is orthogonal to the span of the basis       *)
(* (IPS_ORTHOGONAL_SPAN), hence to the eigenvectors of R(flat f) R(f) for    *)
(* the eigenvalues other than 0, and the last clause of STF_SPECTRAL         *)
(* applies.                                                                  *)
(* ------------------------------------------------------------------------- *)

let STFTR_CLASS_KILL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a s lev
    (f:stftr_ad^2^2->complex) bas tb n.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        &0 < cbd_central_volume k nuz omega alpha beta /\
        cbd_level k s lev /\
        (?(m:num) fj.
            (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
            f = (\x. vsum {j | j < m} (\j. fj j x))) /\
        cbd_annihilated_by k a f /\
        bas SUBSET cbd_cont_members k s0 xc /\
        (!lam. ~(lam = Cx(&0))
               ==> ips_eigenspace (cbd_cont_members k s0 xc)
                     (\u. integral_operator (weighted_measure k s0 md)
                            (cbd_weighted_kernel k nuz omega alpha beta xc md
                               (spectrum_flat k md f))
                            (integral_operator (weighted_measure k s0 md)
                               (cbd_weighted_kernel k nuz omega alpha beta xc
                                  md f) u)) lam
                   SUBSET ips_span bas) /\
        (!e. e IN bas
             ==> ?ev chi cht fa.
                    chi IN cbd_ktypes k /\
                    fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                    ~(cht fa = Cx(&0)) /\
                    e IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                           (ev,chi,cht)) /\
        FST(SND tb) IN cbd_ktypes k /\
        n IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
        (!e. e IN bas /\ e IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
             ==> measure_integral (weighted_measure k s0 md)
                   (\x. cnj(e x) * n x) = Cx(&0))
        ==> integral_operator (weighted_measure k s0 md)
              (cbd_weighted_kernel k nuz omega alpha beta xc md f) n =
            (\x. Cx(&0))`,
  let e = stftr_fn "e" and n = stftr_fn "n" and f = stftr_fn "f" in
  let bas = mk_var("bas",mk_fun_ty (type_of e) bool_ty) in
  let evb = `evb:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
  and chib = `chib:(A->real)->complex^2^2->complex`
  and chtb = `chtb:(((A->complex)->complex)^2^2->complex)->complex`
  and fab = `fab:((A->complex)->complex)^2^2->complex` in
  let tbe = mk_pair(evb,mk_pair(chib,chtb)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5;6;7;8;11;12])
    THEN LABEL_TAC "sp" (el 9 ths) THEN LABEL_TAC "cl" (el 10 ths) THEN
    LABEL_TAC "or" (el 13 ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc;
                 `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc;
                 `md:real`] GPS_CONT_MEMBERS_IPS_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; stftr_s0; stftr_xc; stftr_lev; `s:(A->bool)->bool`;
    `cbd_ktypes (k:A ring)`; stftr_tb; n] GPS_CLASS_MEMBER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (* every member of the basis is orthogonal to n *)
  SUBGOAL_THEN
   (mk_forall(e,mk_imp(mk_comb(mk_comb(mk_const("IN",[type_of e,`:A`]),e),
                               bas),
      mk_eq(mk_comb(mk_comb(stftr_ipl,e),n),`Cx(&0)`))))
  MP_TAC THENL
   [REWRITE_TAC[] THEN X_GEN_TAC e THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC e) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN evb (X_CHOOSE_THEN chib (X_CHOOSE_THEN chtb
      (X_CHOOSE_THEN fab STRIP_ASSUME_TAC)))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc; `md:real`;
      `s:(A->bool)->bool`; stftr_lev; tbe; stftr_tb]
      STF_CLASS_ORTHOGONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (MP_TAC o SPECL [e; n])) THENL
     [USE_THEN "or" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "all")] THEN
  (* hence n is orthogonal to the span of the basis *)
  SUBGOAL_THEN
   `(n:stftr_ad^2^2->complex) IN
    ips_orthogonal (cbd_cont_members (k:A ring) s0 xc)
      (\u v. measure_integral (weighted_measure k s0 md)
               (\x. cnj(u x) * v x))
      (ips_span bas)`
  MP_TAC THENL
   [MP_TAC(ISPECL [stftr_cxi; stftr_ipl; bas] IPS_ORTHOGONAL_SPAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ips_orthogonal; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ips_orthogonal; IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "os" o CONJUNCT2)] THEN
  (* the last clause of STF_SPECTRAL at w = n *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz; stftr_omega;
    stftr_xc; `md:real`; `a:A`; f] STF_SPECTRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC n o last o CONJUNCTS) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [STFTR_IN_SUBSET_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lam:complex`; e] THEN STRIP_TAC THEN
  USE_THEN "os" MATCH_MP_TAC THEN
  USE_THEN "sp" (MP_TAC o SPEC `lam:complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SUBSET]] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A class space that contains a member e of the basis has a finite basis:   *)
(* e lies in a class space with a nonzero archimedean character, the two     *)
(* class spaces are not orthogonal (e has norm 1), so they are equal         *)
(* (STF_CLASS_ORTHOGONAL), and GPS_FINDIM applies.                           *)
(* ------------------------------------------------------------------------- *)

let STFTR_CLASS_MEETS_FINITE_BASIS = prove
 (`!(k:A ring) alpha beta s0 xc md s lev bas tb e.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        ips_orthonormal
          (\u v. measure_integral (weighted_measure k s0 md)
                   (\x. cnj(u x) * v x)) bas /\
        (!e. e IN bas
             ==> ?ev chi cht fa.
                    chi IN cbd_ktypes k /\
                    fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                    ~(cht fa = Cx(&0)) /\
                    e IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                           (ev,chi,cht)) /\
        FST(SND tb) IN cbd_ktypes k /\ e IN bas /\
        e IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
        ==> ?b. FINITE b /\
                module_basis complex_ring
                 (submodule_generated complex_ring
                   (product_module (:stftr_ad^2^2)
                      (\i. ring_module complex_ring))
                   (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb))
                 b`,
  let e = stftr_fn "e" in
  let evb = `evb:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
  and chib = `chib:(A->real)->complex^2^2->complex`
  and chtb = `chtb:(((A->complex)->complex)^2^2->complex)->complex`
  and fab = `fab:((A->complex)->complex)^2^2->complex` in
  let tbe = mk_pair(evb,mk_pair(chib,chtb)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC e o check (is_forall o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN evb (X_CHOOSE_THEN chib (X_CHOOSE_THEN chtb
    (X_CHOOSE_THEN fab STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc; `md:real`;
    `s:(A->bool)->bool`; stftr_lev; stftr_tb; tbe] STF_CLASS_ORTHOGONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (MP_TAC o SPECL [e; e])) THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc; `md:real`;
      stftr_lev; `s:(A->bool)->bool`; evb; chib; chtb; fab] GPS_FINDIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [e; e] o
      GEN_REWRITE_RULE I [ips_orthonormal]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH]]);;

(* ------------------------------------------------------------------------- *)
(* The class trace for a class space with a finite basis: the members of the *)
(* basis in the class space are finitely many, and the trace of the operator *)
(* of f1 * f2 on the class space, taken over a finite orthonormal spanning   *)
(* set (IPS_MODULE_TRACE_ORTHONORMAL), is the sum of the diagonal terms over *)
(* them (the reduction to an orthonormal subfamily, with STFTR_CLASS_KILL).  *)
(* ------------------------------------------------------------------------- *)

let STFTR_CLASS_TRACE_FINITE = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a s lev s1 f1 f2 bas tb.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        &0 < cbd_central_volume k nuz omega alpha beta /\
        cbd_level k s lev /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f1 /\
        cbd_test_fn k (cbd_ktypes k) lev s1 f2 /\
        cbd_annihilated k a md f2 /\
        bas SUBSET cbd_cont_members k s0 xc /\
        ips_orthonormal
          (\u v. measure_integral (weighted_measure k s0 md)
                   (\x. cnj(u x) * v x)) bas /\
        (!lam. ~(lam = Cx(&0))
               ==> ips_eigenspace (cbd_cont_members k s0 xc)
                     (\u. integral_operator (weighted_measure k s0 md)
                            (cbd_weighted_kernel k nuz omega alpha beta xc md
                               (spectrum_flat k md f2))
                            (integral_operator (weighted_measure k s0 md)
                               (cbd_weighted_kernel k nuz omega alpha beta xc
                                  md f2) u)) lam
                   SUBSET ips_span bas) /\
        (!e. e IN bas
             ==> ?ev chi cht fa.
                    chi IN cbd_ktypes k /\
                    fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                    ~(cht fa = Cx(&0)) /\
                    e IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                           (ev,chi,cht)) /\
        FST(SND tb) IN cbd_ktypes k /\
        (?b. FINITE b /\
             module_basis complex_ring
              (submodule_generated complex_ring
                (product_module (:stftr_ad^2^2)
                   (\i. ring_module complex_ring))
                (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb))
              b)
        ==> FINITE {e | e IN bas /\
                        e IN cbd_class_space k s0 xc lev s (cbd_ktypes k)
                               tb} /\
            module_trace complex_ring
             (submodule_generated complex_ring
               (product_module (:stftr_ad^2^2)
                  (\i. ring_module complex_ring))
               (cbd_class_space k s0 xc lev s (cbd_ktypes k) tb))
             (conv_op k (cbd_convolution k f1 f2)) =
            vsum {e | e IN bas /\
                      e IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb}
              (\e. measure_integral (weighted_measure k s0 md)
                     (\x. cnj(e x) *
                          integral_operator (weighted_measure k s0 md)
                            (cbd_weighted_kernel k nuz omega alpha beta xc md
                               f1)
                            (integral_operator (weighted_measure k s0 md)
                               (cbd_weighted_kernel k nuz omega alpha beta xc
                                  md f2) e) x))`,
  let e = stftr_fn "e" and n = stftr_fn "n"
  and f1 = stftr_fn "f1" and f2 = stftr_fn "f2" in
  let bas = mk_var("bas",mk_fun_ty (type_of e) bool_ty) in
  let b = mk_var("b",type_of bas) in
  let c =
   `{e | e IN bas /\
         (e:stftr_ad^2^2->complex) IN
         cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb}`
  and ttm = `conv_op (k:A ring) (cbd_convolution k f1 f2)` in
  let convop v =
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
      stftr_omega; stftr_xc; `md:real`; `s:(A->bool)->bool`; stftr_lev;
      `s1:(A->bool)->bool`; f1; f2; stftr_tb; v] STFTR_CLASS_CONV_OP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i ths) [0;1;2;3;4;5;6;7;8;9;13;14]) THEN
    LABEL_TAC "on" (el 10 ths) THEN LABEL_TAC "sp" (el 11 ths) THEN
    LABEL_TAC "cl" (el 12 ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  (* f2 is a finite sum of factorizable functions and is annihilated         *)
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`; stftr_lev; `s1:(A->bool)->bool`;
    f2] STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `cbd_annihilated_by (k:A ring) a f2` ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_annihilated (k:A ring) a md f2` THEN
    REWRITE_TAC[cbd_annihilated] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the class space: an inner product space, a subspace, the operator of    *)
  (* f1 * f2 is linear on it, and it has a finite orthonormal spanning set b *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc; `md:real`;
    `s:(A->bool)->bool`; stftr_lev; stftr_tb] STFTR_CLASS_SPACE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "sub"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz; stftr_omega;
    stftr_xc; `md:real`; `s:(A->bool)->bool`; stftr_lev;
    `s1:(A->bool)->bool`; f1; f2; stftr_tb] STFTR_CLASS_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPEC stftr_cls IPS_FINITE_DIMENSIONAL_MODULE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [stftr_cls; stftr_ipl]
    IPS_FINITE_DIMENSIONAL_ORTHONORMAL_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN b STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [stftr_cls; stftr_ipl] IPS_SPACE_IMP_SEMI_SPACE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  (* the members of the basis in the class space: orthonormal and finite    *)
  SUBGOAL_THEN (mk_comb(mk_comb(mk_const("SUBSET",[type_of e,`:A`]),c),
                        stftr_cls))
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "ips_orthonormal" [stftr_ipl; c])
  ASSUME_TAC THENL
   [USE_THEN "on" MP_TAC THEN
    REWRITE_TAC[ips_orthonormal; IN_ELIM_THM] THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [stftr_cls; stftr_ipl; b; c]
    IPS_ORTHONORMAL_SUBSET_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the trace over b, reduced to the members of the basis                   *)
  MP_TAC(ISPECL [stftr_cls; stftr_ipl; b; ttm]
    IPS_MODULE_TRACE_ORTHONORMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o REWRITE_RULE[] o CONJUNCT2) THEN
  MP_TAC(ISPECL [stftr_cls; stftr_ipl; b; c; ttm]
    IPS_TRACE_ORTHONORMAL_SUBFAMILY) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC n THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nc")) THEN
    convop n THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
      stftr_omega; stftr_xc; `md:real`; `a:A`; `s:(A->bool)->bool`;
      stftr_lev; f2; bas; stftr_tb; n] STFTR_CLASS_KILL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC e THEN STRIP_TAC THEN
      USE_THEN "nc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[integral_operator; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC e THEN STRIP_TAC THEN
  convop e THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_TRACE. A class is the class space of a table with a K-type of   *)
(* the family; conv_op of f1 * f2 maps it into itself, so the guard of       *)
(* conv_trace_on holds. If the class space has a finite basis the lemma      *)
(* above applies; if not, the guarded trace is 0 and no member of the basis  *)
(* lies in the class (STFTR_CLASS_MEETS_FINITE_BASIS). The hypothesis that   *)
(* the members of the basis are eigenvectors is not used.                    *)
(* ------------------------------------------------------------------------- *)

let STF_CLASS_TRACE = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a s lev s1 f1 f2 bas wsp.
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ cbd_level k s lev /\
    cbd_test_fn k (cbd_ktypes k) lev s1 f1 /\ cbd_test_fn k (cbd_ktypes k)
        lev s1 f2 /\
    cbd_annihilated k a md f1 /\ cbd_annihilated k a md f2 /\
    bas SUBSET (cbd_cont_members k s0 xc) /\ ips_orthonormal (\u v.
        measure_integral (weighted_measure k s0 md) (\x. cnj(u x) * v x)) bas
        /\
    (!e. e IN bas
         ==> ?lam. ~(lam = Cx(&0)) /\
                   e IN ips_eigenspace (cbd_cont_members k s0 xc) (\u.
                       (integral_operator (weighted_measure k s0 md)
                       (cbd_weighted_kernel k nuz omega alpha beta xc md
                       (spectrum_flat k md f2))) ((integral_operator
                       (weighted_measure k s0 md) (cbd_weighted_kernel k nuz
                       omega alpha beta xc md f2)) u)) lam) /\
    (!lam. ~(lam = Cx(&0))
           ==> ips_eigenspace (cbd_cont_members k s0 xc) (\u.
               (integral_operator (weighted_measure k s0 md)
               (cbd_weighted_kernel k nuz omega alpha beta xc md
               (spectrum_flat k md f2))) ((integral_operator
               (weighted_measure k s0 md) (cbd_weighted_kernel k nuz omega
               alpha beta xc md f2)) u)) lam SUBSET
               ips_span bas) /\
    (!e. e IN bas
         ==> ?ev chi cht fa.
               chi IN (cbd_ktypes k) /\ fa IN cbd_arch_algebra k (cbd_ktypes
                   k) /\ ~(cht fa = Cx(&0)) /\
               e IN (cbd_class_space k s0 xc lev s (cbd_ktypes k)
                   (ev,chi,cht))) /\
    wsp IN cbd_classes k s0 xc lev s (cbd_ktypes k)
    ==> FINITE {e | e IN bas /\ e IN wsp} /\
        conv_trace_on k wsp (cbd_convolution k f1 f2) =
        vsum {e | e IN bas /\ e IN wsp}
             (\e. measure_integral (weighted_measure k s0 md) (\x. cnj(e x) *
                 (integral_operator (weighted_measure k s0 md)
                 (cbd_weighted_kernel k nuz omega alpha beta xc md f1))
                 ((integral_operator (weighted_measure k s0 md)
                 (cbd_weighted_kernel k nuz omega alpha beta xc md f2)) e)
                 x))`,
  let e = stftr_fn "e" and f1 = stftr_fn "f1" and f2 = stftr_fn "f2" in
  let bas = mk_var("bas",mk_fun_ty (type_of e) bool_ty) in
  let ev = `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
  and chi = `chi:(A->real)->complex^2^2->complex`
  and cht = `cht:(((A->complex)->complex)^2^2->complex)->complex` in
  let tb0 = mk_pair(ev,mk_pair(chi,cht)) in
  let c0 =
   `{e | e IN bas /\
         (e:stftr_ad^2^2->complex) IN
         cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)
           (ev,chi,cht)}` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5;6;7;9;10]) THEN
    LABEL_TAC "on" (el 11 ths) THEN LABEL_TAC "sp" (el 13 ths) THEN
    LABEL_TAC "cl" (el 14 ths) THEN MP_TAC(el 15 ths)) THEN
  REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN ev (X_CHOOSE_THEN chi (X_CHOOSE_THEN cht
    (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o CONJUNCT1))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  (* the guard of conv_trace_on, then the two cases of trace_on              *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz; stftr_omega;
    stftr_xc; `md:real`; `s:(A->bool)->bool`; stftr_lev;
    `s1:(A->bool)->bool`; f1; f2; tb0] STFTR_CLASS_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ips_linear]) THEN
  ASM_REWRITE_TAC[conv_trace_on] THEN
  REWRITE_TAC[trace_on; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
      stftr_omega; stftr_xc; `md:real`; `a:A`; `s:(A->bool)->bool`;
      stftr_lev; `s1:(A->bool)->bool`; f1; f2; bas; tb0]
      STFTR_CLASS_TRACE_FINITE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    SUBGOAL_THEN (mk_eq(c0,mk_const("EMPTY",[type_of e,`:A`])))
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      X_GEN_TAC e THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xc;
        `md:real`; `s:(A->bool)->bool`; stftr_lev; bas; tb0; e]
        STFTR_CLASS_MEETS_FINITE_BASIS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES; COMPLEX_VEC_0]]]);;

(* ========================================================================= *)
(* STF_UNTWISTED_SPECTRAL: the spectral half of the untwisted trace          *)
(* formula. The class traces of f1 * f2 are summable over the classes and    *)
(* the central volume times their sum is the integral of the kernel of f1    *)
(* * f2 over the slab domain on the diagonal. Route:                         *)
(* the basis of class vectors for f2 (STF_CLASS_BASIS), the rows statement   *)
(* and the diagonal statement at this basis (STF_ROWS, STF_DIAGONAL) give    *)
(* the sum over the basis; every member of the basis has norm 1, is not 0,   *)
(* and lies in exactly one class (STF_CLASS_ORTHOGONAL); the sum is          *)
(* regrouped by classes (FAMILY_SUMS_PARTITION, the class of a member by     *)
(* the choice operator) and the sum over the members in a class is the       *)
(* class trace (STF_CLASS_TRACE); the unordered sums of the tree by the      *)
(* bridges of the files on Hilbert spaces; the volume is positive            *)
(* (ORB_VOLUME).                                                             *)
(* ========================================================================= *)

(* Terms shared by the proofs below, with the variable names xi, U, W: the   *)
(* family of classes, the class of a member of the basis, the class trace;   *)
(* the statements of the files on Hilbert spaces on unordered sums at the    *)
(* index type of the classes.                                                *)

let stftr_xi = `xi:stftr_ad->complex`;;
let stftr_uu = `U:stftr_ad^2^2->bool`;;
let stftr_ee = stftr_fn "e";;
let stftr_bas = mk_var("bas",mk_fun_ty (type_of stftr_ee) bool_ty);;
let stftr_ww = mk_var("W",type_of stftr_bas);;
let stftr_classes = `cbd_classes (k:A ring) s0 xi U s (cbd_ktypes k)`;;
let stftr_pmap =
 `\e. @W. W IN cbd_classes (k:A ring) s0 xi U s (cbd_ktypes k) /\
          (e:stftr_ad^2^2->complex) IN W`;;
let stftr_gtr =
 `\W. conv_trace_on (k:A ring) W (cbd_convolution k f1 f2)`;;
let STF_UNTWISTED_SPECTRAL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xi md U s s' a f1 f2.
      number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
      hecke_character k xi /\ has_modulus k xi md /\
      cbd_level k s U /\
      cbd_test_fn k (cbd_ktypes k) U s' f1 /\
      cbd_test_fn k (cbd_ktypes k) U s' f2 /\
      cbd_annihilated k a md f1 /\ cbd_annihilated k a md f2
      ==> family_summable (cbd_classes k s0 xi U s (cbd_ktypes k))
            (\W. conv_trace_on k W (cbd_convolution k f1 f2)) /\
          Cx(cbd_central_volume k nuz omega alpha beta) *
          family_sum (cbd_classes k s0 xi U s (cbd_ktypes k))
            (\W. conv_trace_on k W (cbd_convolution k f1 f2)) =
          measure_integral
            (restrict_measure
              (@m. haar_measure (general_linear_group(adele_ring k))
                  (general_linear_topology (adele_ring k) (adele_topology k))
                  m)
              s0)
            (\x. cbd_kernel k nuz omega xi (cbd_convolution k f1 f2) x x)`,
  let f1 = stftr_fn "f1" and f2 = stftr_fn "f2" in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
                 stftr_omega] ORB_VOLUME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `is_slab_fundamental_domain (k:A ring) alpha beta s0`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_annihilated_by (k:A ring) a f1 /\ cbd_annihilated_by k a f2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `cbd_annihilated (k:A ring) a md f1`;
      UNDISCH_TAC `cbd_annihilated (k:A ring) a md f2`] THEN
    REWRITE_TAC[cbd_annihilated] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stftr_uu;
                 `s':(A->bool)->bool`; f1] STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`; stftr_uu;
                 `s':(A->bool)->bool`; f2] STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the basis of class vectors for f2 *)
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
                 stftr_omega; stftr_xi; `md:real`; `a:A`;
                 `s:(A->bool)->bool`; stftr_uu; `s':(A->bool)->bool`; f2]
    STF_CLASS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN stftr_bas
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  (* the rows of the kernel of R(f2) *)
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
                 stftr_omega; stftr_xi; `md:real`; `a:A`; f2; stftr_bas]
    STF_ROWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the diagonal *)
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
                 stftr_omega; stftr_xi; `md:real`; `a:A`; `a:A`; f1; f2;
                 stftr_bas] STF_DIAGONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the class traces *)
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz;
                 stftr_omega; stftr_xi; `md:real`; `a:A`;
                 `s:(A->bool)->bool`; stftr_uu; `s':(A->bool)->bool`; f1; f2;
                 stftr_bas] STF_CLASS_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tr") THEN
  (* the basis vectors have norm 1 and are not 0 *)
  SUBGOAL_THEN
   `!e. e IN bas
        ==> measure_integral (weighted_measure (k:A ring) s0 md)
              (\x. cnj(e x) * e x) = Cx(&1)`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC stftr_ee THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [stftr_ee; stftr_ee] o
      GEN_REWRITE_RULE I [ips_orthonormal]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN bas ==> ~(e = (\y:stftr_ad^2^2. Cx(&0)))`
  (LABEL_TAC "c0") THENL
   [X_GEN_TAC stftr_ee THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC `\y:stftr_ad^2^2. Cx(&0)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; CX_INJ; REAL_OF_NUM_EQ; ARITH];
    ALL_TAC] THEN
  (* a basis vector lies in at most one class *)
  SUBGOAL_THEN
   `!e tb tb'.
      e IN bas /\ FST(SND tb) IN cbd_ktypes (k:A ring) /\
      FST(SND tb') IN cbd_ktypes k /\
      e IN cbd_class_space k s0 xi U s (cbd_ktypes k) tb /\
      e IN cbd_class_space k s0 xi U s (cbd_ktypes k) tb'
      ==> cbd_class_space k s0 xi U s (cbd_ktypes k) tb =
          cbd_class_space k s0 xi U s (cbd_ktypes k) tb'`
  (LABEL_TAC "c3") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_xi;
                   `md:real`; `s:(A->bool)->bool`; stftr_uu;
                   `tb:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
                       ((A->real)->complex^2^2->complex)#
                       ((((A->complex)->complex)^2^2->complex)->complex)`;
                   `tb':((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
                       ((A->real)->complex^2^2->complex)#
                       ((((A->complex)->complex)^2^2->complex)->complex)`]
      STF_CLASS_ORTHOGONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
      (MP_TAC o SPECL [stftr_ee; stftr_ee])) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "c1" (MP_TAC o SPEC stftr_ee) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e W1 W2.
      e IN bas /\ W1 IN cbd_classes (k:A ring) s0 xi U s (cbd_ktypes k) /\
      W2 IN cbd_classes k s0 xi U s (cbd_ktypes k) /\ e IN W1 /\ e IN W2
      ==> W1 = W2`
  (LABEL_TAC "c3w") THENL
   [REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    USE_THEN "c3" MATCH_MP_TAC THEN EXISTS_TAC stftr_ee THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* and in at least one *)
  SUBGOAL_THEN
   `!e. e IN bas
        ==> ?W. W IN cbd_classes (k:A ring) s0 xi U s (cbd_ktypes k) /\
                e IN W`
  (LABEL_TAC "c2") THENL
   [X_GEN_TAC stftr_ee THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC stftr_ee o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "cbd_arch_algebra")) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    EXISTS_TAC `cbd_class_space (k:A ring) s0 xi U s (cbd_ktypes k)
                  (ev,chi,cht)` THEN
    ASM_REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
      `chi:(A->real)->complex^2^2->complex`;
      `cht:(((A->complex)->complex)^2^2->complex)->complex`] THEN
    ASM_REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
    EXISTS_TAC stftr_ee THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "c0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the class of a basis vector *)
  SUBGOAL_THEN
   `!e. e IN bas
        ==> (@W. W IN cbd_classes (k:A ring) s0 xi U s (cbd_ktypes k) /\
                 e IN W) IN cbd_classes k s0 xi U s (cbd_ktypes k) /\
            e IN (@W. W IN cbd_classes k s0 xi U s (cbd_ktypes k) /\ e IN W)`
  (LABEL_TAC "p1") THENL
   [X_GEN_TAC stftr_ee THEN DISCH_TAC THEN
    USE_THEN "c2" (MP_TAC o SPEC stftr_ee) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e W. e IN bas /\ W IN cbd_classes (k:A ring) s0 xi U s (cbd_ktypes k)
          ==> ((@W. W IN cbd_classes k s0 xi U s (cbd_ktypes k) /\ e IN W) =
               W <=> e IN W)`
  (LABEL_TAC "p2") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "p1" (MP_TAC o SPEC stftr_ee) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      DISCH_TAC THEN USE_THEN "c3w" MATCH_MP_TAC THEN
      EXISTS_TAC stftr_ee THEN
      USE_THEN "p1" (MP_TAC o SPEC stftr_ee) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  (* regrouping the sum over the basis by the classes *)
  FIRST_ASSUM(fun th ->
    let sm = MATCH_MP FAMILY_SUMS_SUMMABLE th
    and eq = MATCH_MP FAMILY_SUM_UNIQUE th in
    let f = rand(rator(rator(concl th))) in
    MP_TAC(ISPECL [stftr_pmap; stftr_bas; stftr_classes; f]
      FAMILY_SUMS_PARTITION) THEN
    REWRITE_TAC[sm; eq]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC stftr_ee THEN DISCH_TAC THEN
    USE_THEN "p1" (MP_TAC o SPEC stftr_ee) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_TAC] THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    let s = rand c and l = rand(rator c) and f = rand(rator(rator c)) in
    if not(is_abs f && fst(dest_var(bndvar f)) = "i") then failwith "" else
    MP_TAC(ISPECL [s; f; stftr_gtr; l] FAMILY_SUMS_EQ)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC stftr_ww THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x IN bas /\
           (@W. W IN cbd_classes (k:A ring) s0 xi U s (cbd_ktypes k) /\
                x IN W) = W} =
      {e | e IN bas /\ e IN W}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC stftr_ee THEN
      ASM_CASES_TAC
       (mk_comb(mk_comb(mk_const("IN",[type_of stftr_ee,`:A`]),stftr_ee),
                stftr_bas)) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "p2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o SPEC stftr_ww) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[FAMILY_SUM_FINITE];
    DISCH_TAC] THEN
  (* the unordered sum over the classes *)
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP FAMILY_SUMS_SUMMABLE th;
                MATCH_MP FAMILY_SUM_UNIQUE th]) THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; COMPLEX_MUL_LID]);;

(* ========================================================================= *)
(* STF_UNTWISTED: the simple trace formula. Under cbd_elliptic_only for f1   *)
(* * f2 the integral of the kernel on the diagonal is the elliptic side      *)
(* (STF_ELLIPTIC_DIAGONAL; the convolution is continuous with compact        *)
(* support).                                                                 *)
(* ========================================================================= *)

let STF_UNTWISTED = prove
 (`!(k:A ring) alpha beta s0 nuz omega xi md U s s' a f1 f2.
      number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
      hecke_character k xi /\ has_modulus k xi md /\
      cbd_level k s U /\
      cbd_test_fn k (cbd_ktypes k) U s' f1 /\
      cbd_test_fn k (cbd_ktypes k) U s' f2 /\
      cbd_annihilated k a md f1 /\ cbd_annihilated k a md f2 /\
      cbd_elliptic_only k (cbd_convolution k f1 f2)
      ==> family_summable (cbd_classes k s0 xi U s (cbd_ktypes k))
            (\W. conv_trace_on k W (cbd_convolution k f1 f2)) /\
          Cx(cbd_central_volume k nuz omega alpha beta) *
          family_sum (cbd_classes k s0 xi U s (cbd_ktypes k))
            (\W. conv_trace_on k W (cbd_convolution k f1 f2)) =
          cbd_elliptic_side k s0 nuz omega xi (cbd_convolution k f1 f2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try MP_TAC(MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT th)
    with Failure _ -> ALL_TAC) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GPS_CONVOLUTION_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL STF_UNTWISTED_SPECTRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC STF_ELLIPTIC_DIAGONAL THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* STF_HS_SUMMABLE: the class traces of (flat f) * f are summable. The       *)
(* first clause of STF_UNTWISTED_SPECTRAL at flat f, f: the flat of a test   *)
(* function is a test function of the level (STF_FLAT_TEST_FN) and is        *)
(* annihilated with it (STF_FLAT_ANNIHILATED; a test function vanishes off   *)
(* the group).                                                               *)
(* ========================================================================= *)

let STF_HS_SUMMABLE = prove
 (`!(k:A ring) alpha beta s0 nuz omega xi md U s s' a f.
      number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
      hecke_character k xi /\ has_modulus k xi md /\
      cbd_level k s U /\
      cbd_test_fn k (cbd_ktypes k) U s' f /\
      cbd_annihilated k a md f
      ==> family_summable (cbd_classes k s0 xi U s (cbd_ktypes k))
            (\W. conv_trace_on k W
                   (cbd_convolution k (spectrum_flat k md f) f))`,
  let f = stftr_fn "f" in
  let ff = `spectrum_flat (k:A ring) md (f:stftr_ad^2^2->complex)` in
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; stftr_uu; `s':(A->bool)->bool`;
    `md:real`; f] STF_FLAT_TEST_FN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_ktypes (k:A ring)`; stftr_uu; `s':(A->bool)->bool`; f]
   STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `md:real`; f] STF_FLAT_ANNIHILATED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STFTR_COMPACT_SUPPORT_ZERO_OFF THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stftr_s0; stftr_nuz; stftr_omega;
    stftr_xi; `md:real`; stftr_uu; `s:(A->bool)->bool`;
    `s':(A->bool)->bool`; `a:A`; ff; f] STF_UNTWISTED_SPECTRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface, the flag and the type abbreviation.                *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "stftr_ad";;
the_interface := cbd_stf_trace_saved_interface;;
type_invention_error := cbd_stf_trace_saved_tie;;
