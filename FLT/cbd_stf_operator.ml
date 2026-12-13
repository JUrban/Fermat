(* ========================================================================= *)
(* The operator R(f) on L2 of the weighted measure (the Langlands-Tunnell    *)
(* theorem: cyclic base change for GL2 by a cuspidal simple trace formula).  *)
(*                                                                           *)
(* Setting: k a number field; G = GL2 of the adeles of k; s0 a slab          *)
(* fundamental domain for GL2(k) in G; WM = weighted_measure k s0 md (the    *)
(* Haar measure on s0 with the density |det x|^(-md)); xc a Hecke character  *)
(* with modulus md; KER(f,x,y) = cbd_kernel k nuz omega xc f x y the kernel  *)
(* of a test function f with central character xc; VOL the central volume;   *)
(* KW(f) = cbd_weighted_kernel .. f, which is at (x,y), x in G,              *)
(*   KC(x,y) = VOL^-1 * KER(f,x,y) * |det y|^md                              *)
(* and 0 for x outside G; OP(f) = integral_operator WM KW(f), the operator   *)
(* u |-> (x |-> the integral over WM of KW(f)(x,y) * u y).                   *)
(*                                                                           *)
(* For an annihilated finite sum f of factorizable test functions:           *)
(*  STF_OPERATOR_KERNEL: KW(f) and KW(flat f) are square integrable on the   *)
(*    product and have all rows in L2(WM).                                   *)
(*  STF_OPERATOR_CONT_MEMBER: OP(f) and OP(flat f) map every function of     *)
(*    L2(WM) into the continuous members cbd_cont_members k s0 xc.           *)
(*  STF_OPERATOR_ADJOINT: OP(f) and OP(flat f) are adjoint on L2(WM).        *)
(*  STF_SPECTRAL, STF_ROWS: the spectral statements for S = OP(flat f)       *)
(*    OP(f) on the continuous members (S is symmetric and compact, its       *)
(*    eigenspaces for eigenvalues other than 0 are finite dimensional, a     *)
(*    function orthogonal to them is killed by OP(f); the conjugate rows of  *)
(*    KW(f) lie in the closed span of an orthonormal family that spans the   *)
(*    eigenvectors).                                                         *)
(* For a continuous f of compact support and a continuous member u:          *)
(*  STF_OPERATOR_CONV_OP: OP(f) u = conv_op k f u.                           *)
(* On class spaces, in the pairing PAIR(v,w) = integral over s0 of v x *     *)
(* cnj(w x) * |det x|^(-md):                                                 *)
(*  STF_CLASS_ADJOINT, STF_CLASS_POSITIVE: conv_op of a test function is     *)
(*    adjoint to conv_op of its flat; the pairing is positive definite.      *)
(*                                                                           *)
(* The proofs. Everything about KW(f) is proved for a continuous f of        *)
(* compact support whose kernel is bounded on every band a1 <= |det x|,      *)
(* |det y| <= b1 of the determinant: KC is continuous on G x G (GPS_KERNEL_  *)
(* CONTINUOUS) and bounded on the bands, so KW(f) is in L2 of the product    *)
(* and its rows are in L2 (the measure is finite); OP(f) u is invariant      *)
(* under GL2(k) with central character xc (GPS_KERNEL_EQUIVARIANT), bounded  *)
(* on s0, 0 outside G, and CONTINUOUS for every u in L2(WM): an integral     *)
(* with a parameter that is dominated near every point (the band bound on    *)
(* an open band around the point; no value of u is used), on a second        *)
(* countable space (CONTINUOUS_MAP_MEASURE_INTEGRAL_DOMINATED below:         *)
(* dominated convergence along sequences). An annihilated finite sum of      *)
(* factorizable test functions has the band bound (GPS_KERNEL_BAND_BOUND),   *)
(* and so has its flat, because |KER(flat f,x,y)| |det y|^md = |KER(f,y,x)|  *)
(* |det x|^md (GPS_KERNEL_FLAT). The adjoint identity is                     *)
(* INTEGRAL_OPERATOR_ADJOINT of FLT/cbd_hs_kernel.ml at KW(flat f),          *)
(* whose conjugate at the swapped pair is KW(f) on s0 x s0. The spectral     *)
(* statements follow from the five general statements of the first section.  *)
(* STF_CLASS_ADJOINT is                                                      *)
(* ADJOINT_RIGHT_CONV_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION of the tree.     *)
(*                                                                           *)
(* In the order of the file: general lemmas (the integral with a parameter;  *)
(* sections of a continuous map on a product; the norm of an L2 function on  *)
(* a finite measure space; the open bands of the determinant; five general   *)
(* statements on inner product spaces and integral operators);               *)
(* KC and the band bounds; the L2 tools; the kernel; the operator; the       *)
(* operator statements; the spectral statements; the class space             *)
(* statements.                                                               *)
(*                                                                           *)
(* The file loads FLT/cbd_gps_decay.ml (the kernel estimates),               *)
(* FLT/cbd_gps_domain.ml (the slab domains and the weighted measure),        *)
(* FLT/cbd_gps_class.ml (GPS_CLASS_MEMBER), the kernel statements of         *)
(* FLT/cbd_gps_kernel.ml and FLT/cbd_gps_kernel_folded.ml,                   *)
(* FLT/cbd_stf_testfn.ml (STF_TEST_FN_CONTINUOUS_COMPACT) and the files      *)
(* on Hilbert spaces (FLT/cbd_hs_inner.ml, cbd_hs_compact.ml,                *)
(* cbd_hs_kernel.ml, cbd_hs_trace.ml). Numeral priorities are pinned for the *)
(* text and the interface is restored at the end; type_invention_error is on *)
(* for the text.                                                             *)
(* ========================================================================= *)

let cbd_stf_operator_saved_tie = !type_invention_error;;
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
(* (IPS_SPACE_IMP_SEMI_SPACE, IPS_SEMI_INNER_ZERO, IPS_SEMI_INNER_LMUL,      *)
(* IPS_SEMI_SPAN_SUBSET, IPS_CLOSURE_SUBSET,                                 *)
(* IPS_CLOSURE_ORTHONORMAL_SPAN_EQ), compact operators                       *)
(* (IPS_COMPACT_OP_COMPOSE_RESTRICT,                                         *)
(* IPS_COMPACT_OP_EIGENSPACE_FINITE_DIMENSIONAL), L2 and integral operators  *)
(* (MEASURE_LP_2_IPS_SEMI_SPACE, MEASURE_LP_2_IPS_NORM,                      *)
(* MEASURE_LP_2_IPS_COMPLETE, MEASURE_LP_2_IPS_SPACE_SUBSPACE,               *)
(* MEASURE_LP_2_CNJ, MEASURE_LP_2_MUL_INTEGRABLE, INTEGRAL_OPERATOR_LP_2,    *)
(* INTEGRAL_OPERATOR_IPS_LINEAR, INTEGRAL_OPERATOR_ADJOINT),                 *)
(* INTEGRAL_OPERATOR_COMPACT.                                                *)
type_invention_error := false;;
needs "FLT/cbd_hs_inner.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_compact.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_trace.ml";;
(* GPS_FLAT_CONTINUOUS_COMPACT and the lemma GPSK_ADET_POS.                  *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel.ml";;
(* GPS_KERNEL_CONTINUOUS, GPS_KERNEL_EQUIVARIANT, GPS_KERNEL_CONV_OP,        *)
(* GPS_KERNEL_FLAT (in the constants of FLT/cbd_defs.ml).                    *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel_folded.ml";;
(* STF_TEST_FN_CONTINUOUS_COMPACT and the lemma                              *)
(* MEASURE_INTEGRAL_EQ_ON_CARRIER.                                           *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* GPS_CLASS_MEMBER.                                                         *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* RPOW_SLAB_BOUNDS, SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS (loaded by the     *)
(* lines above already; named here because this file uses them).             *)
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := true;;

let cbd_stf_operator_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The type of the adeles of k:A ring (parsing only; removed at the end of   *)
(* the file).                                                                *)

new_type_abbrev("stfop_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An integral with a parameter in a first countable space: if the integrand *)
(* is integrable for every value of the parameter, continuous in the         *)
(* parameter at every point of the measure space and dominated, near every   *)
(* value of the parameter, by an integrable function, then the integral is   *)
(* continuous in the parameter (dominated convergence along sequences).      *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_MEASURE_INTEGRAL_DOMINATED = prove
 (`!(top:A topology) (m:B measure_space) (fq:A#B->real^N).
        first_countable top /\
        (!x. x IN topspace top ==> measure_integrable m (\y. fq(x,y))) /\
        (!y. y IN measure_carrier m
             ==> continuous_map (top,euclidean) (\x. fq(x,y))) /\
        (!a. a IN topspace top
             ==> ?w h. open_in top w /\ a IN w /\
                       measure_real_integrable m h /\
                       !x y. x IN w /\ y IN measure_carrier m
                             ==> norm(fq(x,y)) <= h y)
        ==> continuous_map (top,euclidean)
              (\x. measure_integral m (\y. fq(x,y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "int")
    (CONJUNCTS_THEN2 (LABEL_TAC "cont") (LABEL_TAC "dom")))) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CONTINUOUS_MAP_SEQUENTIALLY th]) THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEAN; SUBSET_UNIV; LIMIT_EUCLIDEAN] THEN
  MAP_EVERY X_GEN_TAC [`sq:num->A`; `a:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [limit]) THEN
  USE_THEN "dom" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->bool` (X_CHOOSE_THEN `h:B->real`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?N. !n. N <= n ==> (sq:num->A) n IN w` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `w:A->bool`) THEN
    ASM_REWRITE_TAC[EVENTUALLY_SEQUENTIALLY];
    ALL_TAC] THEN
  MATCH_MP_TAC SEQ_OFFSET_REV THEN EXISTS_TAC `N:num` THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL
   [`m:B measure_space`;
    `\(i:num) (y:B). (fq:A#B->real^N)(sq(i + N),y)`;
    `\y:B. (fq:A#B->real^N)(a,y)`; `h:B->real`]
   MEASURE_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN USE_THEN "int" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "int" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `n:num` THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "cont" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`sequentially`; `top:A topology`; `euclidean:(real^N)topology`;
      `sq:num->A`; `\x:A. (fq:A#B->real^N)(x,y)`; `a:A`]
     CONTINUOUS_MAP_LIMIT) THEN
    ASM_REWRITE_TAC[LIMIT_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o SPEC `N:num` o MATCH_MP SEQ_OFFSET) THEN
    REWRITE_TAC[o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Fixing the second argument of a continuous map on a product (the          *)
(* companion of CONTINUOUS_MAP_SECTION).                                     *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_SECTION_SND = prove
 (`!top top' top'' (f:A#B->C) c.
        continuous_map(prod_topology top top',top'') f /\ c IN topspace top'
        ==> continuous_map(top,top'') (\a. f(a,c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a. (f:A#B->C)(a,c)) = f o (\a. a,c)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top:A topology) (top':B topology)` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST]);;

(* ------------------------------------------------------------------------- *)
(* On a finite measure space the norm of a square integrable function is     *)
(* integrable (Cauchy-Schwarz against the constant 1).                       *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_2_NORM_INTEGRABLE_FINITE = prove
 (`!(m:A measure_space) (u:A->real^N).
        measure_carrier m IN measure_finite m /\ u IN measure_lp m (&2)
        ==> measure_real_integrable m (\x. norm(u x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:A. Cx(&1)) IN measure_lp m (&2)` ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_LP_2_POW; MEASURE_MEASURABLE_CONST] THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx(&1)`; `u:A->real^N`]
    MEASURE_LP_2_NORM_MUL_CAUCHY_SCHWARZ) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_MUL_LID] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The points of GL2 of the adeles of a number field whose determinant has   *)
(* an idele norm within r of a form an open set.                             *)
(* ------------------------------------------------------------------------- *)

let OPEN_IN_IDELE_NORM_DET_BALL = prove
 (`!(k:A ring) a r.
        number_field k
        ==> open_in
             (general_linear_topology (adele_ring k) (adele_topology k))
             {x:(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 |
                x IN group_carrier(general_linear_group(adele_ring k)) /\
                abs(a - idele_norm k (ring_matrix_det (adele_ring k) x)) <
                r}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
        Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) x)
           rpow &1)`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :((((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `euclidean:(complex)topology`; `ball(Cx a,r)`]
   OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW; OPEN_IN_EUCLIDEAN;
               OPEN_BALL] THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; IN_BALL; DIST_CX; RPOW_POW;
              REAL_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* The five statements below are general statements on inner product spaces  *)
(* of functions and on integral operators, from the files on Hilbert spaces  *)
(* (FLT/cbd_hs_inner.ml, cbd_hs_compact.ml, cbd_hs_kernel.ml,                *)
(* cbd_hs_trace.ml) and the spectral theorem of the tree.                    *)
(*                                                                           *)
(* For a pair of operators t2, t1 on a semi-definite space that are adjoint  *)
(* to each other, the composite t1 o t2 is symmetric: both sides are         *)
(* ip (t2 x) (t2 y).                                                         *)
(* ------------------------------------------------------------------------- *)

let IPS_ADJOINT_COMPOSITE_SYM = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) (t1:(A->complex)->(A->complex))
    (t2:(A->complex)->(A->complex)).
     ips_semi_space s ip /\ v SUBSET s /\
     (!x. x IN s ==> t1 x IN v) /\ (!x. x IN s ==> t2 x IN v) /\
     (!x y. x IN s /\ y IN s ==> ip (t2 x) y = ip x (t1 y))
     ==> !x y. x IN s /\ y IN s
               ==> ip (t1 (t2 x)) y = ip (t2 x) (t2 y) /\
                   ip x (t1 (t2 y)) = ip (t2 x) (t2 y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_semi_space; SUBSET] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:A->complex`; `y:A->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t2:(A->complex)->(A->complex)) x IN s /\ t2 y IN s /\
    (t1:(A->complex)->(A->complex)) (t2 x) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `cnj((ip:(A->complex)->(A->complex)->complex) y
            ((t1:(A->complex)->(A->complex))
               ((t2:(A->complex)->(A->complex)) x)))` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `cnj((ip:(A->complex)->(A->complex)->complex)
            ((t2:(A->complex)->(A->complex)) y) (t2 x))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN ASM_SMT_TAC[]];
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* If t1 o t2 is compact on a DEFINITE subspace v that receives the images   *)
(* of t1 and t2, a vector of the big space that is orthogonal to all         *)
(* eigenvectors of t1 o t2 in v for the eigenvalues other than 0 is killed   *)
(* by t2, as a function (ORTHOGONAL_ISUP_EIGENSPACE_NE_ZERO_EQ_KER on v).    *)
(* ------------------------------------------------------------------------- *)

let IPS_COMPACT_COMPOSITE_KERNEL_NULL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool) (t1:(A->complex)->(A->complex))
    (t2:(A->complex)->(A->complex)) w.
     ips_semi_space s ip /\ ips_space v ip /\ v SUBSET s /\
     (!x. x IN s ==> t1 x IN v) /\ (!x. x IN s ==> t2 x IN v) /\
     (!x y. x IN s /\ y IN s ==> ip (t2 x) y = ip x (t1 y)) /\
     ips_compact_op v ip (\u. t1 (t2 u)) /\
     w IN s /\
     (!lam e. ~(lam = Cx(&0)) /\ e IN ips_eigenspace v (\u. t1 (t2 u)) lam
              ==> ip e w = Cx(&0))
     ==> t2 w = (\a. Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `v:(A->complex)->bool`; `t1:(A->complex)->(A->complex)`;
    `t2:(A->complex)->(A->complex)`] IPS_ADJOINT_COMPOSITE_SYM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sym")] THEN
  SUBGOAL_THEN `!x:A->complex. x IN v ==> x IN s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t2:(A->complex)->(A->complex)) w IN v /\ t2 w IN s /\
    (t1:(A->complex)->(A->complex)) (t2 w) IN v /\ t1 (t2 w) IN s`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  (* the composite is symmetric on v *)
  SUBGOAL_THEN
   `ips_symmetric (v:(A->complex)->bool) ip
      (\u. (t1:(A->complex)->(A->complex))
             ((t2:(A->complex)->(A->complex)) u))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ips_symmetric] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `ips_compact_op (v:(A->complex)->bool) ip
          (\u. (t1:(A->complex)->(A->complex))
                 ((t2:(A->complex)->(A->complex)) u))` THEN
      REWRITE_TAC[ips_compact_op] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A->complex`; `y:A->complex`] THEN
      STRIP_TAC THEN
      USE_THEN "sym" (MP_TAC o SPECL [`x:A->complex`; `y:A->complex`]) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC];
    ALL_TAC] THEN
  (* the spectral theorem of the tree on v *)
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `\u. (t1:(A->complex)->(A->complex))
           ((t2:(A->complex)->(A->complex)) u)`]
    ORTHOGONAL_ISUP_EIGENSPACE_NE_ZERO_EQ_KER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `UNIONS {ips_eigenspace (v:(A->complex)->bool)
               (\u. (t1:(A->complex)->(A->complex))
                      ((t2:(A->complex)->(A->complex)) u)) nu |
             ~(nu = Cx(&0))}`] IPS_ORTHOGONAL_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[ips_eigenspace; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[EXTENSION; ips_orthogonal; IN_ELIM_THM; IN_UNIONS] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(t1:(A->complex)->(A->complex)) ((t2:(A->complex)->(A->complex)) w)`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `ev:(A->complex)->bool`
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `lam:complex` STRIP_ASSUME_TAC)
                       MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A->complex) IN v /\ y IN s` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:A->complex) IN
        ips_eigenspace v
          (\u. (t1:(A->complex)->(A->complex))
                 ((t2:(A->complex)->(A->complex)) u)) lam` THEN
      REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "sym" (MP_TAC o SPECL [`y:A->complex`; `w:A->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(t1:(A->complex)->(A->complex)) ((t2:(A->complex)->(A->complex)) y) =
      (\a. lam * y a)`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `(y:A->complex) IN
        ips_eigenspace v
          (\u. (t1:(A->complex)->(A->complex))
                 ((t2:(A->complex)->(A->complex)) u)) lam` THEN
      REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `lam:complex`; `y:A->complex`; `w:A->complex`]
      IPS_SEMI_INNER_LMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(ip:(A->complex)->(A->complex)->complex) y w = Cx(&0)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `lam:complex` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  (* S w = 0 by definiteness *)
  SUBGOAL_THEN
   `(t1:(A->complex)->(A->complex)) ((t2:(A->complex)->(A->complex)) w) =
    (\a. Cx(&0))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ips_space (v:(A->complex)->bool) ip` THEN
    REWRITE_TAC[ips_space] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sym" (MP_TAC o SPECL
     [`w:A->complex`;
      `(t1:(A->complex)->(A->complex))
         ((t2:(A->complex)->(A->complex)) w)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (ASSUME_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `w:A->complex`] IPS_SEMI_INNER_ZERO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* t2 w = 0 by definiteness *)
  UNDISCH_TAC `ips_space (v:(A->complex)->bool) ip` THEN
  REWRITE_TAC[ips_space] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ip:(A->complex)->(A->complex)->complex)
      ((t2:(A->complex)->(A->complex)) w) (t2 w) =
    ip w ((t1:(A->complex)->(A->complex)) (t2 w))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `w:A->complex`] IPS_SEMI_INNER_ZERO) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The composite of two integral operators with kernels in L2 of the         *)
(* product is ips_compact_op ON a subset v of L2 that receives the images    *)
(* of the outer one.                                                         *)
(* ------------------------------------------------------------------------- *)

let stfop_l2 = `measure_lp (m:A measure_space) (&2):(A->complex)->bool`;;
let stfop_ipl = `\(u:A->complex) (v:A->complex).
                  measure_integral (m:A measure_space) (\x. cnj(u x) * v x)`;;
let INTEGRAL_OPERATOR_COMPOSITE_COMPACT_ON_SUBSPACE = prove
 (`!(m:A measure_space) (k1:A#A->complex) (k2:A#A->complex)
    (v:(A->complex)->bool).
     sigma_finite_measure m /\
     k1 IN measure_lp (prod_measure m m) (&2) /\
     k2 IN measure_lp (prod_measure m m) (&2) /\
     (!x. (\y. k1(x,y)) IN measure_lp m (&2)) /\
     (!x. (\y. k2(x,y)) IN measure_lp m (&2)) /\
     v SUBSET measure_lp m (&2) /\
     (!u. u IN measure_lp m (&2) ==> integral_operator m k1 u IN v)
     ==> ips_compact_op v
           (\(u:A->complex) (v:A->complex).
               measure_integral m (\x. cnj(u x) * v x))
           (\u. integral_operator m k1 (integral_operator m k2 u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [stfop_l2; stfop_ipl; `v:(A->complex)->bool`;
    `integral_operator (m:A measure_space) (k2:A#A->complex)`;
    `integral_operator (m:A measure_space) (k1:A#A->complex)`;
    `measure_lnorm (prod_measure (m:A measure_space) m) (&2)
                   (k1:A#A->complex)`]
    IPS_COMPACT_OP_COMPOSE_RESTRICT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_OPERATOR_COMPACT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC INTEGRAL_OPERATOR_IPS_LINEAR THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `u:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                   `k1:A#A->complex`; `u:A->complex`]
      INTEGRAL_OPERATOR_LP_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_LP_2_IPS_NORM]]);;

(* ------------------------------------------------------------------------- *)
(* For kernels: a function of L2 that is orthogonal to the eigenvectors of   *)
(* T1 o T2 in v for the eigenvalues other than 0 is killed by T2.            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OPERATOR_KERNEL_NULL = prove
 (`!(m:A measure_space) (k1:A#A->complex) (k2:A#A->complex)
    (v:(A->complex)->bool) w.
     sigma_finite_measure m /\
     k1 IN measure_lp (prod_measure m m) (&2) /\
     k2 IN measure_lp (prod_measure m m) (&2) /\
     (!x. (\y. k1(x,y)) IN measure_lp m (&2)) /\
     (!x. (\y. k2(x,y)) IN measure_lp m (&2)) /\
     v SUBSET measure_lp m (&2) /\
     (\a. Cx(&0)) IN v /\
     (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
     (!c x. x IN v ==> (\a. c * x a) IN v) /\
     (!u. u IN v /\ measure_ae m (\x. u x = Cx(&0)) ==> u = (\x. Cx(&0))) /\
     (!u. u IN measure_lp m (&2) ==> integral_operator m k1 u IN v) /\
     (!u. u IN measure_lp m (&2) ==> integral_operator m k2 u IN v) /\
     (!u w. u IN measure_lp m (&2) /\ w IN measure_lp m (&2)
            ==> measure_integral m
                  (\x. cnj(integral_operator m k2 u x) * w x) =
                measure_integral m
                  (\x. cnj(u x) * integral_operator m k1 w x)) /\
     w IN measure_lp m (&2) /\
     (!lam e. ~(lam = Cx(&0)) /\
              e IN ips_eigenspace v
                     (\u. integral_operator m k1 (integral_operator m k2 u))
                     lam
              ==> measure_integral m (\x. cnj(e x) * w x) = Cx(&0))
     ==> integral_operator m k2 w = (\a. Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [stfop_l2; stfop_ipl; `v:(A->complex)->bool`;
    `integral_operator (m:A measure_space) (k1:A#A->complex)`;
    `integral_operator (m:A measure_space) (k2:A#A->complex)`;
    `w:A->complex`] IPS_COMPACT_COMPOSITE_KERNEL_NULL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_LP_2_IPS_SPACE_SUBSPACE THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`m:A measure_space`; `k1:A#A->complex`;
                   `k2:A#A->complex`; `v:(A->complex)->bool`]
      INTEGRAL_OPERATOR_COMPOSITE_COMPACT_ON_SUBSPACE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* For kernels: the conjugates of the rows of the kernel of T2 lie in the    *)
(* closed span of an orthonormal family of v that spans the eigenvectors of  *)
(* T1 o T2 for the eigenvalues other than 0.                                 *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_OPERATOR_ROWS_IN_EIGENSPAN = prove
 (`!(m:A measure_space) (k1:A#A->complex) (k2:A#A->complex)
    (v:(A->complex)->bool) (bas:(A->complex)->bool).
     sigma_finite_measure m /\
     k1 IN measure_lp (prod_measure m m) (&2) /\
     k2 IN measure_lp (prod_measure m m) (&2) /\
     (!x. (\y. k1(x,y)) IN measure_lp m (&2)) /\
     (!x. (\y. k2(x,y)) IN measure_lp m (&2)) /\
     v SUBSET measure_lp m (&2) /\
     (\a. Cx(&0)) IN v /\
     (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
     (!c x. x IN v ==> (\a. c * x a) IN v) /\
     (!u. u IN v /\ measure_ae m (\x. u x = Cx(&0)) ==> u = (\x. Cx(&0))) /\
     (!u. u IN measure_lp m (&2) ==> integral_operator m k1 u IN v) /\
     (!u. u IN measure_lp m (&2) ==> integral_operator m k2 u IN v) /\
     (!u w. u IN measure_lp m (&2) /\ w IN measure_lp m (&2)
            ==> measure_integral m
                  (\x. cnj(integral_operator m k2 u x) * w x) =
                measure_integral m
                  (\x. cnj(u x) * integral_operator m k1 w x)) /\
     bas SUBSET v /\
     ips_orthonormal (\u v. measure_integral m (\x. cnj(u x) * v x)) bas /\
     (!lam. ~(lam = Cx(&0))
            ==> ips_eigenspace v
                  (\u. integral_operator m k1 (integral_operator m k2 u)) lam
                SUBSET ips_span bas)
     ==> !x. (\y. cnj(k2(x,y))) IN
             ips_closure (measure_lp m (&2))
               (\u v. measure_integral m (\x. cnj(u x) * v x))
               (ips_span bas)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x0:A` THEN
  SUBGOAL_THEN
   `(\y. cnj((k2:A#A->complex)(x0,y))) IN measure_lp (m:A measure_space) (&2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\y:A. (k2:A#A->complex)(x0,y)`]
      MEASURE_LP_2_CNJ) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(bas:(A->complex)->bool) SUBSET measure_lp (m:A measure_space) (&2)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [stfop_l2; stfop_ipl; `bas:(A->complex)->bool`;
    `\y:A. cnj((k2:A#A->complex)(x0,y))`]
    IPS_CLOSURE_ORTHONORMAL_SPAN_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE; MEASURE_LP_2_IPS_COMPLETE];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `w:A->complex` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:A measure_space`; `k1:A#A->complex`; `k2:A#A->complex`;
    `v:(A->complex)->bool`; `w:A->complex`]
    INTEGRAL_OPERATOR_KERNEL_NULL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`lam:complex`; `e:A->complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(e:A->complex) IN ips_span bas` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->complex) IN measure_lp (m:A measure_space) (&2)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(e:A->complex) IN
        ips_eigenspace v
          (\u. integral_operator (m:A measure_space) (k1:A#A->complex)
                 (integral_operator m (k2:A#A->complex) u)) lam` THEN
      REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [stfop_l2; stfop_ipl; `bas:(A->complex)->bool`; `e:A->complex`]
      IPS_CLOSURE_ORTHONORMAL_SPAN_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE; MEASURE_LP_2_IPS_COMPLETE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [stfop_l2; stfop_ipl; `ips_span (bas:(A->complex)->bool)`]
      IPS_CLOSURE_SUBSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE] THEN
      MATCH_MP_TAC IPS_SEMI_SPAN_SUBSET THEN EXISTS_TAC stfop_ipl THEN
      ASM_REWRITE_TAC[MEASURE_LP_2_IPS_SEMI_SPACE];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `e:A->complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `w:A->complex`) THEN REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o C AP_THM `x0:A`) THEN
    REWRITE_TAC[integral_operator; CNJ_CNJ]]);;

(* ========================================================================= *)
(* The kernel of R(f) on L2 of the weighted measure.                         *)
(* ========================================================================= *)

(* Terms shared by the proofs below: the variables of the statements at      *)
(* their types, the topology and the chosen Haar measure of GL2 of the       *)
(* adeles of k, the weighted measure, and the continuous function behind the *)
(* kernel: for x, y in G                                                     *)
(*   KC(x,y) = VOL^-1 * KER(f,x,y) * |det y|^md.                             *)

let stfop_pt (n:string) = mk_var(n,`:stfop_ad^2^2`);;
let stfop_fn (n:string) = mk_var(n,`:stfop_ad^2^2->complex`);;
let stfop_s0 = `s0:stfop_ad^2^2->bool`;;
let stfop_xc = `xc:stfop_ad->complex`;;
let stfop_nuz = `nuz:(stfop_ad)measure_space`;;
let stfop_omega = `omega:stfop_ad->bool`;;
let stfop_top =
 `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
  :(stfop_ad^2^2)topology`;;
let stfop_haar =
 `(@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
         (general_linear_topology (adele_ring k) (adele_topology k)) m)
  :(stfop_ad^2^2)measure_space`;;
let stfop_m0 =
 `restrict_measure
    (@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
           (general_linear_topology (adele_ring k) (adele_topology k)) m)
    (s0:stfop_ad^2^2->bool)`;;
let stfop_wm = `weighted_measure (k:A ring) s0 md`;;
let stfop_kc =
 `\p:stfop_ad^2^2#stfop_ad^2^2.
     Cx(inv(cbd_central_volume (k:A ring) nuz omega alpha beta)) *
     cbd_kernel k nuz omega xc f (FST p) (SND p) *
     Cx(idele_norm k (ring_matrix_det (adele_ring k) (SND p)) rpow md)`;;

(* x IN t from assumptions x IN s and s SUBSET t, and the like.              *)

let (STFOP_SUBSET_TAC:tactic) =
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[];;

(* ------------------------------------------------------------------------- *)
(* Small facts: the weight times its inverse; a positive number times its    *)
(* inverse. (The norm of the determinant is positive on G: GPSK_ADET_POS of  *)
(* FLT/cbd_gps_kernel.ml.)                                                   *)
(* ------------------------------------------------------------------------- *)

let STFOP_WEIGHT_CANCEL = prove
 (`!n md. &0 < n ==> Cx(n rpow (--md)) * Cx(n rpow md) = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CX_MUL; CX_INJ; RPOW_NEG] THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]);;

let STFOP_INV_CANCEL = prove
 (`!v. &0 < v ==> Cx(inv v) * Cx v = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)

(* The weight of the second variable is continuous on G x G.                 *)
(* ------------------------------------------------------------------------- *)

let STFOP_WEIGHT_CONTINUOUS = prove
 (`!(k:A ring) md.
        number_field k
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (general_linear_topology (adele_ring k) (adele_topology k)),
              euclidean)
             (\p:stfop_ad^2^2#stfop_ad^2^2.
                  Cx(idele_norm k (ring_matrix_det (adele_ring k) (SND p))
                     rpow md))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\p:stfop_ad^2^2#stfop_ad^2^2.
        Cx(idele_norm (k:A ring) (ring_matrix_det (adele_ring k) (SND p))
           rpow md)) =
    (\x. Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow md)) o
    SND`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC stfop_top THEN
  REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* KC is continuous on G x G (GPS_KERNEL_CONTINUOUS and the continuity of    *)
(* the weight).                                                              *)
(* ------------------------------------------------------------------------- *)

let STFOP_KC_CONTINUOUS = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex).
        number_field k /\
        cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring k) (adele_topology k))
               (general_linear_topology (adele_ring k) (adele_topology k)),
              euclidean)
             (\p. Cx(inv(cbd_central_volume k nuz omega alpha beta)) *
                  cbd_kernel k nuz omega xc f (FST p) (SND p) *
                  Cx(idele_norm k (ring_matrix_det (adele_ring k) (SND p))
                     rpow md))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
      stfop_omega; stfop_xc; stfop_fn "f"] GPS_KERNEL_CONTINUOUS) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC STFOP_WEIGHT_CONTINUOUS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A bound of the kernel on a band of the determinant gives a bound of KC    *)
(* on that band.                                                             *)
(* ------------------------------------------------------------------------- *)

let STFOP_KC_BAND = prove
 (`!(k:A ring) alpha beta nuz omega xc md (f:stfop_ad^2^2->complex)
    a1 b1 bd.
        number_field k /\ &0 < a1 /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN group_carrier(general_linear_group(adele_ring k)) /\
               a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
               idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
               a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
               idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
               ==> norm(cbd_kernel k nuz omega xc f x y) <= bd)
        ==> !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN group_carrier(general_linear_group(adele_ring k)) /\
                  a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                  idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                  a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                  idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                  ==> norm(Cx(inv(cbd_central_volume k nuz omega alpha
                                    beta)) *
                           cbd_kernel k nuz omega xc f x y *
                           Cx(idele_norm k (ring_matrix_det (adele_ring k) y)
                              rpow md)) <=
                      abs(inv(cbd_central_volume k nuz omega alpha beta)) *
                      abs bd * (a1 rpow md + b1 rpow md)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "bd"))) THEN
  MAP_EVERY X_GEN_TAC [stfop_pt "x"; stfop_pt "y"] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
    REMOVE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`a1:real`; `b1:real`;
      `idele_norm (k:A ring)
         (ring_matrix_det (adele_ring k) (y:stfop_ad^2^2))`; `md:real`]
     RPOW_SLAB_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A bound of the kernel of f on a band of the determinant gives a bound of  *)
(* the kernel of the flat of f on that band: by GPS_KERNEL_FLAT              *)
(*   |KER(flat f,x,y)| * |det y|^md = |KER(f,y,x)| * |det x|^md.             *)
(* ------------------------------------------------------------------------- *)

let STFOP_REAL_FLAT_BOUND = prove
 (`!p q r s bd sb qb.
        &0 < q /\ &0 < s /\ s <= sb /\ inv q <= qb /\ &0 <= r /\ r <= bd /\
        p * q = r * s
        ==> p <= abs bd * sb * qb`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p = r * s * inv q` SUBST1_TAC THENL
   [UNDISCH_TAC `p * q = r * s` THEN UNDISCH_TAC `&0 < q` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ];
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ]]);;

let stfop_nx =
 `idele_norm (k:A ring) (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2))`;;
let stfop_ny =
 `idele_norm (k:A ring) (ring_matrix_det (adele_ring k) (y:stfop_ad^2^2))`;;

let STFOP_BAND_FLAT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex)
    a1 b1 bd.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        &0 < a1 /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN group_carrier(general_linear_group(adele_ring k)) /\
               a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
               idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
               a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
               idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
               ==> norm(cbd_kernel k nuz omega xc f x y) <= bd)
        ==> !x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
                  y IN group_carrier(general_linear_group(adele_ring k)) /\
                  a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                  idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                  a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                  idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                  ==> norm(cbd_kernel k nuz omega xc (spectrum_flat k md f)
                             x y) <=
                      abs bd * (a1 rpow md + b1 rpow md) *
                      (a1 rpow (--md) + b1 rpow (--md))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [stfop_pt "x"; stfop_pt "y"] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a1:real`; `b1:real`; stfop_nx; `md:real`]
    RPOW_SLAB_BOUNDS) THEN
  MP_TAC(ISPECL [`a1:real`; `b1:real`; stfop_ny; `md:real`]
    RPOW_SLAB_BOUNDS) THEN
  MP_TAC(ISPECL [`a1:real`; `b1:real`; stfop_ny; `--md:real`]
    RPOW_SLAB_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC STFOP_REAL_FLAT_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`idele_norm (k:A ring)
       (ring_matrix_det (adele_ring k) (y:stfop_ad^2^2)) rpow md`;
    `norm(cbd_kernel (k:A ring) nuz omega xc f
            (y:stfop_ad^2^2) (x:stfop_ad^2^2))`;
    `idele_norm (k:A ring)
       (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2)) rpow md`] THEN
  ASM_REWRITE_TAC[NORM_POS_LE; GSYM RPOW_NEG] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; stfop_fn "f"; stfop_pt "x"; stfop_pt "y"]
   GPS_KERNEL_FLAT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_CNJ] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t`]);;

(* ========================================================================= *)
(* Continuous functions that are bounded on a slab domain are square         *)
(* integrable for its weighted measure; the same on the product.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One variable.                                                             *)
(* ------------------------------------------------------------------------- *)

let STFOP_L2_BOUNDED = prove
 (`!(k:A ring) alpha beta s0 md (v:stfop_ad^2^2->complex) b.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        (!x. x IN s0 ==> norm(v x) <= b)
        ==> v IN measure_lp (weighted_measure k s0 md) (&2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_LP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0]
    GPSD_SLAB_DOMAIN_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC GPSD_L2_BOUNDED THEN EXISTS_TAC `b:real` THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_RESTRICT_MEASURE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; stfop_fn "v"] GPSD_CONTINUOUS_MEASURABLE) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function that is continuous on G x G is measurable for the product of   *)
(* the weighted measure of a slab domain with itself (the weighted measure   *)
(* has the measurable sets of the restricted Haar measure, which contain the *)
(* open sets of the subspace).                                               *)
(* ------------------------------------------------------------------------- *)

let STFOP_PROD_WEIGHTED_MEASURABLE = prove
 (`!(k:A ring) alpha beta s0 md (hh:stfop_ad^2^2#stfop_ad^2^2->complex).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        continuous_map
         (prod_topology
           (general_linear_topology (adele_ring k) (adele_topology k))
           (general_linear_topology (adele_ring k) (adele_topology k)),
          euclidean) hh
        ==> measure_measurable
             (prod_measure (weighted_measure k s0 md)
                           (weighted_measure k s0 md)) hh`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` GPSD_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o el 3 o CONJUNCTS o
             GEN_REWRITE_RULE I [haar_measure]) THEN
  REWRITE_TAC[radon_measure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [stfop_top; stfop_haar; stfop_s0]
    RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN] THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC) THEN
  MP_TAC(ISPECL [stfop_m0; `spectrum_weight (k:A ring) md`]
    DENSITY_MEASURE_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM weighted_measure] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC PROD_MEASURE_MEASURABLE_CONTINUOUS_MAP THEN
  MAP_EVERY EXISTS_TAC
   [`subtopology
       (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
       (s0:stfop_ad^2^2->bool)`;
    `subtopology
       (general_linear_topology (adele_ring (k:A ring)) (adele_topology k))
       (s0:stfop_ad^2^2->bool)`] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_SUBTOPOLOGY;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
  REWRITE_TAC[PROD_TOPOLOGY_SUBTOPOLOGY] THEN
  REPEAT(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two variables.                                                            *)
(* ------------------------------------------------------------------------- *)

let STFOP_L2_PROD_BOUNDED = prove
 (`!(k:A ring) alpha beta s0 md (hh:stfop_ad^2^2#stfop_ad^2^2->complex) b.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        continuous_map
         (prod_topology
           (general_linear_topology (adele_ring k) (adele_topology k))
           (general_linear_topology (adele_ring k) (adele_topology k)),
          euclidean) hh /\
        (!x y. x IN s0 /\ y IN s0 ==> norm(hh(x,y)) <= b)
        ==> hh IN measure_lp
                   (prod_measure (weighted_measure k s0 md)
                                 (weighted_measure k s0 md)) (&2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC GPSD_L2_BOUNDED THEN EXISTS_TAC `b:real` THEN
  ASM_REWRITE_TAC[PROD_MEASURE_CARRIER] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(SMT[PROD_MEASURE_RECTANGLE]
     `s IN measure_finite m1 /\ t IN measure_finite m2
      ==> s CROSS t IN
          measure_finite(prod_measure (m1:C measure_space)
                                      (m2:D measure_space))`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC STFOP_PROD_WEIGHTED_MEASURABLE THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The kernel KW(f) for a continuous f of compact support whose kernel is    *)
(* bounded on the bands of the determinant: it is square integrable on the   *)
(* product and all its rows are square integrable. (An annihilated finite    *)
(* sum of factorizable test functions is such an f, by GPS_KERNEL_BAND_      *)
(* BOUND, and so is its flat: STFOP_SETUP below.)                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* KW(f) is square integrable on the product: on G x G it is KC, which is    *)
(* continuous and bounded on s0 x s0.                                        *)
(* ------------------------------------------------------------------------- *)

let STFOP_KW_L2_PROD = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex) bd.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        (!x y. x IN group_carrier(general_linear_group(adele_ring k)) /\
               y IN group_carrier(general_linear_group(adele_ring k)) /\
               alpha <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
               idele_norm k (ring_matrix_det (adele_ring k) x) <= beta /\
               alpha <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
               idele_norm k (ring_matrix_det (adele_ring k) y) <= beta
               ==> norm(cbd_kernel k nuz omega xc f x y) <= bd)
        ==> cbd_weighted_kernel k nuz omega alpha beta xc md f IN
            measure_lp
             (prod_measure (weighted_measure k s0 md)
                           (weighted_measure k s0 md)) (&2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
                 stfop_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_nuz; stfop_omega; stfop_xc;
    `md:real`; stfop_fn "f"; `alpha:real`; `beta:real`; `bd:real`]
   STFOP_KC_BAND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "kc")] THEN
  MATCH_MP_TAC MEASURE_LP_EQ_ON THEN EXISTS_TAC stfop_kc THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFOP_L2_PROD_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    USE_THEN "kc" (fun th ->
      EXISTS_TAC(rand(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
        stfop_omega; stfop_xc; `md:real`; stfop_fn "f"]
       STFOP_KC_CONTINUOUS) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [stfop_pt "x"; stfop_pt "y"] THEN STRIP_TAC THEN
      USE_THEN "kc" MATCH_MP_TAC THEN STFOP_SUBSET_TAC];
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                    cbd_weighted_kernel] THEN
    MAP_EVERY X_GEN_TAC [stfop_pt "x"; stfop_pt "y"] THEN STRIP_TAC THEN
    STFOP_SUBSET_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Every row of KW(f) is square integrable: the row of x in G is a           *)
(* continuous function of y, bounded on s0 (the band that contains |det x|   *)
(* and the slab); the row of x outside G is 0.                               *)
(* ------------------------------------------------------------------------- *)

let stfop_mina =
 `min alpha (idele_norm (k:A ring)
              (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2)))`;;
let stfop_maxb =
 `max beta (idele_norm (k:A ring)
             (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2)))`;;

let STFOP_KW_ROWS = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex).
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        (!a1 b1.
           &0 < a1
           ==> ?bd. !x y.
                 x IN group_carrier(general_linear_group(adele_ring k)) /\
                 y IN group_carrier(general_linear_group(adele_ring k)) /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                 idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                 idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                 ==> norm(cbd_kernel k nuz omega xc f x y) <= bd)
        ==> !x. (\y. cbd_weighted_kernel k nuz omega alpha beta xc md f
                       (x,y)) IN
                measure_lp (weighted_measure k s0 md) (&2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
                 stfop_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; stfop_fn "f"] STFOP_KC_CONTINUOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  X_GEN_TAC (stfop_pt "x") THEN
  ASM_CASES_TAC
   `(x:stfop_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_weighted_kernel; GSYM COMPLEX_VEC_0;
                    MEASURE_LP_2_ZERO]] THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [stfop_mina; stfop_maxb]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_nuz; stfop_omega; stfop_xc;
    `md:real`; stfop_fn "f"; stfop_mina; stfop_maxb; `bd:real`]
   STFOP_KC_BAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "kc")] THEN
  MATCH_MP_TAC MEASURE_LP_EQ_ON THEN
  EXISTS_TAC
   `\y:stfop_ad^2^2.
       Cx(inv(cbd_central_volume (k:A ring) nuz omega alpha beta)) *
       cbd_kernel k nuz omega xc f x y *
       Cx(idele_norm k (ring_matrix_det (adele_ring k) y) rpow md)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFOP_L2_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
    USE_THEN "kc" (fun th ->
      EXISTS_TAC(rand(snd(dest_imp(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [stfop_top; stfop_top; `euclidean:(complex)topology`; stfop_kc;
        stfop_pt "x"] CONTINUOUS_MAP_SECTION) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
      X_GEN_TAC (stfop_pt "y") THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(y:stfop_ad^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring))) /\
        alpha <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
        idele_norm k (ring_matrix_det (adele_ring k) y) <= beta`
      STRIP_ASSUME_TAC THENL [STFOP_SUBSET_TAC; ALL_TAC] THEN
      USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `alpha <= t /\ t <= beta
        ==> min alpha n <= n /\ n <= max beta n /\
            min alpha n <= t /\ t <= max beta n`) THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[cbd_weighted_kernel]]);;

(* ========================================================================= *)
(* The integral operator of KW(f) on L2 of the weighted measure.             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The value of the operator at a point x of G: the weight of the measure    *)
(* and the factor |det y|^md of the kernel cancel, so it is VOL^-1 times the *)
(* integral over s0 of KER(f,x,y) * u y for the Haar measure. Outside G the  *)
(* value is 0. No hypothesis on u.                                           *)
(* ------------------------------------------------------------------------- *)

let STFOP_OPERATOR_VALUE = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex) u x.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> integral_operator (weighted_measure k s0 md)
              (cbd_weighted_kernel k nuz omega alpha beta xc md f) u x =
            Cx(inv(cbd_central_volume k nuz omega alpha beta)) *
            measure_integral
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring k))
                       (general_linear_topology (adele_ring k)
                                                (adele_topology k)) m)
                s0)
              (\y. cbd_kernel k nuz omega xc f x y * u y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[integral_operator] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`;
    `\y:stfop_ad^2^2.
        cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md f (x,y) *
        (u:stfop_ad^2^2->complex) y`] GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  ASM_REWRITE_TAC[cbd_weighted_kernel] THEN
  X_GEN_TAC (stfop_pt "y") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (y:stfop_ad^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[] THEN
    STFOP_SUBSET_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `md:real` o MATCH_MP STFOP_WEIGHT_CANCEL) THEN
  CONV_TAC COMPLEX_RING);;

let STFOP_OPERATOR_ZERO = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex) u x.
        ~(x IN group_carrier(general_linear_group(adele_ring k)))
        ==> integral_operator (weighted_measure k s0 md)
              (cbd_weighted_kernel k nuz omega alpha beta xc md f) u x =
            Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[integral_operator; cbd_weighted_kernel;
                  COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

(* ------------------------------------------------------------------------- *)
(* The image of any function under the operator is invariant under GL2(k)    *)
(* on the left and has the central character xc (GPS_KERNEL_EQUIVARIANT in   *)
(* the first variable).                                                      *)
(* ------------------------------------------------------------------------- *)

let STFOP_OPERATOR_LSXI = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex) u.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0))
        ==> is_ls_xi_function k {z | ring_unit (adele_ring k) z} xc
              (integral_operator (weighted_measure k s0 md)
                 (cbd_weighted_kernel k nuz omega alpha beta xc md f) u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPEC `k:A ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:A^2^2`; stfop_pt "x"] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_map (adele_map k) (q:A^2^2)) (x:stfop_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[STFOP_OPERATOR_VALUE] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC (stfop_pt "y") THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
      stfop_omega; stfop_xc; stfop_fn "f"; stfop_pt "x"; stfop_pt "y"]
     GPS_KERNEL_EQUIVARIANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN STFOP_SUBSET_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:A^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`z:stfop_ad`; stfop_pt "x"] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_scalar (adele_ring k) (z:stfop_ad))
        (x:stfop_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[STFOP_OPERATOR_VALUE] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `(i1:complex) = c * i2 ==> v * i1 = c * v * i2`) THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC (stfop_pt "y") THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
      stfop_omega; stfop_xc; stfop_fn "f"; stfop_pt "x"; stfop_pt "y"]
     GPS_KERNEL_EQUIVARIANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN STFOP_SUBSET_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:stfop_ad` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* The local domination: near every point x of G (on the open set where the  *)
(* norm of the determinant is within |det x| / 2 of |det x|) and for all y   *)
(* in s0 the integrand KW(f)(x',y) * u y is bounded by a multiple of |u y|,  *)
(* which is integrable because the measure is finite. The kernel is bounded  *)
(* on the band that contains the slab and that open set.                     *)
(* ------------------------------------------------------------------------- *)

let stfop_mina2 =
 `min alpha
      (idele_norm (k:A ring)
         (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2)) / &2)`;;
let stfop_maxb2 =
 `max beta
      (&2 * idele_norm (k:A ring)
              (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2)))`;;

let STFOP_OPERATOR_DOMINATED = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex) u x.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        (!a1 b1.
           &0 < a1
           ==> ?bd. !x y.
                 x IN group_carrier(general_linear_group(adele_ring k)) /\
                 y IN group_carrier(general_linear_group(adele_ring k)) /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                 idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                 idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                 ==> norm(cbd_kernel k nuz omega xc f x y) <= bd) /\
        u IN measure_lp (weighted_measure k s0 md) (&2) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> ?w h. open_in
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   w /\
                  x IN w /\
                  measure_real_integrable (weighted_measure k s0 md) h /\
                  !x' y. x' IN w /\ y IN s0
                         ==> norm(cbd_weighted_kernel k nuz omega alpha beta
                                    xc md f (x',y) * u y) <= h y`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
                 stfop_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `&0 < idele_norm (k:A ring)
           (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [stfop_mina2; stfop_maxb2]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_HALF]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_nuz; stfop_omega; stfop_xc;
    `md:real`; stfop_fn "f"; stfop_mina2; stfop_maxb2; `bd:real`]
   STFOP_KC_BAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_MIN; REAL_HALF] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "kc")] THEN
  EXISTS_TAC
   `{x':stfop_ad^2^2 |
       x' IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
       abs(idele_norm k (ring_matrix_det (adele_ring k) (x:stfop_ad^2^2)) -
           idele_norm k (ring_matrix_det (adele_ring k) x')) <
       idele_norm k (ring_matrix_det (adele_ring k) x) / &2}` THEN
  USE_THEN "kc" (fun th ->
    EXISTS_TAC(subst
     [rand(snd(dest_imp(snd(strip_forall(concl th))))),`bnd:real`]
     `\y:stfop_ad^2^2. abs bnd * norm((u:stfop_ad^2^2->complex) y)`)) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_IDELE_NORM_DET_BALL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_SUB_REFL; REAL_ABS_NUM; REAL_HALF];
    MATCH_MP_TAC(MESON[MEASURE_REAL_INTEGRAL_LMUL]
     `measure_real_integrable (m:C measure_space) f
      ==> measure_real_integrable m (\x. c * f x)`) THEN
    MATCH_MP_TAC MEASURE_LP_2_NORM_INTEGRABLE_FINITE THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [stfop_pt "x'"; stfop_pt "y"] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y:stfop_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      alpha <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
      idele_norm k (ring_matrix_det (adele_ring k) y) <= beta`
    STRIP_ASSUME_TAC THENL [STFOP_SUBSET_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[cbd_weighted_kernel] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
    USE_THEN "kc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 < n /\ abs(n - t) < n / &2 /\ alpha <= s /\ s <= beta
      ==> min alpha (n / &2) <= t /\ t <= max beta (&2 * n) /\
          min alpha (n / &2) <= s /\ s <= max beta (&2 * n)`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The image of every square integrable u is continuous on G (no value of u  *)
(* is used): the integral with the parameter x of KW(f)(x,y) * u y, by       *)
(* CONTINUOUS_MAP_MEASURE_INTEGRAL_DOMINATED. The topology of G is second    *)
(* countable; the integrand is integrable because the rows are in L2; it is  *)
(* continuous in x because KC is; the domination is                          *)
(* STFOP_OPERATOR_DOMINATED.                                                 *)
(* ------------------------------------------------------------------------- *)

let STFOP_OPERATOR_CONTINUOUS = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex) u.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        (!a1 b1.
           &0 < a1
           ==> ?bd. !x y.
                 x IN group_carrier(general_linear_group(adele_ring k)) /\
                 y IN group_carrier(general_linear_group(adele_ring k)) /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                 idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                 idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                 ==> norm(cbd_kernel k nuz omega xc f x y) <= bd) /\
        u IN measure_lp (weighted_measure k s0 md) (&2)
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (integral_operator (weighted_measure k s0 md)
                (cbd_weighted_kernel k nuz omega alpha beta xc md f) u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
                 stfop_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; stfop_fn "f"] STFOP_KC_CONTINUOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; stfop_fn "f"] STFOP_KW_ROWS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "rows")] THEN
  REWRITE_TAC[integral_operator] THEN
  MP_TAC(ISPECL
   [stfop_top; stfop_wm;
    `\p:stfop_ad^2^2#stfop_ad^2^2.
        cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md f p *
        (u:stfop_ad^2^2->complex) (SND p)`]
   CONTINUOUS_MAP_MEASURE_INTEGRAL_DOMINATED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SECOND_COUNTABLE_IMP_FIRST_COUNTABLE THEN
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC (stfop_pt "x") THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [stfop_wm;
      `\y:stfop_ad^2^2.
          cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md f
            (x,y)`;
      stfop_fn "u"] MEASURE_LP_2_MUL_INTEGRABLE) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC (stfop_pt "y") THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:stfop_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    ASSUME_TAC THENL [STFOP_SUBSET_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:stfop_ad^2^2.
         (Cx(inv(cbd_central_volume (k:A ring) nuz omega alpha beta)) *
          cbd_kernel k nuz omega xc f x y *
          Cx(idele_norm k (ring_matrix_det (adele_ring k) (y:stfop_ad^2^2))
             rpow md)) *
         (u:stfop_ad^2^2->complex) y` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; cbd_weighted_kernel] THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_RMUL THEN
      MP_TAC(ISPECL
       [stfop_top; stfop_top; `euclidean:(complex)topology`; stfop_kc;
        stfop_pt "y"] CONTINUOUS_MAP_SECTION_SND) THEN
      ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]];
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    X_GEN_TAC (stfop_pt "x") THEN DISCH_TAC THEN
    MATCH_MP_TAC STFOP_OPERATOR_DOMINATED THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The image of a square integrable u is bounded on s0: for x in s0 the row  *)
(* of x is bounded on s0 (the band of the slab), so the integral against u   *)
(* is at most the bound times the square root of the volume times the norm   *)
(* of u (GPSD_PAIRING_BOUND).                                                *)
(* ------------------------------------------------------------------------- *)

let STFOP_OPERATOR_BOUNDED = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex) u.
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        (!a1 b1.
           &0 < a1
           ==> ?bd. !x y.
                 x IN group_carrier(general_linear_group(adele_ring k)) /\
                 y IN group_carrier(general_linear_group(adele_ring k)) /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                 idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                 idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                 ==> norm(cbd_kernel k nuz omega xc f x y) <= bd) /\
        u IN measure_lp (weighted_measure k s0 md) (&2)
        ==> ?b. !x. x IN s0
                    ==> norm(integral_operator (weighted_measure k s0 md)
                               (cbd_weighted_kernel k nuz omega alpha beta
                                  xc md f) u x) <= b`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
                 stfop_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car")
      (ASSUME_TAC o CONJUNCT1))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; stfop_fn "f"] STFOP_KW_ROWS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "rows")] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`alpha:real`; `beta:real`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_nuz; stfop_omega; stfop_xc;
    `md:real`; stfop_fn "f"; `alpha:real`; `beta:real`; `bd:real`]
   STFOP_KC_BAND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "kc")] THEN
  USE_THEN "kc" (fun th ->
    EXISTS_TAC(subst
     [rand(snd(dest_imp(snd(strip_forall(concl th))))),`bnd:real`]
     `(abs bnd *
       sqrt(measure_value (weighted_measure (k:A ring) s0 md)
              (measure_carrier (weighted_measure k s0 md)))) *
      measure_lnorm (weighted_measure k s0 md) (&2)
        (u:stfop_ad^2^2->complex)`)) THEN
  X_GEN_TAC (stfop_pt "x") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:stfop_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL [STFOP_SUBSET_TAC; ALL_TAC] THEN
  REWRITE_TAC[integral_operator] THEN
  MATCH_MP_TAC GPSD_PAIRING_BOUND THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "rows" (MP_TAC o SPEC (stfop_pt "x")) THEN
    REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN SIMP_TAC[];
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC (stfop_pt "y") THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[cbd_weighted_kernel] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
    USE_THEN "kc" MATCH_MP_TAC THEN STFOP_SUBSET_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [stfop_wm;
      `\y:stfop_ad^2^2.
          cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md f
            (x,y)`;
      stfop_fn "u"] MEASURE_LP_2_MUL_INTEGRABLE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The operator maps L2 of the weighted measure into the continuous members: *)
(* the image is invariant under GL2(k) with central character xc, continuous *)
(* on G, bounded on s0 (so square integrable there) and 0 outside G.         *)
(* ------------------------------------------------------------------------- *)

let STFOP_OPERATOR_MEMBER = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md (f:stfop_ad^2^2->complex).
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) f /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring k) (adele_topology k))
                cpt /\
               !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
        (!a1 b1.
           &0 < a1
           ==> ?bd. !x y.
                 x IN group_carrier(general_linear_group(adele_ring k)) /\
                 y IN group_carrier(general_linear_group(adele_ring k)) /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                 idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                 a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                 idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                 ==> norm(cbd_kernel k nuz omega xc f x y) <= bd)
        ==> !u. u IN measure_lp (weighted_measure k s0 md) (&2)
                ==> integral_operator (weighted_measure k s0 md)
                      (cbd_weighted_kernel k nuz omega alpha beta xc md f)
                      u IN
                    cbd_cont_members k s0 xc`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC (stfop_fn "u") THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; stfop_fn "f"; stfop_fn "u"]
   STFOP_OPERATOR_CONTINUOUS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; stfop_fn "f"; stfop_fn "u"]
   STFOP_OPERATOR_BOUNDED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_TAC `b:real`)] THEN
  REWRITE_TAC[GPSD_CONT_MEMBERS] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC STFOP_OPERATOR_LSXI THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0;
                   `md:real`] GPS_WEIGHTED_LP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC STFOP_L2_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `b:real`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC (stfop_pt "x") THEN DISCH_TAC THEN
    MATCH_MP_TAC STFOP_OPERATOR_ZERO THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The operator statements for an annihilated finite sum f of                *)
(* factorizable test functions.                                              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Such an f and its flat are continuous of compact support, and their       *)
(* kernels are bounded on the bands of the determinant (GPS_KERNEL_BAND_     *)
(* BOUND for f; STFOP_BAND_FLAT for the flat).                               *)
(* ------------------------------------------------------------------------- *)

let STFOP_SETUP = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a (f:stfop_ad^2^2->complex).
        number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
        (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn k (fj j)) /\
                      f = (\x. vsum {j | j < m} (\j. fj j x))) /\
        cbd_annihilated_by k a f
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean) f /\
            (?cpt. compact_in
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) cpt /\
                   !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
            (!a1 b1.
               &0 < a1
               ==> ?bd. !x y.
                     x IN group_carrier(general_linear_group(adele_ring k)) /\
                     y IN group_carrier(general_linear_group(adele_ring k)) /\
                     a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                     idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                     a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                     idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                     ==> norm(cbd_kernel k nuz omega xc f x y) <= bd) /\
            continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean) (spectrum_flat k md f) /\
            (?cpt. compact_in
                    (general_linear_topology (adele_ring k)
                                             (adele_topology k)) cpt /\
                   !pt. ~(pt IN cpt) ==> spectrum_flat k md f pt = Cx(&0)) /\
            (!a1 b1.
               &0 < a1
               ==> ?bd. !x y.
                     x IN group_carrier(general_linear_group(adele_ring k)) /\
                     y IN group_carrier(general_linear_group(adele_ring k)) /\
                     a1 <= idele_norm k (ring_matrix_det (adele_ring k) x) /\
                     idele_norm k (ring_matrix_det (adele_ring k) x) <= b1 /\
                     a1 <= idele_norm k (ring_matrix_det (adele_ring k) y) /\
                     idele_norm k (ring_matrix_det (adele_ring k) y) <= b1
                     ==> norm(cbd_kernel k nuz omega xc
                                (spectrum_flat k md f) x y) <= bd)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; stfop_fn "f"] GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`k:A ring`; `md:real`; stfop_fn "f"]
    GPS_FLAT_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a1:real`; `b1:real`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
      stfop_omega; stfop_xc; `a:A`; stfop_fn "f"; `a1:real`; `b1:real`]
     GPS_KERNEL_BAND_BOUND) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "bb") THEN
    MAP_EVERY X_GEN_TAC [`a1:real`; `b1:real`] THEN DISCH_TAC THEN
    USE_THEN "bb" (MP_TAC o SPECL [`a1:real`; `b1:real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `bd:real` ASSUME_TAC) THEN
    EXISTS_TAC
     `abs bd * (a1 rpow md + b1 rpow md) *
      (a1 rpow (--md) + b1 rpow (--md))` THEN
    MATCH_MP_TAC STFOP_BAND_FLAT THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; stfop_s0] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The hypotheses of a statement as assumptions, with the facts              *)
(* of STFOP_SETUP (the bounds on the bands labelled "bb" for f and "bbf" for *)
(* its flat), the slab domain and its facts (GPSD_SLAB_FACTS).               *)

let (STFOP_SETUP_TAC:tactic) =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; `a:A`; stfop_fn "f"] STFOP_SETUP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "bb") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bbf")))))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
                 stfop_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC];;

(* ------------------------------------------------------------------------- *)
(* STF_OPERATOR_KERNEL: the kernels of f and of its flat are square          *)
(* integrable on the product and have all rows in L2 of the weighted         *)
(* measure.                                                                  *)
(* ------------------------------------------------------------------------- *)

let STF_OPERATOR_KERNEL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)).
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ (?(m:num) fj. (!j. j
        < m ==> is_factorizable_test_fn k (fj j)) /\ f = (\x. vsum {j | j <
        m} (\j. fj j x))) /\ cbd_annihilated_by k a f
    ==> (cbd_weighted_kernel k nuz omega alpha beta xc md f) IN measure_lp
        (prod_measure (weighted_measure k s0 md) (weighted_measure k s0 md))
        (&2) /\
        (!x. (\y. (cbd_weighted_kernel k nuz omega alpha beta xc md f) (x,y))
            IN measure_lp (weighted_measure k s0 md) (&2)) /\
        (cbd_weighted_kernel k nuz omega alpha beta xc md (spectrum_flat k md
            f)) IN measure_lp (prod_measure (weighted_measure k s0 md)
            (weighted_measure k s0 md)) (&2) /\
        (!x. (\y. (cbd_weighted_kernel k nuz omega alpha beta xc md
            (spectrum_flat k md f)) (x,y)) IN measure_lp (weighted_measure k
            s0 md) (&2))`,
  STFOP_SETUP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "bb" (MP_TAC o SPECL [`alpha:real`; `beta:real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `bd:real` ASSUME_TAC) THEN
    MATCH_MP_TAC STFOP_KW_L2_PROD THEN EXISTS_TAC `bd:real` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC STFOP_KW_ROWS THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "bbf" (MP_TAC o SPECL [`alpha:real`; `beta:real`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `bd:real` ASSUME_TAC) THEN
    MATCH_MP_TAC STFOP_KW_L2_PROD THEN EXISTS_TAC `bd:real` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC STFOP_KW_ROWS THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* STF_OPERATOR_CONT_MEMBER: the operators of f and of its flat map L2 of    *)
(* the weighted measure into the continuous members.                         *)
(* ------------------------------------------------------------------------- *)

let STF_OPERATOR_CONT_MEMBER = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)).
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ (?(m:num) fj. (!j. j
        < m ==> is_factorizable_test_fn k (fj j)) /\ f = (\x. vsum {j | j <
        m} (\j. fj j x))) /\ cbd_annihilated_by k a f
    ==> (!u. u IN measure_lp (weighted_measure k s0 md) (&2) ==>
        (integral_operator (weighted_measure k s0 md) (cbd_weighted_kernel k
        nuz omega alpha beta xc md f)) u IN (cbd_cont_members k s0 xc)) /\
        (!u. u IN measure_lp (weighted_measure k s0 md) (&2)
             ==> (integral_operator (weighted_measure k s0 md)
                 (cbd_weighted_kernel k nuz omega alpha beta xc md
                 (spectrum_flat k md f))) u IN (cbd_cont_members k s0 xc))`,
  STFOP_SETUP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC STFOP_OPERATOR_MEMBER THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* STF_OPERATOR_CONV_OP: on a continuous member the operator of a            *)
(* continuous f of compact support is conv_op k f (STFOP_OPERATOR_VALUE and  *)
(* GPS_KERNEL_CONV_OP at the points of G; both sides are 0 outside G).       *)
(* ------------------------------------------------------------------------- *)

let STF_OPERATOR_CONV_OP = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)) u.
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ continuous_map
        (general_linear_topology (adele_ring k) (adele_topology k),euclidean)
        f /\ (?cpt. compact_in (general_linear_topology (adele_ring k)
        (adele_topology k)) cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\ u
        IN (cbd_cont_members k s0 xc)
    ==> (integral_operator (weighted_measure k s0 md) (cbd_weighted_kernel k
        nuz omega alpha beta xc md f)) u = conv_op k f u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GPSD_CONT_MEMBERS]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC (stfop_pt "x") THEN
  ASM_CASES_TAC
   `(x:stfop_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL [ALL_TAC; ASM_SIMP_TAC[STFOP_OPERATOR_ZERO; conv_op]] THEN
  ASM_SIMP_TAC[STFOP_OPERATOR_VALUE] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; stfop_fn "f"; stfop_fn "u"; stfop_pt "x"]
   GPS_KERNEL_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STFOP_INV_CANCEL) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* STF_OPERATOR_ADJOINT: the operators of f and of its flat are adjoint to   *)
(* each other on L2 of the weighted measure (INTEGRAL_OPERATOR_ADJOINT of    *)
(* FLT/cbd_hs_kernel.ml at the kernel of the flat; on s0 x s0 the            *)
(* conjugate of KW(flat f) at the swapped pair is KW(f), by                  *)
(* GPS_KERNEL_FLAT).                                                         *)
(* ------------------------------------------------------------------------- *)

let stfop_kwf =
 `cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md
    (spectrum_flat k md f)`;;

let STF_OPERATOR_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)) u v.
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ (?(m:num) fj. (!j. j
        < m ==> is_factorizable_test_fn k (fj j)) /\ f = (\x. vsum {j | j <
        m} (\j. fj j x))) /\ cbd_annihilated_by k a f /\
    u IN measure_lp (weighted_measure k s0 md) (&2) /\ v IN measure_lp
        (weighted_measure k s0 md) (&2)
    ==> measure_integral (weighted_measure k s0 md) (\x.
        cnj((integral_operator (weighted_measure k s0 md)
        (cbd_weighted_kernel k nuz omega alpha beta xc md f)) u x) * v x) =
        measure_integral (weighted_measure k s0 md) (\x. cnj(u x) *
            (integral_operator (weighted_measure k s0 md)
            (cbd_weighted_kernel k nuz omega alpha beta xc md (spectrum_flat
            k md f))) v x)`,
  STFOP_SETUP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "bbf" (MP_TAC o SPECL [`alpha:real`; `beta:real`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; `spectrum_flat (k:A ring) md f`; `bd:real`]
   STFOP_KW_L2_PROD) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [stfop_wm; stfop_wm; stfop_kwf; stfop_fn "v"; stfop_fn "u"]
    INTEGRAL_OPERATOR_ADJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stfop_pt "y") THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[integral_operator] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stfop_pt "x") THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(x:stfop_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    (y:stfop_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL [STFOP_SUBSET_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_weighted_kernel] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz; stfop_omega;
    stfop_xc; `md:real`; stfop_fn "f"; stfop_pt "x"; stfop_pt "y"]
   GPS_KERNEL_FLAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CX; CNJ_CNJ]);;

(* ========================================================================= *)
(* The spectral statements for S = R(flat f) R(f): derived from the four     *)
(* operator statements above, the continuous members                         *)
(* (FLT/cbd_gps_domain.ml) and the general statements of the first           *)
(* section.                                                                  *)
(* ========================================================================= *)

(* A statement of the files on Hilbert spaces at the type of GL2 of the      *)
(* adeles.                                                                   *)

let stfop_gta th = INST_TYPE [`:stfop_ad^2^2`,`:A`] th;;

let stfop_cxi = `cbd_cont_members (k:A ring) s0 xc`;;
let stfop_kw =
 `cbd_weighted_kernel (k:A ring) nuz omega alpha beta xc md f`;;

(* The hypotheses of the kernel theorems at the data: the weighted           *)
(* measure, the four clauses of STF_OPERATOR_KERNEL, the two of              *)
(* STF_OPERATOR_CONT_MEMBER, the subspace of the continuous members.         *)

let (STFOP_COMMON_TAC:tactic) =
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
    SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
                 stfop_omega; stfop_xc; `md:real`; `a:A`; stfop_fn "f"]
    STF_OPERATOR_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_nuz;
                 stfop_omega; stfop_xc; `md:real`; `a:A`; stfop_fn "f"]
    STF_OPERATOR_CONT_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_xc;
                 `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
    SIMP_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `is_slab_fundamental_domain (k:A ring) alpha beta s0`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
    SIMP_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* STF_ROWS: the conjugates of the rows of the kernel of R(f) lie in the     *)
(* closed span of an orthonormal family of continuous members that spans the *)
(* eigenvectors of S for the eigenvalues other than 0.                       *)
(* ------------------------------------------------------------------------- *)

let STF_ROWS = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)) bas.
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ (?(m:num) fj. (!j. j
        < m ==> is_factorizable_test_fn k (fj j)) /\ f = (\x. vsum {j | j <
        m} (\j. fj j x))) /\ cbd_annihilated_by k a f /\
    bas SUBSET (cbd_cont_members k s0 xc) /\ ips_orthonormal (\u v.
        measure_integral (weighted_measure k s0 md) (\x. cnj(u x) * v x)) bas
        /\
    (!lam. ~(lam = Cx(&0))
           ==> ips_eigenspace (cbd_cont_members k s0 xc) (\u.
               (integral_operator (weighted_measure k s0 md)
               (cbd_weighted_kernel k nuz omega alpha beta xc md
               (spectrum_flat k md f))) ((integral_operator (weighted_measure
               k s0 md) (cbd_weighted_kernel k nuz omega alpha beta xc md f))
               u)) lam SUBSET
               ips_span bas)
    ==> !x. (\y. cnj((cbd_weighted_kernel k nuz omega alpha beta xc md f)
        (x,y))) IN
            ips_closure (measure_lp (weighted_measure k s0 md) (&2)) (\u v.
                measure_integral (weighted_measure k s0 md) (\x. cnj(u x) * v
                x)) (ips_span bas)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFOP_COMMON_TAC THEN
  MP_TAC(ISPECL
   [stfop_wm; stfop_kwf; stfop_kw; stfop_cxi;
    `bas:(stfop_ad^2^2->complex)->bool`]
   INTEGRAL_OPERATOR_ROWS_IN_EIGENSPAN) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GPSD_CXI_DEFINITE_AE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_xc;
      `md:real`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_OPERATOR_ADJOINT THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* STF_SPECTRAL: with the pairing of L2 of the weighted measure the          *)
(* continuous members are a definite inner product space on which S is       *)
(* symmetric and compact; its eigenspaces for the eigenvalues other than 0   *)
(* are finite dimensional; a square integrable function that is orthogonal   *)
(* to all of them is killed by R(f), as a function.                          *)
(* ------------------------------------------------------------------------- *)

let stfop_l2w =
 `measure_lp (weighted_measure (k:A ring) s0 md) (&2)
  :(stfop_ad^2^2->complex)->bool`;;
let stfop_iplw =
 `\(u:stfop_ad^2^2->complex) (v:stfop_ad^2^2->complex).
     measure_integral (weighted_measure (k:A ring) s0 md)
       (\x. cnj(u x) * v x)`;;
let stfop_opf =
 `integral_operator (weighted_measure (k:A ring) s0 md)
    (cbd_weighted_kernel k nuz omega alpha beta xc md f)`;;
let stfop_opflat =
 `integral_operator (weighted_measure (k:A ring) s0 md)
    (cbd_weighted_kernel k nuz omega alpha beta xc md
       (spectrum_flat k md f))`;;

let STF_SPECTRAL = prove
 (`!(k:A ring) alpha beta s0 nuz omega xc md a
     (f:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex)).
    number_field k /\ cbd_measure_data k alpha beta s0 nuz omega /\
        hecke_character k xc /\ has_modulus k xc md /\
    &0 < (cbd_central_volume k nuz omega alpha beta) /\ (?(m:num) fj. (!j. j
        < m ==> is_factorizable_test_fn k (fj j)) /\ f = (\x. vsum {j | j <
        m} (\j. fj j x))) /\ cbd_annihilated_by k a f
    ==> ips_space (cbd_cont_members k s0 xc) (\u v. measure_integral
        (weighted_measure k s0 md) (\x. cnj(u x) * v x)) /\
        ips_symmetric (cbd_cont_members k s0 xc) (\u v. measure_integral
            (weighted_measure k s0 md) (\x. cnj(u x) * v x)) (\u.
            (integral_operator (weighted_measure k s0 md)
            (cbd_weighted_kernel k nuz omega alpha beta xc md (spectrum_flat
            k md f))) ((integral_operator (weighted_measure k s0 md)
            (cbd_weighted_kernel k nuz omega alpha beta xc md f)) u)) /\
        ips_compact_op (cbd_cont_members k s0 xc) (\u v. measure_integral
            (weighted_measure k s0 md) (\x. cnj(u x) * v x)) (\u.
            (integral_operator (weighted_measure k s0 md)
            (cbd_weighted_kernel k nuz omega alpha beta xc md (spectrum_flat
            k md f))) ((integral_operator (weighted_measure k s0 md)
            (cbd_weighted_kernel k nuz omega alpha beta xc md f)) u)) /\
        (!lam. ~(lam = Cx(&0))
               ==> ips_finite_dimensional
                     (ips_eigenspace (cbd_cont_members k s0 xc) (\u.
                         (integral_operator (weighted_measure k s0 md)
                         (cbd_weighted_kernel k nuz omega alpha beta xc md
                         (spectrum_flat k md f))) ((integral_operator
                         (weighted_measure k s0 md) (cbd_weighted_kernel k
                         nuz omega alpha beta xc md f)) u)) lam)) /\
        (!w. w IN measure_lp (weighted_measure k s0 md) (&2) /\
             (!lam e. ~(lam = Cx(&0)) /\
                      e IN ips_eigenspace (cbd_cont_members k s0 xc) (\u.
                          (integral_operator (weighted_measure k s0 md)
                          (cbd_weighted_kernel k nuz omega alpha beta xc md
                          (spectrum_flat k md f))) ((integral_operator
                          (weighted_measure k s0 md) (cbd_weighted_kernel k
                          nuz omega alpha beta xc md f)) u)) lam
                      ==> measure_integral (weighted_measure k s0 md) (\x.
                          cnj(e x) * w x) = Cx(&0))
             ==> (integral_operator (weighted_measure k s0 md)
                 (cbd_weighted_kernel k nuz omega alpha beta xc md f)) w =
                 (\x. Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFOP_COMMON_TAC THEN
  SUBGOAL_THEN
   `!u. u IN cbd_cont_members (k:A ring) s0 xc /\
        measure_ae (weighted_measure k s0 md) (\x. u x = Cx(&0))
        ==> u = (\x. Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GPSD_CXI_DEFINITE_AE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_xc;
      `md:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ips_space (cbd_cont_members (k:A ring) s0 xc)
      (\u v. measure_integral (weighted_measure k s0 md)
               (\x. cnj(u x) * v x))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(stfop_gta MEASURE_LP_2_IPS_SPACE_SUBSPACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [stfop_wm; stfop_kwf; stfop_kw; stfop_cxi]
    INTEGRAL_OPERATOR_COMPOSITE_COMPACT_ON_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!u w. u IN measure_lp (weighted_measure (k:A ring) s0 md) (&2) /\
          w IN measure_lp (weighted_measure k s0 md) (&2)
          ==> measure_integral (weighted_measure k s0 md)
                (\x. cnj(integral_operator (weighted_measure k s0 md)
                           (cbd_weighted_kernel k nuz omega alpha beta xc md
                              f)
                           u x) * w x) =
              measure_integral (weighted_measure k s0 md)
                (\x. cnj(u x) *
                     integral_operator (weighted_measure k s0 md)
                       (cbd_weighted_kernel k nuz omega alpha beta xc md
                          (spectrum_flat k md f)) w x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_OPERATOR_ADJOINT THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ips_symmetric] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_compact_op]) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [stfop_fn "x"; stfop_fn "y"] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [stfop_l2w; stfop_iplw; stfop_cxi; stfop_opflat;
                     stfop_opf]
        IPS_ADJOINT_COMPOSITE_SYM) THEN
      REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[stfop_gta MEASURE_LP_2_IPS_SEMI_SPACE]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [stfop_fn "x"; stfop_fn "y"]) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC];
    X_GEN_TAC `lam:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC(stfop_gta IPS_COMPACT_OP_EIGENSPACE_FINITE_DIMENSIONAL) THEN
    EXISTS_TAC stfop_iplw THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(stfop_gta IPS_SPACE_IMP_SEMI_SPACE) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC (stfop_fn "x") THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:stfop_ad^2^2->complex) = (\a. Cx(&0))`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `ips_space (cbd_cont_members (k:A ring) s0 xc)
            (\u v. measure_integral (weighted_measure k s0 md)
                     (\x. cnj(u x) * v x))` THEN
        REWRITE_TAC[ips_space] THEN
        DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ips_compact_op]) THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ips_linear] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`Cx(&0)`; `(\a. Cx(&0)):stfop_ad^2^2->complex`] o
        CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]];
    X_GEN_TAC (stfop_fn "w") THEN STRIP_TAC THEN
    MATCH_MP_TAC(stfop_gta INTEGRAL_OPERATOR_KERNEL_NULL) THEN
    MAP_EVERY EXISTS_TAC [stfop_kwf; stfop_cxi] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The two class space statements, in the pairing                            *)
(*   PAIR(v,w) = integral over s0 of v x * cnj(w x) * |det x|^(-md).         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_ADJOINT: on class spaces conv_op of a test function is adjoint  *)
(* to conv_op of its flat, for EVERY test function. This is the theorem      *)
(* ADJOINT_RIGHT_CONV_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION of the tree      *)
(* (FLT/spectralcuspadj.ml) at continuous members (GPS_CLASS_MEMBER);        *)
(* the compact support of the test function is put into its closure form.    *)
(* ------------------------------------------------------------------------- *)

let STF_CLASS_ADJOINT = prove
 (`!(k:A ring) alpha beta s0 xc md lev s s1 tb tb' f v w.
      number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
      hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
      cbd_test_fn k (cbd_ktypes k) lev s1 f /\
      v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb /\
      w IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb'
      ==> measure_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
          (adele_ring k) (adele_topology k)) m) s0)
            (\x. conv_op k f v x * cnj(w x) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                     --md)) =
          measure_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) s0)
            (\x. v x * cnj(conv_op k (spectrum_flat k md f) w x) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                     --md))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `cpt:stfop_ad^2^2->bool` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP GPS_CLASS_MEMBER)) THEN
  REWRITE_TAC[GPSD_CONT_MEMBERS] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              GEN_REWRITE_RULE I [is_slab_fundamental_domain]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [hecke_character]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_xc; `md:real`;
    stfop_fn "v"; stfop_fn "w"; stfop_fn "f"]
   ADJOINT_RIGHT_CONV_WEIGHTED_PAIRING_OF_IS_LS_XI_FUNCTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CLOSED_COMPACT_IN THEN
    EXISTS_TAC `cpt:stfop_ad^2^2->bool` THEN
    ASM_REWRITE_TAC[CLOSED_IN_CLOSURE_OF] THEN
    MATCH_MP_TAC CLOSURE_OF_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC (stfop_pt "x") THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_ACCEPT_TAC;
      MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAUSDORFF_SPACE_GENERAL_LINEAR_ADELE_TOPOLOGY THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_POSITIVE: the pairing is positive definite on a class space,    *)
(* for every exponent md: the members are continuous members, which are a    *)
(* definite inner product space for the pairing of L2 of the weighted        *)
(* measure (GPS_CONT_MEMBERS_IPS_SPACE), and that pairing of v with itself   *)
(* is PAIR(v,v) (GPS_WEIGHTED_INTEGRAL).                                     *)
(* ------------------------------------------------------------------------- *)

let STF_CLASS_POSITIVE = prove
 (`!(k:A ring) alpha beta s0 xc md lev s tb v.
      number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
      hecke_character k xc /\
      v IN cbd_class_space k s0 xc lev s (cbd_ktypes k) tb
      ==> real(measure_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring k)) (general_linear_topology
          (adele_ring k) (adele_topology k)) m) s0)
            (\x. v x * cnj(v x) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                     --md))) /\
          &0 <= Re(measure_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) s0)
            (\x. v x * cnj(v x) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                     --md))) /\
          (measure_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring k)) (general_linear_topology
              (adele_ring k) (adele_topology k)) m) s0)
            (\x. v x * cnj(v x) *
                 Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow
                     --md)) = Cx(&0)
           ==> v = (\g. Cx(&0)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GPS_CLASS_MEMBER) THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; stfop_xc;
                 `md:real`] GPS_CONT_MEMBERS_IPS_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ips_space] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC (stfop_fn "v") (last(CONJUNCTS th))) THEN
    MP_TAC(SPEC (stfop_fn "v") (el 6 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `measure_integral (weighted_measure (k:A ring) s0 md)
      (\a. cnj((v:stfop_ad^2^2->complex) a) * v a) =
    measure_integral
      (restrict_measure
        (@m. haar_measure (general_linear_group(adele_ring k))
               (general_linear_topology (adele_ring k) (adele_topology k)) m)
        s0)
      (\x. v x * cnj(v x) *
           Cx(idele_norm k (ring_matrix_det (adele_ring k) x) rpow --md))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; stfop_s0; `md:real`;
      `\a:stfop_ad^2^2. cnj((v:stfop_ad^2^2->complex) a) * v a`]
     GPS_WEIGHTED_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface, the flag and the type abbreviation.                *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "stfop_ad";;
the_interface := cbd_stf_operator_saved_interface;;
type_invention_error := cbd_stf_operator_saved_tie;;
