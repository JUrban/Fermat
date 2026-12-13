(* ========================================================================= *)
(* The twisted simple trace formula in class form, second file (the          *)
(* Langlands-Tunnell theorem: cyclic base change for GL2 by a cuspidal       *)
(* simple trace formula).                                                    *)
(* The statements on the transport by the Galois generator that the          *)
(* derivations of FLT/cbd_stf_twisted_spectral.ml use.                       *)
(*                                                                           *)
(* Setting: l over k a cyclic extension of number fields of prime degree,    *)
(* sg a generator of its Galois group, tau its inverse; G = GL2 of the       *)
(* adeles of l; sigma_adelic_act l sg the action of sg on G; the transport   *)
(* of a function v on G by an automorphism a is v o (sigma_adelic_act l a)   *)
(* on G and 0 elsewhere; s0 a slab fundamental domain for GL2(l) in G.       *)
(*                                                                           *)
(* STF_SIGMA_CONT_MEMBER   the transport by sg of a continuous member (a     *)
(*    continuous automorphic function with central character xc, square      *)
(*    integrable on s0, 0 off G) is a continuous member, and the transport   *)
(*    keeps the pairing of L2 of the weighted measure. Invariance and the    *)
(*    central character: the action is multiplicative, maps GL2(l) to itself *)
(*    and scalar matrices to scalar matrices (STF_SIGMA_ACTION), and xc is   *)
(*    invariant. Square integrability and the pairing: the action preserves  *)
(*    the Haar measure (STFTW_SIGMA_GL2_PUSHFORWARD), so it carries the Haar *)
(*    measure on s0 to the Haar measure on the image of s0, which is again a *)
(*    slab fundamental domain (STFTW_SIGMA_DOMAIN_GL2); square integrability *)
(*    does not depend on the domain (GPS_L2_DOMAIN), and the integral of an  *)
(*    invariant function is the same on two fundamental domains.             *)
(* STF_TWISTED_OPERATOR    on the continuous members the integral operator   *)
(*    of the twisted kernel (the weighted kernel of R(ph) with sg applied to *)
(*    the second variable) is R(ph) after the transport by tau: the rows of  *)
(*    the kernel are continuous members (GPS_KERNEL_ROW), so the value at x  *)
(*    is a pairing with the transport of a row, and the transport keeps the  *)
(*    pairing; then STF_OPERATOR_CONV_OP.                                    *)
(* STF_ABOVE_TEST_FN       a test function above (a finite sum of pure       *)
(*    tensors with semi-local factors at the primes of k of a finite set) of *)
(*    a level of l is a test function of l: LS_ABOVE, after the bad set of   *)
(*    the level and the set of the test function have been enlarged to       *)
(*    comparable ones (a level stays a level when its bad set grows; a       *)
(*    semi-local factorization extends to a larger set by indicators of the  *)
(*    semi-local integral sets).                                             *)
(* STF_SIGMA_HECKE         the transport by sg of a coset system of the      *)
(*    Hecke generator at a prime pr, for a level that sg keeps and with the  *)
(*    image of pr outside its bad set, is a coset system of the Hecke        *)
(*    generator at the image prime, which has the same norm: sg is an        *)
(*    automorphism of G that maps the level onto itself, and it maps the     *)
(*    generator at pr to the generator at the image prime times an integral  *)
(*    unit there (SIGMA_ADELIC_ACT_LOCAL_EMBED_RANGE_AND_HECKE_GEN_OF_AS_    *)
(*    IDEAL_EQ_SMUL), which lies in the level.                               *)
(*                                                                           *)
(* The first section holds general lemmas. The names STFTM_... are the       *)
(* auxiliary lemmas of this file. GPS_KERNEL_ROW is a theorem of             *)
(* FLT/cbd_gps_decay.ml, STF_OPERATOR_CONV_OP one of                         *)
(* FLT/cbd_stf_operator.ml. The file uses LS_ABOVE                           *)
(* (FLT/cbd_split_above.ml). Numeral priorities are pinned for the text and  *)
(* the interface is restored at the end; type_invention_error is on for the  *)
(* text.                                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 21 theorems of this file are kept.  *)

let cbd_stf_twisted_member_saved_tie = !type_invention_error;;
(* The needs lines of FLT/cbd_stf_twisted.ml in its order (the first 18      *)
(* are those of FLT/cbd_defs.ml that come before its Fourier file, with      *)
(* FLT/adele_glhaar.ml, which must be loaded before that file), then         *)
(* that file itself and the files whose theorems are used.                   *)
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
needs "FLT/twistedcutshift.ml";;
type_invention_error := false;;
needs "FLT/oddvanishingnorm.ml";;
type_invention_error := false;;
needs "FLT/orbscalar.ml";;
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_twisted.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* GPS_KERNEL_ROW.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_gps_decay.ml";;
(* STF_OPERATOR_CONV_OP.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
(* LS_ABOVE.                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_split_above.ml";;
type_invention_error := true;;

let cbd_stf_twisted_member_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Types of the adeles of l:B ring and of the 2 x 2 matrices over them, of   *)
(* the finite adeles of its ring of integers and of the matrices over them   *)
(* (parsing only; removed at the end of the file).                           *)

new_type_abbrev("stftm_ad",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;
new_type_abbrev("stftm_gl",
 `:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`);;
new_type_abbrev("stftm_fa",
 `:(B->bool)->(num->B->bool)#(num->B->bool)->bool`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Membership in L^p of a pushforward measure.                               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_LP_PUSHFORWARD = prove
 (`!(f:A->B) u (m:A measure_space) p (h:B->real^N).
        (!x. x IN measure_carrier m ==> f x IN u)
        ==> (h IN measure_lp (pushforward_measure f u m) p <=>
             (h o f) IN measure_lp m p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[measure_lp; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_PUSHFORWARD;
               MEASURE_REAL_INTEGRAL_PUSHFORWARD] THEN
  REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Two fundamental domains of a countable subgroup gam for a left invariant  *)
(* measure restricted to a measurable gam-invariant set en give the same     *)
(* integral of a gam-invariant complex function (the general lemma           *)
(* FUNDAMENTAL_DOMAIN_INTEGRAL_INVARIANT_EQ of the tree at the restricted    *)
(* measure; the complex twin of FUNDAMENTAL_DOMAIN_RESTRICT_REAL_INTEGRAL_EQ *)
(* of FLT/cbd_gps_domain.ml, with the same proof).                           *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_RESTRICT_INTEGRAL_EQ = prove
 (`!(G:A group) (m:A measure_space) (gam:A->bool) (en:A->bool)
    (s:A->bool) (t:A->bool) (f:A->complex).
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        en IN measure_sets m /\
        (!z x. z IN gam /\ x IN en ==> group_mul G z x IN en) /\
        fundamental_domain gam (group_mul G) (restrict_measure m en) s /\
        fundamental_domain gam (group_mul G) (restrict_measure m en) t /\
        measure_measurable m f /\
        (!z x. z IN gam /\ x IN group_carrier G ==> f(group_mul G z x) = f x)
        ==> (measure_integrable (restrict_measure m s) f <=>
             measure_integrable (restrict_measure m t) f) /\
            measure_integral (restrict_measure m s) f =
            measure_integral (restrict_measure m t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier(G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier G
        ==> pushforward_measure (group_mul G a) (group_carrier G) m =
            (m:A measure_space)`
  ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `gam SUBSET group_carrier(G:A group) /\
    (!z. z IN gam ==> group_inv G z IN gam)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN gam ==> (z:A) IN group_carrier G) /\
    (!x. x IN en ==> (x:A) IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`m:A measure_space`; `en:A->bool`]
      MEASURE_SETS_SUBSET_CARRIER) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (subgroup_generated G gam) (en:A->bool) (group_mul G)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_action] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN ASM_SIMP_TAC[GROUP_MUL_LID] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN gam
        ==> pushforward_measure (group_mul G z) en (restrict_measure m en) =
            restrict_measure m (en:A->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`;
                   `group_mul G (z:A)`; `en:A->bool`]
      PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `x = group_mul G (group_inv G z) (group_mul G z (x:A))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                   GROUP_INV];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s IN measure_sets m /\ (s:A->bool) SUBSET en /\
    t IN measure_sets m /\ (t:A->bool) SUBSET en`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                     (restrict_measure m en) (s:A->bool)`) THEN
    MP_TAC(ASSUME `fundamental_domain gam (group_mul G)
                     (restrict_measure m en) (t:A->bool)`) THEN
    REWRITE_TAC[fundamental_domain] THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (gam:A->bool)`; `group_mul(G:A group)`;
                 `restrict_measure m (en:A->bool)`; `s:A->bool`; `t:A->bool`;
                 `f:A->complex`]
    FUNDAMENTAL_DOMAIN_INTEGRAL_INVARIANT_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; RESTRICT_MEASURE;
               MEASURE_MEASURABLE_RESTRICT_MEASURE;
               RESTRICT_MEASURE_RESTRICT_MEASURE_SUBSET] THEN
  (ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] ORELSE
   ALL_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* STF_SIGMA_CONT_MEMBER: the transport of a continuous member by the        *)
(* generator.                                                                *)
(* ========================================================================= *)

(* Terms shared by the proofs: the Haar measure of GL2 of the adeles of l    *)
(* chosen by conv_op, its restriction to s0, the action of sg and the image  *)
(* of s0, the global points, the slab.                                       *)

let stftm_haar =
 `(@m. haar_measure (general_linear_group(adele_ring (l:B ring)))
         (general_linear_topology (adele_ring l) (adele_topology l)) m)
  :(stftm_gl)measure_space`;;
let stftm_s0 = `s0:stftm_gl->bool`;;
let stftm_sa = `sigma_adelic_act (l:B ring) sg`;;
let stftm_img = `IMAGE (sigma_adelic_act (l:B ring) sg) (s0:stftm_gl->bool)`;;
let stftm_restrict (s:term) =
  mk_comb(mk_comb(`restrict_measure:(stftm_gl)measure_space->
                     (stftm_gl->bool)->(stftm_gl)measure_space`,
                  stftm_haar),s);;
let stftm_m0 = stftm_restrict stftm_s0;;
let stftm_gam =
 `IMAGE (ring_matrix_map (adele_map (l:B ring)))
        (group_carrier(general_linear_group l:(B^2^2)group))`;;
let stftm_slab = `det_norm_slab (l:B ring) alpha beta`;;

(* ------------------------------------------------------------------------- *)
(* The facts of STF_SIGMA_ACTION in the form used below: for the points of   *)
(* GL2, for products, for scalar matrices.                                   *)
(* ------------------------------------------------------------------------- *)

let STFTM_ACTION = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> (!x:stftm_gl.
                x IN group_carrier(general_linear_group(adele_ring l))
                ==> sigma_adelic_act l sg x IN
                    group_carrier(general_linear_group(adele_ring l)) /\
                    sigma_adelic_act l (group_inv (galois_group (k,l) h) sg)
                      x IN
                    group_carrier(general_linear_group(adele_ring l)) /\
                    sigma_adelic_act l (group_inv (galois_group (k,l) h) sg)
                      (sigma_adelic_act l sg x) = x /\
                    sigma_adelic_act l sg
                      (sigma_adelic_act l
                         (group_inv (galois_group (k,l) h) sg) x) = x /\
                    idele_norm l (ring_matrix_det (adele_ring l)
                                    (sigma_adelic_act l sg x)) =
                    idele_norm l (ring_matrix_det (adele_ring l) x)) /\
            (!(x:stftm_gl) y.
                x IN group_carrier(general_linear_group(adele_ring l)) /\
                y IN group_carrier(general_linear_group(adele_ring l))
                ==> sigma_adelic_act l sg
                      (ring_matrix_mul (adele_ring l) x y) =
                    ring_matrix_mul (adele_ring l)
                      (sigma_adelic_act l sg x) (sigma_adelic_act l sg y)) /\
            (!z. ring_unit (adele_ring l) z
                 ==> sigma_adelic_act l sg
                       (ring_matrix_scalar (adele_ring l) z) =
                     ring_matrix_scalar (adele_ring l)
                       (adele_transport (l,l) sg z) /\
                     ring_unit (adele_ring l) (adele_transport (l,l) sg z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:stftm_gl` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `x:stftm_gl`; `x:stftm_gl`;
                   `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:stftm_gl`; `y:stftm_gl`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `x:stftm_gl`; `y:stftm_gl`;
                   `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; SIMP_TAC[]];
    X_GEN_TAC `z:stftm_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `group_id(general_linear_group(adele_ring (l:B ring))):
                    stftm_gl`;
                   `group_id(general_linear_group(adele_ring (l:B ring))):
                    stftm_gl`;
                   `z:stftm_ad`] STF_SIGMA_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_ID]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The transport of a function that is invariant under GL2(l) on the left    *)
(* and has the central character xc is such a function: the action is        *)
(* multiplicative, maps the global points to global points and the scalar    *)
(* matrix of z to that of the transport of z, and xc is invariant.           *)
(* ------------------------------------------------------------------------- *)

let STFTM_CUT_LSXI = prove
 (`!(k:A ring) (l:B ring) h sg xc (v:stftm_gl->complex).
        cbd_cyclic_extension (k,l) h sg /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        is_ls_xi_function l {z | ring_unit (adele_ring l) z} xc v
        ==> is_ls_xi_function l {z | ring_unit (adele_ring l) z} xc
              (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                   then v(sigma_adelic_act l sg x) else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "xi") MP_TAC)) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP STFTM_ACTION th) in
    LABEL_TAC "a" (el 0 ths) THEN LABEL_TAC "m" (el 1 ths) THEN
    LABEL_TAC "z" (el 2 ths)) THEN
  REWRITE_TAC[is_ls_xi_function; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "cen")) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`q:B^2^2`; `gx:stftm_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map (l:B ring)) (q:B^2^2) IN
      group_carrier(general_linear_group(adele_ring l))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GLOBAL_POINTS_IN_GL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (l:B ring))
        (ring_matrix_map (adele_map l) (q:B^2^2)) (gx:stftm_gl) IN
      group_carrier(general_linear_group(adele_ring l))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "m" (MP_TAC o SPECL
     [`ring_matrix_map (adele_map (l:B ring)) (q:B^2^2)`;
      `gx:stftm_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `ring_matrix_map (adele_map (l:B ring)) (q:B^2^2)`]
      STFTW_SIGMA_GLOBAL_POINTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
        SIMP_TAC[];
        MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
      REWRITE_TAC[IN_IMAGE]] THEN
    DISCH_THEN(X_CHOOSE_THEN `q':B^2^2`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "a" (MP_TAC o SPEC `gx:stftm_gl`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`z:stftm_ad`; `gx:stftm_gl`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ring_matrix_scalar (adele_ring (l:B ring)) (z:stftm_ad):stftm_gl) IN
      group_carrier(general_linear_group(adele_ring l))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (l:B ring))
        (ring_matrix_scalar (adele_ring l) (z:stftm_ad)) (gx:stftm_gl) IN
      group_carrier(general_linear_group(adele_ring l))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GPSD_GL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "m" (MP_TAC o SPECL
     [`ring_matrix_scalar (adele_ring (l:B ring)) (z:stftm_ad):stftm_gl`;
      `gx:stftm_gl`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "z" (MP_TAC o SPEC `z:stftm_ad`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    USE_THEN "a" (MP_TAC o SPEC `gx:stftm_gl`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    USE_THEN "cen" (MP_TAC o SPECL
     [`adele_transport (l:B ring,l) sg (z:stftm_ad)`;
      `sigma_adelic_act (l:B ring) sg (gx:stftm_gl)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "xi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The transport of a continuous function is continuous: the action is a     *)
(* homeomorphism of GL2 (STFTW_SIGMA_GL2_PUSHFORWARD).                       *)
(* ------------------------------------------------------------------------- *)

let STFTM_CUT_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) h sg (v:stftm_gl->complex).
        cbd_cyclic_extension (k,l) h sg /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) v
        ==> continuous_map
             (general_linear_topology (adele_ring l) (adele_topology l),
              euclidean)
             (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                  then v(sigma_adelic_act l sg x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `(v:stftm_gl->complex) o sigma_adelic_act (l:B ring) sg` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; o_THM] THEN SIMP_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
      :(stftm_gl)topology` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
    FIRST_ASSUM(fun th ->
      ACCEPT_TAC(CONJUNCT1(CONJUNCT2
        (MATCH_MP STFTW_SIGMA_GL2_PUSHFORWARD th))))]);;

(* ------------------------------------------------------------------------- *)
(* The change of variables on a slab domain. The action of sg preserves the  *)
(* Haar measure of GL2 (STFTW_SIGMA_GL2_PUSHFORWARD) and the preimage of the *)
(* image of s0 is s0, so the action carries the Haar measure restricted to   *)
(* s0 to the Haar measure restricted to the image of s0                      *)
(* (PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE).                                  *)
(* ------------------------------------------------------------------------- *)

let STFTM_SIGMA_RESTRICT_PUSHFORWARD = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta (s0:stftm_gl->bool).
        cbd_cyclic_extension (k,l) h sg /\
        is_slab_fundamental_domain l alpha beta s0
        ==> pushforward_measure (sigma_adelic_act l sg)
              (IMAGE (sigma_adelic_act l sg) s0)
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m)
                s0) =
            restrict_measure
              (@m. haar_measure (general_linear_group(adele_ring l))
                     (general_linear_topology (adele_ring l)
                                              (adele_topology l)) m)
              (IMAGE (sigma_adelic_act l sg) s0) /\
            measure_carrier
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m)
                s0) = s0 /\
            (!x. x IN s0
                 ==> x IN group_carrier(general_linear_group(adele_ring l)))`,
  let x = `x:stftm_gl` and w = `w:stftm_gl` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sl")) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(fun th ->
    LABEL_TAC "a" (CONJUNCT1(MATCH_MP STFTM_ACTION th)) THEN
    LABEL_TAC "p0"
     (CONJUNCT2(CONJUNCT2(MATCH_MP STFTW_SIGMA_GL2_PUSHFORWARD th)))) THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_s0; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "c0" (el 1 ths) THEN
      LABEL_TAC "g0" (GEN_REWRITE_RULE I [SUBSET] (el 2 ths)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftm_s0] STFTW_SIGMA_DOMAIN_GL2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_img; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "m1" o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `{x:stftm_gl | x IN group_carrier(general_linear_group(adele_ring l)) /\
                  sigma_adelic_act (l:B ring) sg x IN
                  IMAGE (sigma_adelic_act l sg) s0} = s0`
  (LABEL_TAC "pre") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC x THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN w (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      USE_THEN "g0" (MP_TAC o SPEC w) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      USE_THEN "a" (fun th -> MP_TAC(SPEC x th) THEN MP_TAC(SPEC w th)) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS)] THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(MP_TAC o el 2 o CONJUNCTS)] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "g0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC x THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [stftm_haar; stftm_haar; stftm_sa; stftm_img]
    PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT2(MATCH_MP STFTW_HAAR_GL2 th)]) THEN
  USE_THEN "pre" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC x THEN DISCH_TAC THEN
      USE_THEN "a" (MP_TAC o SPEC x) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "p0" ACCEPT_TAC;
      USE_THEN "m1" ACCEPT_TAC];
    DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "c0" ACCEPT_TAC;
    USE_THEN "g0" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The transport of a function that is square integrable on s0 is square     *)
(* integrable on s0, for a continuous function with the invariance under     *)
(* GL2(l) and a central character: it is square integrable on the image of   *)
(* s0, a slab domain again (GPS_L2_DOMAIN).                                  *)
(* ------------------------------------------------------------------------- *)

let STFTM_CUT_L2 = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta (s0:stftm_gl->bool) xc v.
        cbd_cyclic_extension (k,l) h sg /\
        is_slab_fundamental_domain l alpha beta s0 /\
        hecke_character l xc /\
        is_ls_xi_function l {z | ring_unit (adele_ring l) z} xc v /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) v /\
        v IN measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m)
                s0) (&2)
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l sg x) else Cx(&0)) IN
            measure_lp
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m)
                s0) (&2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "sl" (el 1 ths) THEN
    ASSUME_TAC(el 2 ths) THEN ASSUME_TAC(el 3 ths) THEN
    ASSUME_TAC(el 4 ths) THEN LABEL_TAC "l2" (el 5 ths)) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftm_s0] STFTM_SIGMA_RESTRICT_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "pf" (el 0 ths) THEN LABEL_TAC "c0" (el 1 ths) THEN
      LABEL_TAC "g0" (el 2 ths))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftm_s0] STFTW_SIGMA_DOMAIN_GL2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "sl1")] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_s0;
                 `alpha:real`; `beta:real`; stftm_img;
                 `xc:stftm_ad->complex`; `v:stftm_gl->complex`]
    GPS_L2_DOMAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "l2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pf" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL [stftm_sa; stftm_img; stftm_m0; `&2`; `v:stftm_gl->complex`]
    MEASURE_LP_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC MEASURE_LP_EQ_ON THEN
  EXISTS_TAC `(v:stftm_gl->complex) o sigma_adelic_act (l:B ring) sg` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "c0" (fun th -> REWRITE_TAC[th; o_THM]) THEN
  X_GEN_TAC `x:stftm_gl` THEN DISCH_TAC THEN
  USE_THEN "g0" (MP_TAC o SPEC `x:stftm_gl`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral over s0 of a continuous function that is invariant under     *)
(* GL2(l) on the left does not change when the function is composed with the *)
(* action of sg: by the change of variables it is the integral over the      *)
(* image of s0, and s0 and its image are fundamental domains in the slab.    *)
(* ------------------------------------------------------------------------- *)

let STFTM_SIGMA_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta (s0:stftm_gl->bool)
    (f:stftm_gl->complex).
        cbd_cyclic_extension (k,l) h sg /\
        is_slab_fundamental_domain l alpha beta s0 /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) f /\
        (!q x. q IN group_carrier(general_linear_group l) /\
               x IN group_carrier(general_linear_group(adele_ring l))
               ==> f(ring_matrix_mul (adele_ring l)
                       (ring_matrix_map (adele_map l) q) x) = f x)
        ==> (measure_integrable
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m)
                s0)
              (\x. f(sigma_adelic_act l sg x)) <=>
             measure_integrable
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m)
                s0) f) /\
            measure_integral
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m)
                s0)
              (\x. f(sigma_adelic_act l sg x)) =
            measure_integral
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m)
                s0) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "sl" (el 1 ths) THEN
    LABEL_TAC "cont" (el 2 ths) THEN LABEL_TAC "inv" (el 3 ths)) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftm_s0] STFTM_SIGMA_RESTRICT_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "pf" (el 0 ths) THEN LABEL_TAC "c0" (el 1 ths))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftm_s0] STFTW_SIGMA_DOMAIN_GL2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "sl1")] THEN
  MP_TAC(ISPECL [stftm_sa; stftm_img; stftm_m0; `f:stftm_gl->complex`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "pf" (fun th -> REWRITE_TAC[th; o_DEF]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_RESTRICT_INTEGRAL_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(adele_ring (l:B ring)):(stftm_gl)group`;
    stftm_gam; stftm_slab] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_img]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl1" ACCEPT_TAC];
    DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS)] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_s0]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GPSD_SLAB_INVARIANT THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `f:stftm_gl->complex`]
      GPSD_CONTINUOUS_MEASURABLE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "cont" ACCEPT_TAC];
      SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`z:stftm_gl`; `x:stftm_gl`] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `q:B^2^2` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
     ASSUME_TAC) THEN
    REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The transport of a continuous member is a continuous member (first clause *)
(* of STF_SIGMA_CONT_MEMBER): the four conditions of GPSD_CONT_MEMBERS.      *)
(* ------------------------------------------------------------------------- *)

let STFTM_CUT_CONT_MEMBER = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta (s0:stftm_gl->bool) xc v.
        cbd_cyclic_extension (k,l) h sg /\
        is_slab_fundamental_domain l alpha beta s0 /\
        hecke_character l xc /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        v IN cbd_cont_members l s0 xc
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l sg x) else Cx(&0)) IN
            cbd_cont_members l s0 xc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GPSD_CONT_MEMBERS] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC STFTM_CUT_LSXI THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC STFTM_CUT_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC STFTM_CUT_L2 THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `alpha:real`; `beta:real`;
      `xc:stftm_ad->complex`] THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The transport keeps the pairing of L2 of the weighted measure (second     *)
(* clause of STF_SIGMA_CONT_MEMBER; any exponent md): the integrand weight * *)
(* cnj u * v is continuous and invariant under GL2(l), the weight is         *)
(* invariant under the action, and STFTM_SIGMA_INTEGRAL applies.             *)
(* ------------------------------------------------------------------------- *)

let STFTM_CUT_PAIRING = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta (s0:stftm_gl->bool) xc md u v.
        cbd_cyclic_extension (k,l) h sg /\
        is_slab_fundamental_domain l alpha beta s0 /\
        u IN cbd_cont_members l s0 xc /\ v IN cbd_cont_members l s0 xc
        ==> measure_integral (weighted_measure l s0 md)
              (\x. cnj(if x IN
                          group_carrier(general_linear_group(adele_ring l))
                       then u(sigma_adelic_act l sg x) else Cx(&0)) *
                   (if x IN group_carrier(general_linear_group(adele_ring l))
                    then v(sigma_adelic_act l sg x) else Cx(&0))) =
            measure_integral (weighted_measure l s0 md)
              (\x. cnj(u x) * v x)`,
  let ff =
   `\x:stftm_gl.
       Cx(idele_norm (l:B ring) (ring_matrix_det (adele_ring l) x) rpow
          (--md)) *
       (cnj((u:stftm_gl->complex) x) * (v:stftm_gl->complex) x)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let fu = MATCH_MP STFTW_CONT_MEMBER_FACTS (el 2 ths)
    and fv = MATCH_MP STFTW_CONT_MEMBER_FACTS (el 3 ths) in
    let invc th =
      CONJUNCT1(REWRITE_RULE[is_ls_xi_function] (CONJUNCT1(CONJUNCT2 th))) in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "sl" (el 1 ths) THEN
    LABEL_TAC "cu" (CONJUNCT1 fu) THEN LABEL_TAC "cv" (CONJUNCT1 fv) THEN
    LABEL_TAC "lu" (invc fu) THEN LABEL_TAC "lv" (invc fv)) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_s0; `md:real`]
    GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftm_s0; ff] STFTM_SIGMA_INTEGRAL) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_CX_IDELE_NORM_DET_RPOW THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN REWRITE_TAC[ETA_AX] THEN
          USE_THEN "cu" ACCEPT_TAC;
          REWRITE_TAC[ETA_AX] THEN USE_THEN "cv" ACCEPT_TAC]];
      MAP_EVERY X_GEN_TAC [`q:B^2^2`; `x:stftm_gl`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `idele_norm (l:B ring)
          (ring_matrix_det (adele_ring l)
             (ring_matrix_mul (adele_ring l)
                (ring_matrix_map (adele_map l) (q:B^2^2)) (x:stftm_gl))) =
        idele_norm l (ring_matrix_det (adele_ring l) x)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`;
                       `ring_matrix_map (adele_map (l:B ring)) (q:B^2^2)`;
                       `x:stftm_gl`] IDELE_NORM_DET_RING_MATRIX_MUL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GPSD_GLOBAL_POINTS_IN_GL THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL [`l:B ring`; `q:B^2^2`]
          IDELE_NORM_DET_GLOBAL_POINTS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC[REAL_MUL_LID];
        ALL_TAC] THEN
      USE_THEN "lu" (MP_TAC o SPECL [`q:B^2^2`; `x:stftm_gl`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "lv" (MP_TAC o SPECL [`q:B^2^2`; `x:stftm_gl`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REFL_TAC];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftm_s0] STFTM_SIGMA_RESTRICT_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "c0" (el 1 ths) THEN LABEL_TAC "g0" (el 2 ths))] THEN
  FIRST_ASSUM(fun th ->
    LABEL_TAC "a" (CONJUNCT1(MATCH_MP STFTM_ACTION th))) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f1:Z->complex) x = f2 x)
    ==> measure_integral m f1 = measure_integral m f2`) THEN
  USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `x:stftm_gl` THEN DISCH_TAC THEN
  USE_THEN "g0" (MP_TAC o SPEC `x:stftm_gl`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "a" (MP_TAC o SPEC `x:stftm_gl`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o el 4 o CONJUNCTS)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STF_SIGMA_CONT_MEMBER.                                                    *)
(* ------------------------------------------------------------------------- *)

let STF_SIGMA_CONT_MEMBER = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 xc md u v.
    cbd_cyclic_extension (k,l) h sg /\ is_slab_fundamental_domain l alpha
        beta s0 /\ hecke_character l xc /\
    (!z. ring_unit (adele_ring l) z ==> xc(adele_transport (l,l) sg z) = xc
        z) /\ u IN (cbd_cont_members l s0 xc) /\ v IN (cbd_cont_members l s0
        xc)
    ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l)) then
        v(sigma_adelic_act l sg x) else Cx(&0)) IN (cbd_cont_members l s0 xc)
        /\
        measure_integral (weighted_measure l s0 md) (\x. cnj((\x. if x IN
            group_carrier(general_linear_group(adele_ring l)) then
            u(sigma_adelic_act l sg x) else Cx(&0)) x) * (\x. if x IN
            group_carrier(general_linear_group(adele_ring l)) then
            v(sigma_adelic_act l sg x) else Cx(&0)) x) = measure_integral
            (weighted_measure l s0 md) (\x. cnj(u x) * v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC STFTM_CUT_CONT_MEMBER THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `alpha:real`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN MATCH_MP_TAC STFTM_CUT_PAIRING THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`; `alpha:real`; `beta:real`;
      `xc:stftm_ad->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* STF_TWISTED_OPERATOR: on the continuous members the integral operator of  *)
(* the twisted kernel is R(ph) after the transport by the inverse generator. *)
(* With w the transport of u by tau: R(ph) w is the integral operator of the *)
(* weighted kernel at w (STF_OPERATOR_CONV_OP). At a point x of GL2 the row  *)
(* r = (y |-> cnj(kernel(x,y)) * |det y|^md, 0 off GL2) of the kernel is a   *)
(* continuous member (GPS_KERNEL_ROW), the twisted integrand is cnj of the   *)
(* transport of r by sg times the transport by sg of w / volume on GL2, the  *)
(* untwisted one is cnj r times w / volume, and the transport by sg keeps    *)
(* the pairing (STF_SIGMA_CONT_MEMBER). Off GL2 both kernels vanish.         *)
(* ========================================================================= *)

let STF_TWISTED_OPERATOR = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md
     (ph:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2->complex)) u.
    cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data l alpha beta s0 nuz
        omega /\ hecke_character l xc /\
    has_modulus l xc md /\ (!z. ring_unit (adele_ring l) z ==>
        xc(adele_transport (l,l) sg z) = xc z) /\ &0 < (cbd_central_volume l
        nuz omega alpha beta) /\ continuous_map (general_linear_topology
        (adele_ring l) (adele_topology l),euclidean) ph /\ (?cpt. compact_in
        (general_linear_topology (adele_ring l) (adele_topology l)) cpt /\
        !pt. ~(pt IN cpt) ==> ph pt = Cx(&0)) /\
    u IN (cbd_cont_members l s0 xc)
    ==> integral_operator (weighted_measure l s0 md) (\p.
        (cbd_weighted_kernel l nuz omega alpha beta xc md ph) (FST p,
        sigma_adelic_act l sg (SND p))) u =
        twisted_conv_op l (group_inv (galois_group (k,l) h) sg) ph u`,
  let x = `x:stftm_gl` and y = `y:stftm_gl`
  and u = `u:stftm_gl->complex` and ph = `ph:stftm_gl->complex`
  and xc = `xc:stftm_ad->complex` in
  let wt = stftw_cut stftw_tau u in
  let cv = `Cx(inv(cbd_central_volume (l:B ring) nuz omega alpha beta))` in
  let point_tac =
    X_GEN_TAC y THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o SPEC y) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(fun th ->
        ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
        ASSUME_TAC(el 2 (CONJUNCTS th)))] THEN
    ASM_REWRITE_TAC[CNJ_MUL; CNJ_CNJ; CNJ_CX] THEN
    REWRITE_TAC[COMPLEX_MUL_AC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(fun th ->
    LABEL_TAC "a" (CONJUNCT1(MATCH_MP STFTM_ACTION th))) THEN
  STFTW_INVERSE_TAC THEN
  (* the transport of u by the inverse generator is a continuous member *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; stftw_tau; `alpha:real`;
                 `beta:real`; stftm_s0; xc; `md:real`; u; u]
    STF_SIGMA_CONT_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (* the right-hand side as the integral operator at the transport *)
  REWRITE_TAC[twisted_conv_op; sigma_section_act_on] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (stftw_convop ph wt) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC STFTW_CONV_OP_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_s0; stftw_nuz;
                 stftw_omega; xc; `md:real`; ph; wt] STF_OPERATOR_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  (* pointwise; off GL2 both kernels vanish *)
  REWRITE_TAC[integral_operator; FUN_EQ_THM; cbd_weighted_kernel; FST;
              SND] THEN
  X_GEN_TAC x THEN
  ASM_CASES_TAC
   `(x:stftm_gl) IN group_carrier(general_linear_group(adele_ring (l:B ring)))`
  THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  (* the row at x and the transport of u divided by the volume *)
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_s0; stftw_nuz;
                 stftw_omega; xc; `md:real`; ph; x] GPS_KERNEL_ROW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftm_s0; xc;
                 `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL [cv; wt] o last o CONJUNCTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
  (* the transport by sg keeps their pairing *)
  DISCH_THEN(fun wth -> DISCH_THEN(fun rth ->
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                   `beta:real`; stftm_s0; xc; `md:real`;
                   rand(rator(concl rth)); rand(rator(concl wth))]
      STF_SIGMA_CONT_MEMBER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[rth; wth]; DISCH_THEN(MP_TAC o CONJUNCT2)])) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `(a:complex) = b /\ c = d ==> b = c ==> a = d`) THEN
  CONJ_TAC THEN MATCH_MP_TAC GPSD_WEIGHTED_INTEGRAL_EQ THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
  ASM_REWRITE_TAC[] THEN point_tac);;

(* ========================================================================= *)
(* STF_ABOVE_TEST_FN: a test function above of a level of l is a test        *)
(* function of l. The statement LS_ABOVE asks for a level whose bad set is   *)
(* the set of the primes of l above a set s0 of primes of k inside the set   *)
(* of the test function; here the bad set of the level is any finite set of  *)
(* nonzero primes of l. So both sets are enlarged first.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A level is a level for every larger finite set of nonzero primes (the new *)
(* local groups are the full ones). This is CMP_LEVEL_SUPERSET of            *)
(* FLT/cbd_cmp_lower.ml, statement and proof; that file is not under         *)
(* the needs lines of this one.                                              *)
(* ------------------------------------------------------------------------- *)

let STFTM_LEVEL_SUPERSET = prove
 (`!(k:A ring) s s1 lev.
     cbd_level k s lev /\ FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
     ==> cbd_level k s1 lev`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "triv")
       (X_CHOOSE_THEN
         `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
           (LABEL_TAC "prod")))))))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC
     `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2` THEN STRIP_TAC THEN
    USE_THEN "triv" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
    EXISTS_TAC `\p:A->bool. if p IN s then
      (Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) p
                else (:((num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
    USE_THEN "prod" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
    REPEAT(MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
           DISCH_TAC) THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[IN_UNIV];
      SUBGOAL_THEN `(p:A->bool) IN s1` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The primes of l above a finite set of nonzero primes of k form a finite   *)
(* set of nonzero primes of l (FINITE_PRIME_FIBRE, PRIME_FIBRE_NONZERO).     *)
(* ------------------------------------------------------------------------- *)

let STFTM_PRIMES_ABOVE_FINITE = prove
 (`!(k:A ring) (l:B ring) h t.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        FINITE t /\
        (!p. p IN t
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
        ==> FINITE(cbd_primes_above (k,l) h t) /\
            (!q. q IN cbd_primes_above (k,l) h t
                 ==> prime_ideal (ring_of_integers l) q /\
                     ~(q = {ring_0 l}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "pr"))))) THEN
  REWRITE_TAC[cbd_primes_above; SIMPLE_IMAGE; FINITE_UNIONS] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    X_GEN_TAC `q:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC PRIME_FIBRE_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "pr" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS]]);;

(* ------------------------------------------------------------------------- *)
(* Every finite set s of nonzero primes of l lies above a finite set of      *)
(* nonzero primes of k, which can be taken to contain a given such set sk:   *)
(* add to sk the contractions of the members of s                            *)
(* (NUMBER_FIELD_PRIME_IDEAL_CONTRACTION).                                   *)
(* ------------------------------------------------------------------------- *)

let STFTM_PRIMES_BELOW = prove
 (`!(k:A ring) (l:B ring) h s sk.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        FINITE s /\
        (!q. q IN s
             ==> prime_ideal (ring_of_integers l) q /\ ~(q = {ring_0 l})) /\
        FINITE sk /\
        (!p. p IN sk
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
        ==> ?t. FINITE t /\
                (!p. p IN t
                     ==> prime_ideal (ring_of_integers k) p /\
                         ~(p = {ring_0 k})) /\
                sk SUBSET t /\
                s SUBSET cbd_primes_above (k,l) h t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths; el 3 ths] THEN
    LABEL_TAC "ps" (el 4 ths) THEN ASSUME_TAC(el 5 ths) THEN
    LABEL_TAC "pk" (el 6 ths)) THEN
  SUBGOAL_THEN
   `!q. q IN s
        ==> prime_ideal (ring_of_integers l) q /\
            prime_ideal (ring_of_integers k)
             {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                  (h:A->B) x IN q} /\
            ~({x | x IN ring_carrier(ring_of_integers k) /\ h x IN q} =
              {ring_0 k}) /\
            IMAGE h {x | x IN ring_carrier(ring_of_integers k) /\ h x IN q}
            SUBSET q`
  (LABEL_TAC "c") THENL
   [X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "ps" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
      NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `(sk:(A->bool)->bool) UNION
    IMAGE (\q:B->bool. {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                            (h:A->B) x IN q}) s` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[IN_UNION; TAUT `a \/ b ==> c <=> (a ==> c) /\ (b ==> c)`;
                FORALL_AND_THM; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [USE_THEN "pk" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    REWRITE_TAC[SUBSET_UNION];
    REWRITE_TAC[SUBSET; cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
    X_GEN_TAC `q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "c" (MP_TAC o SPEC `q:B->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    EXISTS_TAC
     `prime_fibre (k:A ring,l:B ring) h
        {x | x IN ring_carrier(ring_of_integers k) /\ h x IN (q:B->bool)}` THEN
    CONJ_TAC THENL
     [EXISTS_TAC
       `{x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
             (h:A->B) x IN (q:B->bool)}` THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN
      EXISTS_TAC `q:B->bool` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The indicator of the semi-local integral set at a nonzero prime of k is a *)
(* semi-local test function: the set is compact and open in a Hausdorff      *)
(* group (COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET), hence closed. The local      *)
(* lemma is CLOPEN_COMPACT_INDICATOR of FLT/cbd_stf_testfn.ml, which is      *)
(* not under the needs lines of this file.                                   *)
(* ------------------------------------------------------------------------- *)

let STFTM_SEMILOCAL_UNIT_TEST_FN = prove
 (`!(k:A ring) (l:B ring) h p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0(ring_of_integers k)})
     ==> is_semilocal_test_fn (k,l) h p
          (\x. if x IN semilocal_integral_set (k,l) h p then Cx(&1)
               else Cx(&0))`,
  let lemma = prove
   (`!(top:C topology) u.
       open_in top u /\ closed_in top u /\ compact_in top u
       ==> (!y. y IN topspace top
                ==> ?v. open_in top v /\ y IN v /\
                        !y'. y' IN v
                             ==> (if y' IN u then Cx(&1) else Cx(&0)) =
                                 (if y IN u then Cx(&1) else Cx(&0))) /\
           (?c. compact_in top c /\
                !y. y IN topspace top /\ ~(y IN c)
                    ==> (if y IN u then Cx(&1) else Cx(&0)) = Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(y:C) IN u` THENL
       [EXISTS_TAC `u:C->bool` THEN ASM_SIMP_TAC[];
        EXISTS_TAC `topspace top DIFF (u:C->bool)` THEN
        ASM_SIMP_TAC[IN_DIFF] THEN
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [closed_in]) THEN
        SIMP_TAC[]];
      EXISTS_TAC `u:C->bool` THEN ASM_SIMP_TAC[]]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP COMPACT_OPEN_SEMILOCAL_INTEGRAL_SET th) in
    ASSUME_TAC(el 3 ths) THEN ASSUME_TAC(el 2 ths) THEN
    ASSUME_TAC(MATCH_MP COMPACT_IN_IMP_CLOSED_IN
                 (CONJ (el 1 ths) (el 2 ths)))) THEN
  REWRITE_TAC[is_semilocal_test_fn; LET_DEF; LET_END_DEF] THEN
  MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A semi-local factorization at s is one at every larger finite set s1 of   *)
(* nonzero primes of k, with the indicators of the semi-local integral sets  *)
(* as the new factors: the semi-local twin of STF_UNIT_FACT_EXTEND, with its *)
(* proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let STFTM_SEMILOCAL_FACT_EXTEND = prove
 (`!(k:A ring) (l:B ring) h s s1 ph pa pf ps ps1.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     is_semilocal_factorization (k,l) h s ph pa pf ps /\
     (!p. p IN s ==> ps1 p = ps p) /\
     (!p x. p IN s1 /\ ~(p IN s)
            ==> ps1 p x = (if x IN semilocal_integral_set (k,l) h p
                           then Cx(&1) else Cx(&0)))
     ==> is_semilocal_factorization (k,l) h s1 ph pa pf ps1`,
  let gf = `gf:stftm_fa^2^2`
  and ps = `ps:(A->bool)->stftm_fa^2^2->complex`
  and ps1 = `ps1:(A->bool)->stftm_fa^2^2->complex` in
  let prod (fs:term) =
    mk_comb(mk_comb(`cproduct:((A->bool)->bool)->((A->bool)->complex)->
                       complex`,`s:(A->bool)->bool`),
     mk_abs(`p:A->bool`,
       mk_comb(mk_comb(fs,`p:A->bool`),
               mk_comb(`semilocal_component (k:A ring,l:B ring) h p`,gf)))) in
  let prime_tac (p:term) =
    USE_THEN "pr" (MP_TAC o SPEC p) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
     (CONJUNCTS_THEN2 MP_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "old") (LABEL_TAC "new"))))))))) THEN
  REWRITE_TAC[is_semilocal_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "u3") (CONJUNCTS_THEN2 (LABEL_TAC "u4")
     (CONJUNCTS_THEN2 (LABEL_TAC "u5") (LABEL_TAC "u6")))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:A->bool) IN s` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_eq(mk_comb(ps1,`p:A->bool`),
       `\x. if x IN semilocal_integral_set (k:A ring,l:B ring) h p
            then Cx(&1) else Cx(&0)`))
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN
      USE_THEN "new" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    MATCH_MP_TAC STFTM_SEMILOCAL_UNIT_TEST_FN THEN ASM_REWRITE_TAC[] THEN
    prime_tac `p:A->bool`;
    X_GEN_TAC gf THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `!p. p IN s1 /\ ~(p IN s)
          ==> semilocal_component (k:A ring,l:B ring) h p
                (gf:stftm_fa^2^2) IN
              semilocal_integral_set (k,l) h p`
    THENL
     [TRANS_TAC EQ_TRANS (prod ps) THEN CONJ_TAC THENL
       [REMOVE_THEN "u4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        ASM_CASES_TAC `(p:A->bool) IN s1` THEN ASM_SIMP_TAC[];
        CONV_TAC SYM_CONV THEN
        TRANS_TAC EQ_TRANS (prod ps1) THEN CONJ_TAC THENL
         [MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
          USE_THEN "new" (fun th -> ASM_SIMP_TAC[th]);
          MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN
          DISCH_TAC THEN REWRITE_TAC[] THEN
          USE_THEN "old" (fun th -> ASM_SIMP_TAC[th])]];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
      REWRITE_TAC[NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC(MESON[]
       `(a:complex) = Cx(&0) /\ b = Cx(&0) ==> a = b`) THEN
      CONJ_TAC THENL
       [REMOVE_THEN "u5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        EXISTS_TAC `p0:A->bool` THEN ASM_REWRITE_TAC[] THEN
        prime_tac `p0:A->bool`;
        ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN EXISTS_TAC `p0:A->bool` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "new" (fun th -> ASM_SIMP_TAC[th])]];
    X_GEN_TAC gf THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "u5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `p0:A->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPEC `p0:A->bool` (GEN_REWRITE_RULE I [SUBSET] th))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A pure test function above with the set s is one with every larger finite *)
(* set s1 of nonzero primes of k (the twin of STF_PURE_TEST_FN_EXTEND).      *)
(* ------------------------------------------------------------------------- *)

let STFTM_PURE_ABOVE_EXTEND = prove
 (`!(k:A ring) (l:B ring) h chis lev s s1 ph.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
     cbd_pure_test_fn_above (k,l) h chis lev s ph
     ==> cbd_pure_test_fn_above (k,l) h chis lev s1 ph`,
  let pa = `pa:((B->complex)->complex)^2^2->complex`
  and pf = `pf:stftm_fa^2^2->complex`
  and ps = `ps:(A->bool)->stftm_fa^2^2->complex` in
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn_above] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [pa; pf; ps] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [pa; pf;
    `\p:A->bool.
        if p IN s then (ps:(A->bool)->stftm_fa^2^2->complex) p
        else (\x. if x IN semilocal_integral_set (k:A ring,l:B ring) h p
                  then Cx(&1) else Cx(&0))`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STFTM_SEMILOCAL_FACT_EXTEND THEN
  MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; ps] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STF_ABOVE_TEST_FN. Without terms the empty sum is a test function for     *)
(* every set. With a term: its set sk1 is a finite set of nonzero primes of  *)
(* k; t = sk1 with the contractions of the bad primes of the level           *)
(* (STFTM_PRIMES_BELOW); the level is a level for the primes above t         *)
(* (STFTM_LEVEL_SUPERSET), the function is a test function above with the    *)
(* set t (STFTM_PURE_ABOVE_EXTEND), and LS_ABOVE applies with both of its    *)
(* sets equal to t.                                                          *)
(* ------------------------------------------------------------------------- *)

let STF_ABOVE_TEST_FN = prove
 (`!(k:A ring) (l:B ring) h sg s lev sk1 ph.
    cbd_cyclic_extension (k,l) h sg /\ cbd_level l s lev /\
    cbd_test_fn_above (k,l) h (cbd_ktypes l) lev sk1 ph
    ==> ?s1. cbd_test_fn l (cbd_ktypes l) lev s1 ph`,
  let pj = `pj:num->stftm_gl->complex`
  and s = `s:(B->bool)->bool` and sk1 = `sk1:(A->bool)->bool`
  and t = `t:(A->bool)->bool` in
  let above = `cbd_primes_above (k:A ring,l:B ring) h t` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "lev") MP_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [cbd_test_fn_above] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; pj] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pure") (LABEL_TAC "sum")) THEN
  ASM_CASES_TAC `m = 0` THENL
   [EXISTS_TAC `{}:(B->bool)->bool` THEN REWRITE_TAC[cbd_test_fn] THEN
    MAP_EVERY EXISTS_TAC [`m:num`; pj] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[LT]; USE_THEN "sum" ACCEPT_TAC];
    ALL_TAC] THEN
  (* the set of the first term, the fields, the bad set of the level *)
  USE_THEN "pure" (MP_TAC o SPEC `0`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [cbd_pure_test_fn_above] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    LABEL_TAC "pk" (CONJUNCT1(CONJUNCT2 th))) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [cbd_cyclic_extension] th) in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths]) THEN
  USE_THEN "lev" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [cbd_level] th) in
    ASSUME_TAC(el 3 ths) THEN LABEL_TAC "pl" (el 4 ths)) THEN
  (* the larger set t of primes of k *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; s; sk1]
    STFTM_PRIMES_BELOW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN t (fun th ->
      let ths = CONJUNCTS th in
      ASSUME_TAC(el 0 ths) THEN LABEL_TAC "pt" (el 1 ths) THEN
      LABEL_TAC "st" (el 2 ths) THEN LABEL_TAC "sa" (el 3 ths)))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t]
    STFTM_PRIMES_ABOVE_FINITE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  (* the level and the test function for the larger sets *)
  SUBGOAL_THEN
   `cbd_level (l:B ring) (cbd_primes_above (k:A ring,l) h t) lev`
  ASSUME_TAC THENL
   [MATCH_MP_TAC STFTM_LEVEL_SUPERSET THEN EXISTS_TAC s THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_test_fn_above (k:A ring,l:B ring) h (cbd_ktypes l) lev t ph`
  ASSUME_TAC THENL
   [REWRITE_TAC[cbd_test_fn_above] THEN
    MAP_EVERY EXISTS_TAC [`m:num`; pj] THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "sum" ACCEPT_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC STFTM_PURE_ABOVE_EXTEND THEN EXISTS_TAC sk1 THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "pure" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* LS_ABOVE *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `lev:stftm_gl->bool`; t; t; `ph:stftm_gl->complex`]
    LS_ABOVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC above THEN MP_TAC(fst(EQ_IMP_RULE th))) THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations, restore the interface and the flag.        *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "stftm_ad";;
remove_type_abbrev "stftm_gl";;
remove_type_abbrev "stftm_fa";;
the_interface := cbd_stf_twisted_member_saved_interface;;
type_invention_error := cbd_stf_twisted_member_saved_tie;;
