(* ========================================================================= *)
(* The twisted kernel and its two diagonals (the Langlands-Tunnell theorem:  *)
(* cyclic base change for GL2 by a cuspidal simple trace formula; three      *)
(* statements of the twisted simple trace formula that the derivations of    *)
(* FLT/cbd_stf_twisted_spectral.ml use).                                     *)
(*                                                                           *)
(* Setting: l over k a cyclic extension of number fields of prime degree,    *)
(* sg a generator of its Galois group; G = GL2 of the adeles of l; s0 a slab *)
(* fundamental domain; WM the weighted measure of s0; KER(f,x,y) the kernel  *)
(* with central character xc; KW(f) the kernel of R(f) on L2 of WM           *)
(* (cbd_weighted_kernel). The twisted kernel is KTW(x,y) = KW(ph)(x, sg y),  *)
(* its adjoint kernel is KTWA(x,y) = KW(flat ph)(sg x, y) for x in G.        *)
(*                                                                           *)
(*  STF_TWISTED_KERNEL: both kernels are square integrable on the product    *)
(*    and have all rows in L2: on G x G the kernel KTW is the function       *)
(*    KC(x,y) = VOL^-1 KER(ph,x,sg y) |det y|^md, which is continuous and,   *)
(*    by the band bound GPS_KERNEL_BAND_BOUND, bounded on s0 x s0 and on     *)
(*    {x} x s0, s0 x {x}; KTWA is the conjugate of KC at the swapped pair    *)
(*    (GPS_KERNEL_FLAT); a continuous function that is bounded on s0 (on     *)
(*    s0 x s0) is in L2 of the finite measure WM (of its product). Their     *)
(*    integral operators map L2 into the continuous members: for KTW the     *)
(*    change of variable y -> sg y turns the operator into the untwisted     *)
(*    operator of ph on the slab domain IMAGE sg s0 (STF_OPERATOR_CONT_      *)
(*    MEMBER there; the continuous members do not depend on the domain); for *)
(*    KTWA the operator is the transport by sg of the untwisted operator of  *)
(*    flat ph (STF_SIGMA_CONT_MEMBER). They are adjoint to each other        *)
(*    (INTEGRAL_OPERATOR_ADJOINT of FLT/cbd_hs_kernel.ml at KTWA).           *)
(*  STF_TWISTED_DIAGONAL: the trace of R(ph1) composed with the twisted      *)
(*    operator of ph2 over an orthonormal family that carries the rows is    *)
(*    the integral over s0 of the kernel of the convolution at (x, sg x)     *)
(*    (INTEGRAL_OPERATOR_TRACE_PRODUCT of FLT/cbd_hs_trace.ml; the           *)
(*    iterated integral by GPS_KERNEL_COMPOSE at (x, sg x)).                 *)
(*  STF_TWISTED_ELLIPTIC_DIAGONAL: for a test function whose twisted kernel  *)
(*    has only terms in the twisted elliptic set, the twisted elliptic side  *)
(*    is that integral (the change of variable z -> sg z on the fundamental  *)
(*    domain of the ideles and GPS_KERNEL_OMEGA).                            *)
(*                                                                           *)
(* In the order of the file: general lemmas; the change of variable by sg    *)
(* on a slab domain; KC; the L2 tools; the untwisted kernel on the product   *)
(* (STFTK_KW_L2_PROD); the seven clauses of STF_TWISTED_KERNEL; the two      *)
(* diagonals.                                                                *)
(*                                                                           *)
(* The file loads FLT/cbd_stf_twisted.ml (the transport by the Galois        *)
(* generator), FLT/cbd_stf_twisted_member.ml (STF_SIGMA_CONT_MEMBER,         *)
(* MEASURE_LP_PUSHFORWARD), FLT/cbd_gps_decay.ml (the kernel                 *)
(* estimates), FLT/cbd_gps_domain.ml (the slab domains),                     *)
(* FLT/cbd_stf_operator.ml (STF_OPERATOR_CONT_MEMBER and the L2 tools        *)
(* STFOP_...), the kernel statements of FLT/cbd_gps_kernel_folded.ml,        *)
(* two small lemmas of FLT/cbd_gps_kernel.ml and                             *)
(* FLT/cbd_stf_testfn.ml, and the files on Hilbert spaces                    *)
(* (FLT/cbd_hs_kernel.ml, cbd_hs_trace.ml). Numeral priorities are           *)
(* pinned for the text and the interface is restored at the end;             *)
(* type_invention_error is on for the text.                                  *)
(* ========================================================================= *)

let cbd_stf_twisted_kernel_saved_tie = !type_invention_error;;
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
needs "FLT/cbd_stf_twisted.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_decay.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* STF_SIGMA_CONT_MEMBER, MEASURE_LP_PUSHFORWARD.                            *)
type_invention_error := false;;
needs "FLT/cbd_stf_twisted_member.ml";;
(* STF_OPERATOR_CONT_MEMBER and the L2 tools STFOP_WEIGHT_CANCEL,            *)
(* STFOP_INV_CANCEL, STFOP_WEIGHT_CONTINUOUS, STFOP_L2_BOUNDED,              *)
(* STFOP_L2_PROD_BOUNDED.                                                    *)
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
(* GPS_KERNEL_CONTINUOUS, GPS_KERNEL_FLAT, GPS_KERNEL_COMPOSE,               *)
(* GPS_KERNEL_OMEGA (in the constants of FLT/cbd_defs.ml).                   *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel_folded.ml";;
(* INTEGRAL_OPERATOR_ADJOINT, INTEGRAL_OPERATOR_TRACE_PRODUCT.               *)
type_invention_error := false;;
needs "FLT/cbd_hs_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_trace.ml";;
(* GPSK_ADET_POS and MEASURE_INTEGRAL_EQ_ON_CARRIER (both files are loaded   *)
(* by the lines above already).                                              *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE, RPOW_SLAB_BOUNDS,                  *)
(* SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS and MEASURE_LP_2_ZERO (loaded by the *)
(* lines above already; named here because this file uses them).             *)
type_invention_error := false;;
needs "FLT/spectralcuspintegral.ml";;
type_invention_error := false;;
needs "FLT/measurel2hilbert.ml";;
type_invention_error := true;;

let cbd_stf_twisted_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The type of the adeles of l:B ring (parsing only; removed at the end of   *)
(* the file).                                                                *)

new_type_abbrev("stftk_ad",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The restriction of a measure to the image of a measurable set under a     *)
(* measure preserving map with a left inverse is the pushforward of the      *)
(* restriction to the set.                                                   *)
(* ------------------------------------------------------------------------- *)

let RESTRICT_MEASURE_PUSHFORWARD_IMAGE = prove
 (`!(m:A measure_space) (p:A->A) (q:A->A) s.
        (!x. x IN measure_carrier m
             ==> p x IN measure_carrier m /\ q(p x) = x) /\
        pushforward_measure p (measure_carrier m) m = m /\
        s IN measure_sets m
        ==> IMAGE p s IN measure_sets m /\
            pushforward_measure p (IMAGE p s) (restrict_measure m s) =
            restrict_measure m (IMAGE p s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:A | x IN measure_carrier m /\ (p:A->A) x IN IMAGE p s} = s`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `x:A = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_MESON_TAC[SUBSET];
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[SUBSET]; EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                   `m:A measure_space`] PUSHFORWARD_MEASURE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 th]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`m:A measure_space`; `m:A measure_space`; `p:A->A`;
                   `IMAGE (p:A->A) s`]
      PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adelic kernel is the sum of its parts over a set of rational          *)
(* matrices and over the complement, when the sum is finite.                 *)
(* ------------------------------------------------------------------------- *)

let ADELIC_KERNEL_ON_SPLIT = prove
 (`!(k:A ring) (s:A^2^2->bool) f x y.
        FINITE {c | c IN group_carrier(general_linear_group k) /\
                    ~(f(ring_matrix_mul (adele_ring k)
                         (ring_matrix_mul (adele_ring k)
                            (group_inv (general_linear_group(adele_ring k)) x)
                            (ring_matrix_map (adele_map k) c)) y) = Cx(&0))}
        ==> adelic_kernel k f x y =
            adelic_kernel_on k s f x y +
            adelic_kernel_on k
              (group_carrier(general_linear_group k) DIFF s) f x y`,
  let lemma = prove
   (`!(gs:C->bool) s (t:C->complex).
        FINITE {c | c IN gs /\ ~(t c = Cx(&0))}
        ==> (if FINITE {c | c IN gs /\ c IN gs /\ ~(t c = Cx(&0))}
             then vsum {c | c IN gs /\ c IN gs /\ ~(t c = Cx(&0))} t
             else Cx(&0)) =
            (if FINITE {c | c IN s /\ c IN gs /\ ~(t c = Cx(&0))}
             then vsum {c | c IN s /\ c IN gs /\ ~(t c = Cx(&0))} t
             else Cx(&0)) +
            (if FINITE {c | c IN gs DIFF s /\ c IN gs /\ ~(t c = Cx(&0))}
             then vsum {c | c IN gs DIFF s /\ c IN gs /\ ~(t c = Cx(&0))} t
             else Cx(&0))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `{c:C | c IN gs /\ c IN gs /\ ~((t:C->complex) c = Cx(&0))} =
      {c | c IN gs /\ ~(t c = Cx(&0))}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {c:C | c IN s /\ c IN gs /\ ~((t:C->complex) c = Cx(&0))} /\
      FINITE {c:C | c IN gs DIFF s /\ c IN gs /\
                    ~((t:C->complex) c = Cx(&0))}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{c:C | c IN gs /\ ~((t:C->complex) c = Cx(&0))}` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{c:C | c IN gs /\ ~((t:C->complex) c = Cx(&0))} =
      {c | c IN s /\ c IN gs /\ ~(t c = Cx(&0))} UNION
      {c | c IN gs DIFF s /\ c IN gs /\ ~(t c = Cx(&0))}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_UNION THEN ASM_REWRITE_TAC[] THEN SET_TAC[]) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adelic_kernel; adelic_kernel_on] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  MP_TAC(ISPECL
   [`group_carrier(general_linear_group (k:A ring)):A^2^2->bool`;
    `s:A^2^2->bool`;
    `\c:A^2^2.
       (f:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
       (ring_matrix_mul (adele_ring k)
          (ring_matrix_mul (adele_ring k)
             (group_inv (general_linear_group(adele_ring k)) x)
             (ring_matrix_map (adele_map k) c)) y)`] lemma) THEN
  CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MATCH_MP_TAC th THEN
                       FIRST_ASSUM ACCEPT_TAC));;

(* ========================================================================= *)
(* The change of variable by the Galois generator on a slab domain.          *)
(* ========================================================================= *)

(* Terms shared by the proofs below: the variables of the statements at      *)
(* their types, the topology and the chosen Haar measure of GL2 of the       *)
(* adeles of l.                                                              *)

let stftk_pt (n:string) = mk_var(n,`:stftk_ad^2^2`);;
let stftk_fn (n:string) = mk_var(n,`:stftk_ad^2^2->complex`);;
let stftk_s0 = `s0:stftk_ad^2^2->bool`;;
let stftk_xc = `xc:stftk_ad->complex`;;
let stftk_nuz = `nuz:(stftk_ad)measure_space`;;
let stftk_omega = `omega:stftk_ad->bool`;;
let stftk_top =
 `general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
  :(stftk_ad^2^2)topology`;;
let stftk_m0 =
 `restrict_measure
    (@m. haar_measure (general_linear_group(adele_ring (l:B ring)))
           (general_linear_topology (adele_ring l) (adele_topology l)) m)
    (s0:stftk_ad^2^2->bool)`;;
let stftk_sg = `sigma_adelic_act (l:B ring) sg:stftk_ad^2^2->stftk_ad^2^2`;;
let stftk_tau =
 `sigma_adelic_act (l:B ring) (group_inv (galois_group (k:A ring,l) h) sg)
  :stftk_ad^2^2->stftk_ad^2^2`;;
let stftk_s1 =
 `IMAGE (sigma_adelic_act (l:B ring) sg) (s0:stftk_ad^2^2->bool)`;;

(* The facts of STF_SIGMA_ACTION at a point x of G, as an antecedent.        *)

let (STFTK_ACTION_TAC:term->tactic) = fun x ->
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; x; x;
                 `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[RING_UNIT_1];;

(* x IN t from assumptions x IN s and s SUBSET t, and the like.              *)

let (STFTK_SUBSET_TAC:tactic) =
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The Haar measure restricted to the image of a measurable set under the    *)
(* action of sg is the pushforward of the restriction to the set.            *)
(* ------------------------------------------------------------------------- *)

let STFTK_SIGMA_RESTRICT = prove
 (`!(k:A ring) (l:B ring) h sg (s:stftk_ad^2^2->bool).
        cbd_cyclic_extension (k,l) h sg /\
        s IN measure_sets
              (@m. haar_measure (general_linear_group(adele_ring l))
                     (general_linear_topology (adele_ring l)
                                              (adele_topology l)) m)
        ==> IMAGE (sigma_adelic_act l sg) s IN
            measure_sets
              (@m. haar_measure (general_linear_group(adele_ring l))
                     (general_linear_topology (adele_ring l)
                                              (adele_topology l)) m) /\
            pushforward_measure (sigma_adelic_act l sg)
              (IMAGE (sigma_adelic_act l sg) s)
              (restrict_measure
                (@m. haar_measure (general_linear_group(adele_ring l))
                       (general_linear_topology (adele_ring l)
                                                (adele_topology l)) m) s) =
            restrict_measure
              (@m. haar_measure (general_linear_group(adele_ring l))
                     (general_linear_topology (adele_ring l)
                                              (adele_topology l)) m)
              (IMAGE (sigma_adelic_act l sg) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STFTW_BASICS_TAC THEN
  MP_TAC(ISPEC `l:B ring` STFTW_HAAR_GL2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC RESTRICT_MEASURE_PUSHFORWARD_IMAGE THEN
  EXISTS_TAC stftk_tau THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC (stftk_pt "x") THEN DISCH_TAC THEN
    STFTK_ACTION_TAC (stftk_pt "x") THEN SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP STFTW_SIGMA_GL2_PUSHFORWARD) THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* L2 and integrals for the weighted measure of the image domain: the        *)
(* change of variable x -> sg x (the weight is invariant under the action).  *)
(* ------------------------------------------------------------------------- *)

let STFTK_SIGMA_WEIGHTED = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 md (f:stftk_ad^2^2->complex).
        cbd_cyclic_extension (k,l) h sg /\
        is_slab_fundamental_domain l alpha beta s0
        ==> (f IN measure_lp
                   (weighted_measure l (IMAGE (sigma_adelic_act l sg) s0) md)
                   (&2) <=>
             (\x. f(sigma_adelic_act l sg x)) IN
             measure_lp (weighted_measure l s0 md) (&2)) /\
            measure_integral
              (weighted_measure l (IMAGE (sigma_adelic_act l sg) s0) md) f =
            measure_integral (weighted_measure l s0 md)
              (\x. f(sigma_adelic_act l sg x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftk_s0] STFTW_SIGMA_DOMAIN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; stftk_s0]
    STFTK_SIGMA_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT2) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s1;
                   `md:real`] GPS_WEIGHTED_LP) THEN
    MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0;
                   `md:real`] GPS_WEIGHTED_LP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [stftk_sg; stftk_s1; stftk_m0; `&2`; stftk_fn "f"]
      MEASURE_LP_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s1; `md:real`;
                 stftk_fn "f"] GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`;
    `\x:stftk_ad^2^2. (f:stftk_ad^2^2->complex)
                      (sigma_adelic_act (l:B ring) sg x)`]
    GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [stftk_sg; stftk_s1; stftk_m0;
    `\x:stftk_ad^2^2.
        Cx(idele_norm (l:B ring) (ring_matrix_det (adele_ring l) x) rpow
           (--md)) * (f:stftk_ad^2^2->complex) x`]
    MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[o_DEF] THEN
  ANTS_TAC THENL [SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stftk_pt "x") THEN DISCH_TAC THEN
  STFTK_ACTION_TAC (stftk_pt "x") THEN
  ANTS_TAC THENL [STFTK_SUBSET_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The continuous members do not depend on the slab domain (GPS_L2_DOMAIN).  *)
(* ------------------------------------------------------------------------- *)

let STFTK_CONT_MEMBERS_DOMAIN = prove
 (`!(l:B ring) alpha beta (s0:stftk_ad^2^2->bool) alpha' beta' s0' xc.
        number_field l /\ hecke_character l xc /\
        is_slab_fundamental_domain l alpha beta s0 /\
        is_slab_fundamental_domain l alpha' beta' s0'
        ==> cbd_cont_members l s0 xc = cbd_cont_members l s0' xc`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; GPSD_CONT_MEMBERS] THEN
  X_GEN_TAC (stftk_fn "v") THEN
  MATCH_MP_TAC(TAUT
   `(a /\ b ==> (p <=> q)) ==> (a /\ b /\ p /\ d <=> a /\ b /\ q /\ d)`) THEN
  STRIP_TAC THEN MATCH_MP_TAC GPS_L2_DOMAIN THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; `alpha':real`; `beta':real`; stftk_xc] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The continuous function behind the two kernels: for x, y in G             *)
(*   KC(x,y) = VOL^-1 * KER(ph, x, sg y) * |det y|^md.                       *)
(* On G x G the twisted kernel is KC and its adjoint kernel is               *)
(* (x,y) |-> cnj(KC(y,x)).                                                   *)
(* ========================================================================= *)

let stftk_top2 =
 `prod_topology
    (general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
     :(stftk_ad^2^2)topology)
    (general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
     :(stftk_ad^2^2)topology)`;;

let stftk_kc =
 `\p:stftk_ad^2^2#stftk_ad^2^2.
     Cx(inv(cbd_central_volume (l:B ring) nuz omega alpha beta)) *
     cbd_kernel l nuz omega xc ph (FST p) (sigma_adelic_act l sg (SND p)) *
     Cx(idele_norm l (ring_matrix_det (adele_ring l) (SND p)) rpow md)`;;

let stftk_kca =
 `\p:stftk_ad^2^2#stftk_ad^2^2.
     cnj(Cx(inv(cbd_central_volume (l:B ring) nuz omega alpha beta)) *
         cbd_kernel l nuz omega xc ph (SND p)
           (sigma_adelic_act l sg (FST p)) *
         Cx(idele_norm l (ring_matrix_det (adele_ring l) (FST p)) rpow md))`;;

(* ------------------------------------------------------------------------- *)
(* The adjoint of a continuous kernel is continuous.                         *)
(* ------------------------------------------------------------------------- *)

let STFTK_ADJOINT_CONTINUOUS = prove
 (`!(top:C topology) (hh:C#C->complex).
        continuous_map (prod_topology top top,euclidean) hh
        ==> continuous_map (prod_topology top top,euclidean)
              (\p. cnj(hh(SND p,FST p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CNJ THEN
  SUBGOAL_THEN
   `(\p:C#C. (hh:C#C->complex)(SND p,FST p)) = hh o (\p. SND p,FST p)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `prod_topology (top:C topology) top` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRED; ETA_AX; CONTINUOUS_MAP_FST;
                  CONTINUOUS_MAP_SND]);;

(* ------------------------------------------------------------------------- *)
(* KC is continuous on G x G (GPS_KERNEL_CONTINUOUS, the continuity of the   *)
(* action and of the weight).                                                *)
(* ------------------------------------------------------------------------- *)

let STFTK_KC_CONTINUOUS = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md
    (ph:stftk_ad^2^2->complex).
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) ph /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring l) (adele_topology l))
                cpt /\
               !pt. ~(pt IN cpt) ==> ph pt = Cx(&0))
        ==> continuous_map
             (prod_topology
               (general_linear_topology (adele_ring l) (adele_topology l))
               (general_linear_topology (adele_ring l) (adele_topology l)),
              euclidean)
             (\p. Cx(inv(cbd_central_volume l nuz omega alpha beta)) *
                  cbd_kernel l nuz omega xc ph (FST p)
                    (sigma_adelic_act l sg (SND p)) *
                  Cx(idele_norm l (ring_matrix_det (adele_ring l) (SND p))
                     rpow md))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\p. cbd_kernel (l:B ring) nuz omega xc ph (FST p)
             (sigma_adelic_act l sg (SND p))) =
      (\p. cbd_kernel l nuz omega xc ph (FST p) (SND p)) o
      (\p:stftk_ad^2^2#stftk_ad^2^2. FST p,sigma_adelic_act l sg (SND p))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC stftk_top2 THEN CONJ_TAC THENL
     [REWRITE_TAC[CONTINUOUS_MAP_PAIRED; ETA_AX; CONTINUOUS_MAP_FST] THEN
      SUBGOAL_THEN
       `(\p:stftk_ad^2^2#stftk_ad^2^2.
            sigma_adelic_act (l:B ring) sg (SND p)) =
        sigma_adelic_act l sg o SND`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC stftk_top THEN
      REWRITE_TAC[CONTINUOUS_MAP_SND] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP STFTW_SIGMA_GL2_PUSHFORWARD) THEN
      MESON_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      MP_TAC(ISPECL
       [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz;
        stftk_omega; stftk_xc; stftk_fn "ph"] GPS_KERNEL_CONTINUOUS) THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC STFOP_WEIGHT_CONTINUOUS THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* KC is bounded on bands of the determinant (GPS_KERNEL_BAND_BOUND at       *)
(* (x, sg y); the action keeps the norm of the determinant).                 *)
(* ------------------------------------------------------------------------- *)

let STFTK_KC_BOUND = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a
    (ph:stftk_ad^2^2->complex) a1 b1.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\
        (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn l (fj j)) /\
                      ph = (\x. vsum {j | j < m} (\j. fj j x))) /\
        cbd_annihilated_by l a ph /\ &0 < a1
        ==> ?bd. !x y.
              x IN group_carrier(general_linear_group(adele_ring l)) /\
              y IN group_carrier(general_linear_group(adele_ring l)) /\
              a1 <= idele_norm l (ring_matrix_det (adele_ring l) x) /\
              idele_norm l (ring_matrix_det (adele_ring l) x) <= b1 /\
              a1 <= idele_norm l (ring_matrix_det (adele_ring l) y) /\
              idele_norm l (ring_matrix_det (adele_ring l) y) <= b1
              ==> norm(Cx(inv(cbd_central_volume l nuz omega alpha beta)) *
                       cbd_kernel l nuz omega xc ph x
                         (sigma_adelic_act l sg y) *
                       Cx(idele_norm l (ring_matrix_det (adele_ring l) y)
                          rpow md)) <= bd`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz; stftk_omega;
    stftk_xc; `a:B`; stftk_fn "ph"; `a1:real`; `b1:real`]
   GPS_KERNEL_BAND_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "bd")) THEN
  EXISTS_TAC
   `abs(inv(cbd_central_volume (l:B ring) nuz omega alpha beta)) *
    abs bd * (a1 rpow md + b1 rpow md)` THEN
  MAP_EVERY X_GEN_TAC [stftk_pt "x"; stftk_pt "y"] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
    REMOVE_THEN "bd" MATCH_MP_TAC THEN
    STFTK_ACTION_TAC (stftk_pt "y") THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    MP_TAC(ISPECL
     [`a1:real`; `b1:real`;
      `idele_norm (l:B ring)
         (ring_matrix_det (adele_ring l) (y:stftk_ad^2^2))`; `md:real`]
     RPOW_SLAB_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The bound through a point x of G: for y in the slab domain both KC(x,y)   *)
(* and KC(y,x) are bounded (a band that contains |det x| and the slab).      *)
(* ------------------------------------------------------------------------- *)

let STFTK_KC_BOUND_POINT = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a
    (ph:stftk_ad^2^2->complex) x.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\
        (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn l (fj j)) /\
                      ph = (\x. vsum {j | j < m} (\j. fj j x))) /\
        cbd_annihilated_by l a ph /\
        x IN group_carrier(general_linear_group(adele_ring l))
        ==> ?bd. !y. y IN s0
                     ==> norm(Cx(inv(cbd_central_volume l nuz omega alpha
                                       beta)) *
                              cbd_kernel l nuz omega xc ph x
                                (sigma_adelic_act l sg y) *
                              Cx(idele_norm l
                                   (ring_matrix_det (adele_ring l) y)
                                 rpow md)) <= bd /\
                         norm(Cx(inv(cbd_central_volume l nuz omega alpha
                                       beta)) *
                              cbd_kernel l nuz omega xc ph y
                                (sigma_adelic_act l sg x) *
                              Cx(idele_norm l
                                   (ring_matrix_det (adele_ring l) x)
                                 rpow md)) <= bd`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz;
                 stftk_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `&0 < idele_norm (l:B ring)
           (ring_matrix_det (adele_ring l) (x:stftk_ad^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_s0; stftk_nuz; stftk_omega; stftk_xc; `md:real`; `a:B`;
    stftk_fn "ph";
    `min alpha (idele_norm (l:B ring)
                  (ring_matrix_det (adele_ring l) (x:stftk_ad^2^2)))`;
    `max beta (idele_norm (l:B ring)
                 (ring_matrix_det (adele_ring l) (x:stftk_ad^2^2)))`]
   STFTK_KC_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN
  DISCH_THEN(LABEL_TAC "bd") THEN
  X_GEN_TAC (stftk_pt "y") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:stftk_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring))) /\
    alpha <= idele_norm l (ring_matrix_det (adele_ring l) y) /\
    idele_norm l (ring_matrix_det (adele_ring l) y) <= beta`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `min alpha (idele_norm (l:B ring)
                 (ring_matrix_det (adele_ring l) (x:stftk_ad^2^2))) <=
    idele_norm l (ring_matrix_det (adele_ring l) x) /\
    idele_norm l (ring_matrix_det (adele_ring l) x) <=
    max beta (idele_norm l (ring_matrix_det (adele_ring l) x)) /\
    min alpha (idele_norm l (ring_matrix_det (adele_ring l) x)) <=
    idele_norm l (ring_matrix_det (adele_ring l) (y:stftk_ad^2^2)) /\
    idele_norm l (ring_matrix_det (adele_ring l) y) <=
    max beta (idele_norm l (ring_matrix_det (adele_ring l) x))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `alpha <= t /\ t <= beta
      ==> min alpha n <= n /\ n <= max beta n /\
          min alpha n <= t /\ t <= max beta n`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* On G x G the twisted kernel is KC ...                                     *)
(* ------------------------------------------------------------------------- *)

let STFTK_KTW_EQ = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta nuz omega xc md
    (ph:stftk_ad^2^2->complex) x y.
        cbd_cyclic_extension (k,l) h sg /\
        x IN group_carrier(general_linear_group(adele_ring l)) /\
        y IN group_carrier(general_linear_group(adele_ring l))
        ==> cbd_weighted_kernel l nuz omega alpha beta xc md ph
              (x,sigma_adelic_act l sg y) =
            Cx(inv(cbd_central_volume l nuz omega alpha beta)) *
            cbd_kernel l nuz omega xc ph x (sigma_adelic_act l sg y) *
            Cx(idele_norm l (ring_matrix_det (adele_ring l) y) rpow md)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_weighted_kernel] THEN
  STFTK_ACTION_TAC (stftk_pt "y") THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ... and the adjoint kernel is the conjugate of KC at the swapped pair     *)
(* (GPS_KERNEL_FLAT at (sg x, y)).                                           *)
(* ------------------------------------------------------------------------- *)

let STFTK_KTWA_EQ = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md
    (ph:stftk_ad^2^2->complex) x y.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\ has_modulus l xc md /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) ph /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring l) (adele_topology l))
                cpt /\
               !pt. ~(pt IN cpt) ==> ph pt = Cx(&0)) /\
        x IN group_carrier(general_linear_group(adele_ring l)) /\
        y IN group_carrier(general_linear_group(adele_ring l))
        ==> cbd_weighted_kernel l nuz omega alpha beta xc md
              (spectrum_flat l md ph) (sigma_adelic_act l sg x,y) =
            cnj(Cx(inv(cbd_central_volume l nuz omega alpha beta)) *
                cbd_kernel l nuz omega xc ph y (sigma_adelic_act l sg x) *
                Cx(idele_norm l (ring_matrix_det (adele_ring l) x) rpow md))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  STFTK_ACTION_TAC (stftk_pt "x") THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[cbd_weighted_kernel; CNJ_MUL; CNJ_CX] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz; stftk_omega;
    stftk_xc; `md:real`; stftk_fn "ph";
    `sigma_adelic_act (l:B ring) sg (x:stftk_ad^2^2)`; stftk_pt "y"]
   GPS_KERNEL_FLAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The untwisted kernel KW(f) of an annihilated finite sum of factorizable   *)
(* test functions is square integrable on the product (the first clause of   *)
(* STF_OPERATOR_KERNEL of FLT/cbd_stf_operator.ml, here without the          *)
(* modulus and the positive volume; used for the diagonal below): on G x G   *)
(* it is the continuous function VOL^-1 * KER(f,x,y) * |det y|^md, bounded   *)
(* on s0 x s0 by GPS_KERNEL_BAND_BOUND.                                      *)
(* ------------------------------------------------------------------------- *)

let STFTK_KW_L2_PROD = prove
 (`!(l:B ring) alpha beta s0 nuz omega xc md a (f:stftk_ad^2^2->complex).
        number_field l /\ cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\
        (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn l (fj j)) /\
                      f = (\x. vsum {j | j < m} (\j. fj j x))) /\
        cbd_annihilated_by l a f
        ==> cbd_weighted_kernel l nuz omega alpha beta xc md f IN
            measure_lp
             (prod_measure (weighted_measure l s0 md)
                           (weighted_measure l s0 md)) (&2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`l:B ring`; stftk_fn "f"] GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz;
                 stftk_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz; stftk_omega;
    stftk_xc; `a:B`; stftk_fn "f"; `alpha:real`; `beta:real`]
   GPS_KERNEL_BAND_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "bd"))] THEN
  MATCH_MP_TAC MEASURE_LP_EQ_ON THEN
  EXISTS_TAC
   `\p:stftk_ad^2^2#stftk_ad^2^2.
       Cx(inv(cbd_central_volume (l:B ring) nuz omega alpha beta)) *
       cbd_kernel l nuz omega xc f (FST p) (SND p) *
       Cx(idele_norm l (ring_matrix_det (adele_ring l) (SND p)) rpow md)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFOP_L2_PROD_BOUNDED THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`;
      `abs(inv(cbd_central_volume (l:B ring) nuz omega alpha beta)) *
       abs bd * (alpha rpow md + beta rpow md)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz;
          stftk_omega; stftk_xc; stftk_fn "f"] GPS_KERNEL_CONTINUOUS) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC STFOP_WEIGHT_CONTINUOUS THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [stftk_pt "x"; stftk_pt "y"] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[NORM_POS_LE; REAL_ABS_POS] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN
        USE_THEN "bd" MATCH_MP_TAC THEN STFTK_SUBSET_TAC;
        MP_TAC(ISPECL
         [`alpha:real`; `beta:real`;
          `idele_norm (l:B ring)
             (ring_matrix_det (adele_ring l) (y:stftk_ad^2^2))`; `md:real`]
         RPOW_SLAB_BOUNDS) THEN
        ASM_SIMP_TAC[] THEN REAL_ARITH_TAC]];
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
                    cbd_weighted_kernel] THEN
    MAP_EVERY X_GEN_TAC [stftk_pt "x"; stftk_pt "y"] THEN STRIP_TAC THEN
    STFTK_SUBSET_TAC]);;

(* ========================================================================= *)
(* STF_TWISTED_KERNEL, clause by clause. The statement is                    *)
(*   !k l h sg alpha beta s0 nuz omega xc md a ph. HYP ==> C1 /\ ... /\ C7   *)
(* with HYP: the cyclic extension, the measure data, the Hecke character xc  *)
(* with modulus md, invariant under sg, the positive central volume, ph a    *)
(* finite sum of factorizable test functions, annihilated by a. Each clause  *)
(* Ci is proved under HYP as a lemma of its own; the clauses are cut out of  *)
(* the interface term (beta-normalized), so that the lemmas fit it exactly:  *)
(*   C1  KTW IN L2(WM x WM)          C2  all rows of KTW IN L2(WM)           *)
(*   C3  KTWA IN L2(WM x WM)         C4  all rows of KTWA IN L2(WM)          *)
(*   C5, C6  the integral operators of KTW, KTWA map L2(WM) into the         *)
(*           continuous members       C7  they are adjoint to each other     *)
(* (KTW = \p. KW(ph)(FST p, sg(SND p)), KTWA = \p. if FST p IN G then        *)
(* KW(flat ph)(sg(FST p), SND p) else 0, WM = weighted_measure l s0 md).     *)
(* ========================================================================= *)

let stftk_kernel_tm =
 `!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a
     (ph:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2->complex)).
    cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data l alpha beta s0 nuz
        omega /\ hecke_character l xc /\
    has_modulus l xc md /\ (!z. ring_unit (adele_ring l) z ==>
        xc(adele_transport (l,l) sg z) = xc z) /\ &0 < (cbd_central_volume l
        nuz omega alpha beta) /\ (?(m:num) fj. (!j. j < m ==>
        is_factorizable_test_fn l (fj j)) /\ ph = (\x. vsum {j | j < m} (\j.
        fj j x))) /\
    cbd_annihilated_by l a ph
    ==> (\p. (cbd_weighted_kernel l nuz omega alpha beta xc md ph) (FST p,
        sigma_adelic_act l sg (SND p))) IN measure_lp (prod_measure
        (weighted_measure l s0 md) (weighted_measure l s0 md)) (&2) /\
        (!x. (\y. (\p. (cbd_weighted_kernel l nuz omega alpha beta xc md ph)
            (FST p, sigma_adelic_act l sg (SND p))) (x,y)) IN measure_lp
            (weighted_measure l s0 md) (&2)) /\
        (\p. if FST p IN group_carrier(general_linear_group(adele_ring l))
            then (cbd_weighted_kernel l nuz omega alpha beta xc md
            (spectrum_flat l md ph)) (sigma_adelic_act l sg (FST p), SND p)
            else Cx(&0)) IN measure_lp (prod_measure (weighted_measure l s0
            md) (weighted_measure l s0 md)) (&2) /\
        (!x. (\y. (\p. if FST p IN
            group_carrier(general_linear_group(adele_ring l)) then
            (cbd_weighted_kernel l nuz omega alpha beta xc md (spectrum_flat
            l md ph)) (sigma_adelic_act l sg (FST p), SND p) else Cx(&0))
            (x,y)) IN measure_lp (weighted_measure l s0 md) (&2)) /\
        (!u. u IN measure_lp (weighted_measure l s0 md) (&2)
             ==> integral_operator (weighted_measure l s0 md) (\p.
                 (cbd_weighted_kernel l nuz omega alpha beta xc md ph) (FST
                 p, sigma_adelic_act l sg (SND p))) u IN (cbd_cont_members l
                 s0 xc)) /\
        (!u. u IN measure_lp (weighted_measure l s0 md) (&2)
             ==> integral_operator (weighted_measure l s0 md) (\p. if FST p
                 IN group_carrier(general_linear_group(adele_ring l)) then
                 (cbd_weighted_kernel l nuz omega alpha beta xc md
                 (spectrum_flat l md ph)) (sigma_adelic_act l sg (FST p), SND
                 p) else Cx(&0)) u IN (cbd_cont_members l s0 xc)) /\
        (!u v. u IN measure_lp (weighted_measure l s0 md) (&2) /\ v IN
            measure_lp (weighted_measure l s0 md) (&2)
               ==> measure_integral (weighted_measure l s0 md) (\x.
                   cnj(integral_operator (weighted_measure l s0 md) (\p.
                   (cbd_weighted_kernel l nuz omega alpha beta xc md ph) (FST
                   p, sigma_adelic_act l sg (SND p))) u x) * v x) =
                   measure_integral (weighted_measure l s0 md) (\x. cnj(u x)
                       * integral_operator (weighted_measure l s0 md) (\p. if
                       FST p IN group_carrier(general_linear_group(adele_ring
                       l)) then (cbd_weighted_kernel l nuz omega alpha beta
                       xc md (spectrum_flat l md ph)) (sigma_adelic_act l sg
                       (FST p), SND p) else Cx(&0)) v x))`;;

let stftk_vars,stftk_hyp,stftk_clauses =
  let avs,bod = strip_forall stftk_kernel_tm in
  let hyp,con = dest_imp bod in
  avs,hyp,conjuncts(rand(concl(REWRITE_CONV[] con)));;

let stftk_goal (c:term) = list_mk_forall(stftk_vars,mk_imp(stftk_hyp,c));;
let stftk_ktwa = rand(rator(el 2 stftk_clauses));;
let stftk_wm = `weighted_measure (l:B ring) s0 md`;;

(* The hypotheses as assumptions, with the facts that every clause uses:     *)
(* number_field l and the slab, ph is continuous with compact support, the   *)
(* slab domain (measurable, of finite measure, inside G and inside the       *)
(* band), the weighted measure (carrier s0, finite, sigma-finite), the       *)
(* continuity of KC and of its adjoint.                                      *)

let (STFTK_SETUP_TAC:tactic) =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; stftk_fn "ph"] GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz;
                 stftk_omega] GPSD_SLAB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_s0; stftk_nuz; stftk_omega; stftk_xc; `md:real`; stftk_fn "ph"]
   STFTK_KC_CONTINUOUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [stftk_top; stftk_kc] STFTK_ADJOINT_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* The bound of KC on the band of the slab, labelled "bd".                   *)

let (STFTK_BAND_TAC:tactic) =
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_s0; stftk_nuz; stftk_omega; stftk_xc; `md:real`; `a:B`;
    stftk_fn "ph"; `alpha:real`; `beta:real`] STFTK_KC_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "bd"))];;

(* The bound of KC through a point x of G, labelled "bd".                    *)

let (STFTK_POINT_TAC:tactic) =
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_s0; stftk_nuz; stftk_omega; stftk_xc; `md:real`; `a:B`;
    stftk_fn "ph"; stftk_pt "x"] STFTK_KC_BOUND_POINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `bd:real` (LABEL_TAC "bd"))];;

(* ------------------------------------------------------------------------- *)
(* C1: the twisted kernel is square integrable on the product.               *)
(* ------------------------------------------------------------------------- *)

let STFTK_KTW_L2_PROD = prove
 (stftk_goal (el 0 stftk_clauses),
  STFTK_SETUP_TAC THEN STFTK_BAND_TAC THEN
  MATCH_MP_TAC MEASURE_LP_EQ_ON THEN EXISTS_TAC stftk_kc THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFOP_L2_PROD_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `bd:real`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [stftk_pt "x"; stftk_pt "y"] THEN STRIP_TAC THEN
    USE_THEN "bd" MATCH_MP_TAC THEN STFTK_SUBSET_TAC;
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [stftk_pt "x"; stftk_pt "y"] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC STFTK_KTW_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN STFTK_SUBSET_TAC]);;

(* ------------------------------------------------------------------------- *)
(* C2: every row of the twisted kernel is square integrable.                 *)
(* ------------------------------------------------------------------------- *)

let STFTK_KTW_ROWS = prove
 (stftk_goal (el 1 stftk_clauses),
  STFTK_SETUP_TAC THEN X_GEN_TAC (stftk_pt "x") THEN
  ASM_CASES_TAC
   `(x:stftk_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_weighted_kernel; GSYM COMPLEX_VEC_0;
                    MEASURE_LP_2_ZERO]] THEN
  STFTK_POINT_TAC THEN
  MATCH_MP_TAC MEASURE_LP_EQ_ON THEN
  EXISTS_TAC
   `\y:stftk_ad^2^2.
       Cx(inv(cbd_central_volume (l:B ring) nuz omega alpha beta)) *
       cbd_kernel l nuz omega xc ph x (sigma_adelic_act l sg y) *
       Cx(idele_norm l (ring_matrix_det (adele_ring l) y) rpow md)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFOP_L2_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `bd:real`] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [stftk_top; stftk_kc; stftk_pt "x"]
      GPSD_CONTINUOUS_SLICE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC (stftk_pt "y") THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC STFTK_KTW_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN STFTK_SUBSET_TAC]);;

(* ------------------------------------------------------------------------- *)
(* C3: the adjoint kernel is square integrable on the product.               *)
(* ------------------------------------------------------------------------- *)

let STFTK_KTWA_L2_PROD = prove
 (stftk_goal (el 2 stftk_clauses),
  STFTK_SETUP_TAC THEN STFTK_BAND_TAC THEN
  MATCH_MP_TAC MEASURE_LP_EQ_ON THEN EXISTS_TAC stftk_kca THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFOP_L2_PROD_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `bd:real`] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CNJ] THEN
    MAP_EVERY X_GEN_TAC [stftk_pt "x"; stftk_pt "y"] THEN STRIP_TAC THEN
    USE_THEN "bd" MATCH_MP_TAC THEN STFTK_SUBSET_TAC;
    ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [stftk_pt "x"; stftk_pt "y"] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:stftk_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (l:B ring))) /\
      (y:stftk_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring l))`
    STRIP_ASSUME_TAC THENL [STFTK_SUBSET_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC STFTK_KTWA_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; stftk_s0] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* C4: every row of the adjoint kernel is square integrable.                 *)
(* ------------------------------------------------------------------------- *)

let STFTK_KTWA_ROWS = prove
 (stftk_goal (el 3 stftk_clauses),
  STFTK_SETUP_TAC THEN X_GEN_TAC (stftk_pt "x") THEN
  ASM_CASES_TAC
   `(x:stftk_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))`
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_LP_2_ZERO]] THEN
  ASM_REWRITE_TAC[] THEN STFTK_POINT_TAC THEN
  MATCH_MP_TAC MEASURE_LP_EQ_ON THEN
  EXISTS_TAC
   `\y:stftk_ad^2^2.
       cnj(Cx(inv(cbd_central_volume (l:B ring) nuz omega alpha beta)) *
           cbd_kernel l nuz omega xc ph y (sigma_adelic_act l sg x) *
           Cx(idele_norm l (ring_matrix_det (adele_ring l) x) rpow md))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFOP_L2_BOUNDED THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; `bd:real`] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_CNJ] THEN
    MP_TAC(ISPECL [stftk_top; stftk_kca; stftk_pt "x"]
      GPSD_CONTINUOUS_SLICE) THEN
    ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY];
    ASM_REWRITE_TAC[] THEN X_GEN_TAC (stftk_pt "y") THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC STFTK_KTWA_EQ THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`; stftk_s0] THEN
    ASM_REWRITE_TAC[] THEN STFTK_SUBSET_TAC]);;

(* ------------------------------------------------------------------------- *)
(* C5: the integral operator of the twisted kernel maps L2 into the          *)
(* continuous members. By the change of variable y -> sg y it is the         *)
(* untwisted operator of ph on the slab domain IMAGE sg s0, applied to the   *)
(* transport of u by the inverse generator (STF_OPERATOR_CONT_MEMBER on that *)
(* domain; the continuous members do not depend on the domain).              *)
(* ------------------------------------------------------------------------- *)

let stftk_ut =
 `\y:stftk_ad^2^2.
     (u:stftk_ad^2^2->complex)
     (sigma_adelic_act (l:B ring)
        (group_inv (galois_group (k:A ring,l) h) sg) y)`;;

let stftk_in (x:term) (s:term) =
  mk_comb(mk_comb(mk_const("IN",[type_of x,`:A`]),x),s);;

(* L2 of the weighted measure of the image domain, and the untwisted         *)
(* operator of ph on that domain.                                            *)

let stftk_l2s1 =
 `measure_lp
   (weighted_measure (l:B ring)
     (IMAGE (sigma_adelic_act l sg) (s0:stftk_ad^2^2->bool)) md) (&2)
  :(stftk_ad^2^2->complex)->bool`;;

let stftk_op1 =
 `integral_operator
   (weighted_measure (l:B ring)
     (IMAGE (sigma_adelic_act l sg) (s0:stftk_ad^2^2->bool)) md)
   (cbd_weighted_kernel l nuz omega alpha beta xc md ph)
  :(stftk_ad^2^2->complex)->stftk_ad^2^2->complex`;;

let STFTK_KTW_OPERATOR_MEMBER = prove
 (stftk_goal (el 4 stftk_clauses),
  STFTK_SETUP_TAC THEN X_GEN_TAC (stftk_fn "u") THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftk_s0] STFTW_SIGMA_DOMAIN_GL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN (stftk_in stftk_ut stftk_l2s1) ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                   `beta:real`; stftk_s0; `md:real`; stftk_ut]
      STFTK_SIGMA_WEIGHTED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MEASURE_LP_EQ_ON THEN EXISTS_TAC (stftk_fn "u") THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC (stftk_pt "y") THEN DISCH_TAC THEN
    STFTK_ACTION_TAC (stftk_pt "y") THEN
    ANTS_TAC THENL [STFTK_SUBSET_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    SUBGOAL_THEN (mk_eq(rand(rator w),mk_comb(stftk_op1,stftk_ut)))
    SUBST1_TAC) THENL
   [REWRITE_TAC[integral_operator; FUN_EQ_THM] THEN
    X_GEN_TAC (stftk_pt "x") THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                   `beta:real`; stftk_s0; `md:real`;
      `\y:stftk_ad^2^2.
          cbd_weighted_kernel (l:B ring) nuz omega alpha beta xc md ph (x,y) *
          (u:stftk_ad^2^2->complex)
          (sigma_adelic_act l (group_inv (galois_group (k:A ring,l) h) sg)
             y)`]
      STFTK_SIGMA_WEIGHTED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC (stftk_pt "y") THEN DISCH_TAC THEN
    STFTK_ACTION_TAC (stftk_pt "y") THEN
    ANTS_TAC THENL [STFTK_SUBSET_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0;
                 `alpha:real`; `beta:real`; stftk_s1; stftk_xc]
    STFTK_CONT_MEMBERS_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftk_s1; stftk_nuz; stftk_omega;
    stftk_xc; `md:real`; `a:B`; stftk_fn "ph"] STF_OPERATOR_CONT_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[cbd_measure_data]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* C6: the integral operator of the adjoint kernel maps L2 into the          *)
(* continuous members: it is the transport by sg of the untwisted operator   *)
(* of flat ph (STF_OPERATOR_CONT_MEMBER, STF_SIGMA_CONT_MEMBER).             *)
(* ------------------------------------------------------------------------- *)

let stftk_kwf =
 `cbd_weighted_kernel (l:B ring) nuz omega alpha beta xc md
    (spectrum_flat l md ph)`;;

let stftk_vf =
 `integral_operator (weighted_measure (l:B ring) s0 md)
    (cbd_weighted_kernel l nuz omega alpha beta xc md
       (spectrum_flat l md ph))
    (u:stftk_ad^2^2->complex)`;;

let STFTK_KTWA_OPERATOR_MEMBER = prove
 (stftk_goal (el 5 stftk_clauses),
  STFTK_SETUP_TAC THEN X_GEN_TAC (stftk_fn "u") THEN DISCH_TAC THEN
  REWRITE_TAC[ISPECL [`l:B ring`; `sg:B->B`; stftk_wm; stftk_kwf;
                      stftk_fn "u"] STFTW_CUT_KERNEL_OPERATOR] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz; stftk_omega;
    stftk_xc; `md:real`; `a:B`; stftk_fn "ph"] STF_OPERATOR_CONT_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC (stftk_fn "u") o CONJUNCT2) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_s0; stftk_xc; `md:real`;
    stftk_vf; stftk_vf] STF_SIGMA_CONT_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

(* ------------------------------------------------------------------------- *)
(* C7: the two operators are adjoint to each other                           *)
(* (INTEGRAL_OPERATOR_ADJOINT of FLT/cbd_hs_kernel.ml at the adjoint         *)
(* kernel; on s0 x s0 the conjugate of KTWA at the swapped pair is KTW).     *)
(* ------------------------------------------------------------------------- *)

let STFTK_KTW_ADJOINT = prove
 (stftk_goal (el 6 stftk_clauses),
  STFTK_SETUP_TAC THEN
  MAP_EVERY X_GEN_TAC [stftk_fn "u"; stftk_fn "v"] THEN STRIP_TAC THEN
  MP_TAC(SPECL stftk_vars STFTK_KTWA_L2_PROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [stftk_wm; stftk_wm; stftk_ktwa; stftk_fn "v"; stftk_fn "u"]
    INTEGRAL_OPERATOR_ADJOINT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stftk_pt "y") THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[integral_operator] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stftk_pt "x") THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(x:stftk_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring))) /\
    (y:stftk_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring l))`
  STRIP_ASSUME_TAC THENL [STFTK_SUBSET_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_nuz; stftk_omega; stftk_xc; `md:real`; stftk_fn "ph";
    stftk_pt "y"; stftk_pt "x"] STFTK_KTW_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_s0; stftk_nuz; stftk_omega; stftk_xc; `md:real`; stftk_fn "ph";
    stftk_pt "x"; stftk_pt "y"] STFTK_KTWA_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CNJ_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* STF_TWISTED_KERNEL: the seven clauses.                                    *)
(* ------------------------------------------------------------------------- *)

let STF_TWISTED_KERNEL = prove
 (stftk_kernel_tm,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP STFTK_KTW_L2_PROD);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP STFTK_KTW_ROWS);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP STFTK_KTWA_L2_PROD);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP STFTK_KTWA_ROWS);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP STFTK_KTW_OPERATOR_MEMBER);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP STFTK_KTWA_OPERATOR_MEMBER);
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP STFTK_KTW_ADJOINT)]);;

(* ========================================================================= *)
(* STF_TWISTED_DIAGONAL: the trace of R(ph1) composed with the twisted       *)
(* operator of ph2.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inner integral: for x in G the integral over the weighted measure of  *)
(* y |-> KW(ph1)(x,y) * KW(ph2)(y, sg x) is the kernel of the convolution at *)
(* (x, sg x), up to the weight of x and the central volume (the weights of y *)
(* cancel; GPS_KERNEL_COMPOSE at (x, sg x)).                                 *)
(* ------------------------------------------------------------------------- *)

let STFTK_DIAGONAL_INNER = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md
    (ph1:stftk_ad^2^2->complex) (ph2:stftk_ad^2^2->complex) x.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\
        &0 < cbd_central_volume l nuz omega alpha beta /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) ph1 /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring l) (adele_topology l))
                cpt /\
               !pt. ~(pt IN cpt) ==> ph1 pt = Cx(&0)) /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) ph2 /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring l) (adele_topology l))
                cpt /\
               !pt. ~(pt IN cpt) ==> ph2 pt = Cx(&0)) /\
        x IN group_carrier(general_linear_group(adele_ring l))
        ==> measure_integral (weighted_measure l s0 md)
              (\y. cbd_weighted_kernel l nuz omega alpha beta xc md ph1
                     (x,y) *
                   cbd_weighted_kernel l nuz omega alpha beta xc md ph2
                     (y,sigma_adelic_act l sg x)) =
            Cx(inv(cbd_central_volume l nuz omega alpha beta)) *
            Cx(idele_norm l (ring_matrix_det (adele_ring l) x) rpow md) *
            cbd_kernel l nuz omega xc (cbd_convolution l ph1 ph2) x
              (sigma_adelic_act l sg x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  STFTK_ACTION_TAC (stftk_pt "x") THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(last(CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`;
    `\y:stftk_ad^2^2.
        cbd_weighted_kernel (l:B ring) nuz omega alpha beta xc md ph1 (x,y) *
        cbd_weighted_kernel l nuz omega alpha beta xc md ph2
          (y,sigma_adelic_act l sg x)`] GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   (mk_comb(mk_comb(
     `measure_integral:(stftk_ad^2^2)measure_space->
                       (stftk_ad^2^2->complex)->complex`,stftk_m0),
    `\y:stftk_ad^2^2.
        (Cx(inv(cbd_central_volume (l:B ring) nuz omega alpha beta)) *
         Cx(inv(cbd_central_volume l nuz omega alpha beta)) *
         Cx(idele_norm l (ring_matrix_det (adele_ring l) (x:stftk_ad^2^2))
            rpow md)) *
        (cbd_kernel l nuz omega xc ph1 x y *
         cbd_kernel l nuz omega xc ph2 y (sigma_adelic_act l sg x))`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC (stftk_pt "y") THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(y:stftk_ad^2^2) IN
      group_carrier(general_linear_group(adele_ring (l:B ring)))`
    ASSUME_TAC THENL [STFTK_SUBSET_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[cbd_weighted_kernel] THEN
    MP_TAC(ISPECL
     [`idele_norm (l:B ring)
         (ring_matrix_det (adele_ring l) (y:stftk_ad^2^2))`; `md:real`]
     STFOP_WEIGHT_CANCEL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz; stftk_omega;
    stftk_xc; stftk_fn "ph1"; stftk_fn "ph2"; stftk_pt "x";
    `sigma_adelic_act (l:B ring) sg (x:stftk_ad^2^2)`]
   GPS_KERNEL_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPEC `cbd_central_volume (l:B ring) nuz omega alpha beta`
    STFOP_INV_CANCEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* STF_TWISTED_DIAGONAL: INTEGRAL_OPERATOR_TRACE_PRODUCT of                  *)
(* FLT/cbd_hs_trace.ml at the kernels KW(ph1) (STFTK_KW_L2_PROD) and         *)
(* KTW(ph2) (clause C1), then the iterated integral by GPS_WEIGHTED_INTEGRAL *)
(* and the inner integral above.                                             *)
(* ------------------------------------------------------------------------- *)

let STF_TWISTED_DIAGONAL = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a a'
   (ph1:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
       bool)->bool))^2^2->complex))
       (ph2:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
       bool)->bool))^2^2->complex)) bas.
    cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data l alpha beta s0 nuz
        omega /\ hecke_character l xc /\
    has_modulus l xc md /\ (!z. ring_unit (adele_ring l) z ==>
        xc(adele_transport (l,l) sg z) = xc z) /\ &0 < (cbd_central_volume l
        nuz omega alpha beta) /\
    (?(m:num) fj. (!j. j < m ==> is_factorizable_test_fn l (fj j)) /\ ph1 =
        (\x. vsum {j | j < m} (\j. fj j x))) /\ (?(m:num) fj. (!j. j < m ==>
        is_factorizable_test_fn l (fj j)) /\ ph2 = (\x. vsum {j | j < m} (\j.
        fj j x))) /\
    cbd_annihilated_by l a ph1 /\ cbd_annihilated_by l a' ph2 /\
    bas SUBSET (cbd_cont_members l s0 xc) /\ ips_orthonormal (\u v.
        measure_integral (weighted_measure l s0 md) (\x. cnj(u x) * v x)) bas
        /\
    (!x. (\y. cnj((\p. (cbd_weighted_kernel l nuz omega alpha beta xc md ph2)
        (FST p, sigma_adelic_act l sg (SND p))) (x,y))) IN
         ips_closure (measure_lp (weighted_measure l s0 md) (&2)) (\u v.
             measure_integral (weighted_measure l s0 md) (\x. cnj(u x) * v
             x)) (ips_span bas))
    ==> ((\e. measure_integral (weighted_measure l s0 md) (\x. cnj(e x) *
        (integral_operator (weighted_measure l s0 md) (cbd_weighted_kernel l
        nuz omega alpha beta xc md ph1)) (integral_operator (weighted_measure
        l s0 md) (\p. (cbd_weighted_kernel l nuz omega alpha beta xc md ph2)
        (FST p, sigma_adelic_act l sg (SND p))) e) x))
         family_sums
         (Cx(inv((cbd_central_volume l nuz omega alpha beta))) *
          measure_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring l)) (general_linear_topology
              (adele_ring l) (adele_topology l)) m) s0)
            (\x. (cbd_kernel l nuz omega xc (cbd_convolution l ph1 ph2) x
                (sigma_adelic_act l sg x))))) bas`,
  REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; stftk_fn "ph1"] GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:B ring`; stftk_fn "ph2"] GPSD_FACTORIZABLE_SUM_CC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz; stftk_omega;
    stftk_xc; `md:real`; `a:B`; stftk_fn "ph1"] STFTK_KW_L2_PROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_s0; stftk_nuz; stftk_omega; stftk_xc; `md:real`; `a':B`;
    stftk_fn "ph2"] STFTK_KTW_L2_PROD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(bas:(stftk_ad^2^2->complex)->bool) SUBSET
    measure_lp (weighted_measure (l:B ring) s0 md) (&2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `cbd_cont_members (l:B ring) s0 xc` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_xc;
                   `md:real`] GPS_CONT_MEMBERS_SUBSPACE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`weighted_measure (l:B ring) s0 md`; `weighted_measure (l:B ring) s0 md`;
    `cbd_weighted_kernel (l:B ring) nuz omega alpha beta xc md ph1`;
    `\p:stftk_ad^2^2#stftk_ad^2^2.
        cbd_weighted_kernel (l:B ring) nuz omega alpha beta xc md ph2
          (FST p,sigma_adelic_act l sg (SND p))`;
    `bas:(stftk_ad^2^2->complex)->bool`]
   INTEGRAL_OPERATOR_TRACE_PRODUCT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `md:real`;
    `\x:stftk_ad^2^2.
        measure_integral (weighted_measure (l:B ring) s0 md)
          (\y. cbd_weighted_kernel l nuz omega alpha beta xc md ph1 (x,y) *
               cbd_weighted_kernel l nuz omega alpha beta xc md ph2
                 (y,sigma_adelic_act l sg x))`] GPS_WEIGHTED_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stftk_pt "x") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:stftk_ad^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))`
  ASSUME_TAC THENL [STFTK_SUBSET_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftk_s0; stftk_nuz; stftk_omega; stftk_xc; `md:real`; stftk_fn "ph1";
    stftk_fn "ph2"; stftk_pt "x"] STFTK_DIAGONAL_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`idele_norm (l:B ring)
       (ring_matrix_det (adele_ring l) (x:stftk_ad^2^2))`; `md:real`]
   STFOP_WEIGHT_CANCEL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GPSK_ADET_POS THEN ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* STF_TWISTED_ELLIPTIC_DIAGONAL: for a test function whose twisted kernel   *)
(* has only terms in the twisted elliptic set, the twisted elliptic side is  *)
(* the integral of the kernel with central character at (x, sg x).           *)
(* ========================================================================= *)

let stftk_tr = `adele_transport (l:B ring,l) sg:stftk_ad->stftk_ad`;;
let stftk_tri =
 `adele_transport (l:B ring,l) (group_inv (galois_group (k:A ring,l) h) sg)
  :stftk_ad->stftk_ad`;;
let stftk_om1 =
 `IMAGE (adele_transport (l:B ring,l) sg) (omega:stftk_ad->bool)`;;
let stftk_ell = `cbd_twisted_elliptic_set (k:A ring,l:B ring) h sg`;;

(* ------------------------------------------------------------------------- *)
(* The inner integrals agree at every x of G: at (x, sg(z.x)) the kernel is  *)
(* its part over the twisted elliptic set (the rest vanishes by hypothesis;  *)
(* the sum is finite); sg(z.x) = (sg z).(sg x) and xc(sg z) = xc z; the      *)
(* change of variable z -> sg z maps omega to another fundamental domain of  *)
(* the ideles modulo the principal ideles (STF_SIGMA_DOMAIN), and the kernel *)
(* with central character does not depend on that domain (GPS_KERNEL_OMEGA). *)
(* ------------------------------------------------------------------------- *)

let STFTK_ELLIPTIC_INNER = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc
    (ph:stftk_ad^2^2->complex) x.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) ph /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring l) (adele_topology l))
                cpt /\
               !pt. ~(pt IN cpt) ==> ph pt = Cx(&0)) /\
        cbd_twisted_elliptic_only (k,l) h sg ph /\
        x IN group_carrier(general_linear_group(adele_ring l))
        ==> measure_integral (restrict_measure nuz omega)
              (\z. xc z *
                   adelic_kernel_on l (cbd_twisted_elliptic_set (k,l) h sg)
                     ph x
                     (sigma_adelic_act l sg
                        (ring_matrix_mul (adele_ring l)
                           (ring_matrix_scalar (adele_ring l) z) x))) =
            cbd_kernel l nuz omega xc ph x (sigma_adelic_act l sg x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP STFTW_HAAR_CARRIER) THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz;
                 stftk_omega] GPSD_OMEGA_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  STFTK_ACTION_TAC (stftk_pt "x") THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
                 `beta:real`; stftk_s0; stftk_nuz; stftk_omega]
    STF_SIGMA_DOMAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
             GEN_REWRITE_RULE I [cbd_measure_data]) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; stftk_nuz; stftk_omega;
    stftk_om1; stftk_xc; stftk_fn "ph"; stftk_pt "x";
    `sigma_adelic_act (l:B ring) sg (x:stftk_ad^2^2)`] GPS_KERNEL_OMEGA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cbd_kernel] THEN
  MP_TAC(ISPECL [stftk_nuz; stftk_tr; stftk_tri; stftk_omega]
    RESTRICT_MEASURE_PUSHFORWARD_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      X_GEN_TAC `z:stftk_ad` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                       stftk_pt "x"; stftk_pt "x"; `z:stftk_ad`]
          STF_SIGMA_ACTION) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                       `z:stftk_ad`] ADELE_TRANSPORT_GALOIS_INVERSE) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
          UNDISCH_TAC `cbd_cyclic_extension (k:A ring,l:B ring) h sg` THEN
          SIMP_TAC[cbd_cyclic_extension];
          SIMP_TAC[]]];
      MATCH_MP_TAC STFTW_SIGMA_IDELE_PUSHFORWARD THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [stftk_tr; stftk_om1; `restrict_measure (nuz:(stftk_ad)measure_space)
                                           (omega:stftk_ad->bool)`;
    `\z:stftk_ad.
        (xc:stftk_ad->complex) z *
        adelic_kernel (l:B ring) ph (x:stftk_ad^2^2)
          (ring_matrix_mul (adele_ring l)
             (ring_matrix_scalar (adele_ring l) z)
             (sigma_adelic_act l sg x))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[o_DEF] THEN
  ANTS_TAC THENL
   [SIMP_TAC[FUN_IN_IMAGE]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:stftk_ad` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (l:B ring)) (z:stftk_ad)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `l:B ring` GPSD_GL2_MEMBERS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:stftk_ad` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`;
                 `ring_matrix_scalar (adele_ring (l:B ring)) (z:stftk_ad)
                  :stftk_ad^2^2`; stftk_pt "x"] GPSD_GL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  STFTK_ACTION_TAC
   `ring_matrix_mul (adele_ring (l:B ring))
      (ring_matrix_scalar (adele_ring l) (z:stftk_ad)) (x:stftk_ad^2^2)` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                 `ring_matrix_scalar (adele_ring (l:B ring)) (z:stftk_ad)
                  :stftk_ad^2^2`; stftk_pt "x"; `z:stftk_ad`]
    STF_SIGMA_ACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (l:B ring))
        (ring_matrix_scalar (adele_ring l)
           (adele_transport (l,l) sg (z:stftk_ad)))
        (sigma_adelic_act l sg (x:stftk_ad^2^2)) =
      sigma_adelic_act l sg
        (ring_matrix_mul (adele_ring l)
           (ring_matrix_scalar (adele_ring l) z) x)`
    SUBST1_TAC THENL [REWRITE_TAC[th]; ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`l:B ring`; stftk_fn "ph"; stftk_pt "x";
    `sigma_adelic_act (l:B ring) sg
       (ring_matrix_mul (adele_ring l)
          (ring_matrix_scalar (adele_ring l) (z:stftk_ad))
          (x:stftk_ad^2^2))`] GPSD_KERNEL_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; stftk_ell; stftk_fn "ph"; stftk_pt "x";
    `sigma_adelic_act (l:B ring) sg
       (ring_matrix_mul (adele_ring l)
          (ring_matrix_scalar (adele_ring l) (z:stftk_ad))
          (x:stftk_ad^2^2))`] ADELIC_KERNEL_ON_SPLIT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [stftk_pt "x"; `z:stftk_ad`] o
    GEN_REWRITE_RULE I [cbd_twisted_elliptic_only]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* STF_TWISTED_ELLIPTIC_DIAGONAL.                                            *)
(* ------------------------------------------------------------------------- *)

let STF_TWISTED_ELLIPTIC_DIAGONAL = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc
     (ph:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2->complex)).
    cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data l alpha beta s0 nuz
        omega /\ hecke_character l xc /\
    (!z. ring_unit (adele_ring l) z ==> xc(adele_transport (l,l) sg z) = xc
        z) /\ continuous_map (general_linear_topology (adele_ring l)
        (adele_topology l),euclidean) ph /\ (?cpt. compact_in
        (general_linear_topology (adele_ring l) (adele_topology l)) cpt /\
        !pt. ~(pt IN cpt) ==> ph pt = Cx(&0)) /\ cbd_twisted_elliptic_only
        (k,l) h sg ph
    ==> cbd_twisted_elliptic_side (k,l) h sg s0 nuz omega xc ph =
        measure_integral (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring l)) (general_linear_topology
            (adele_ring l) (adele_topology l)) m) s0) (\x. (cbd_kernel l nuz
            omega xc ph x (sigma_adelic_act l sg x)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftk_s0; `&0`]
    SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  REWRITE_TAC[cbd_twisted_elliptic_side] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC (stftk_pt "x") THEN DISCH_TAC THEN
  MATCH_MP_TAC STFTK_ELLIPTIC_INNER THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`; stftk_s0] THEN
  ASM_REWRITE_TAC[] THEN STFTK_SUBSET_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface, the flag and the type abbreviations.               *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "stftk_ad";;
the_interface := cbd_stf_twisted_kernel_saved_interface;;
type_invention_error := cbd_stf_twisted_kernel_saved_tie;;
