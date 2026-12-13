(* ========================================================================= *)
(* The spectral side of the twisted simple trace formula in class form (the  *)
(* Langlands-Tunnell theorem: cyclic base change for GL2 by a cuspidal       *)
(* simple trace formula).                                                    *)
(*                                                                           *)
(* Setting, as in FLT/cbd_stf_twisted.ml: l over k a cyclic extension        *)
(* of number fields of prime degree, sg a generator of its Galois group, tau *)
(* its inverse; G = GL2 of the adeles of l; the transport of a function v on *)
(* G by an automorphism a is v o (sigma_adelic_act l a) on G and 0           *)
(* elsewhere; s0 a slab fundamental domain, WM its weighted measure; KTW(ph) *)
(* the kernel of the twisted operator (the weighted kernel of ph with sg     *)
(* applied to its second variable), KTWA(ph) its adjoint kernel.             *)
(*                                                                           *)
(* In the order of the file:                                                 *)
(*  - STFTW_TWISTED_OPERATOR_CUT, STFTW_TWISTED_EIGEN: on the continuous     *)
(*    members the twisted operator is R(ph) after the transport by tau, and  *)
(*    that transport maps the eigenvectors of the twisted composite (the     *)
(*    operator of KTWA after the operator of KTW) to eigenvectors of R(flat  *)
(*    ph) R(ph);                                                             *)
(*  - STF_TWISTED_ROWS: the rows of the twisted kernel lie in the closed     *)
(*    span of an orthonormal family that spans the eigenvectors of the       *)
(*    twisted composite (INTEGRAL_OPERATOR_ROWS_IN_EIGENSPAN at the twisted  *)
(*    kernels);                                                              *)
(*  - STFTW_CLASS_TRANSPORT, STFTW_TWISTED_BASIS: the transports by sg of    *)
(*    the members of a class basis of ph are a class basis for the twisted   *)
(*    composite;                                                             *)
(*  - STFTW_TWISTED_CONV_OP, STFTW_CLASS_FINITE_BASIS,                       *)
(*    STFTW_TWISTED_CLASS_MAP, STFTW_TWISTED_LINEAR, STFTW_TWISTED_KILL,     *)
(*    STFTW_TWISTED_CLASS_TRACE: the twisted class trace is the finite sum   *)
(*    over the basis members in the class;                                   *)
(*  - STF_TWISTED_SPECTRAL: the twisted class traces are summable and the    *)
(*    central volume times their sum is the integral over s0 of the kernel   *)
(*    of the convolution of ph1 and ph2 at the points (x, sg x);             *)
(*  - STF_TWISTED: the twisted trace formula (with                           *)
(*    STF_TWISTED_ELLIPTIC_DIAGONAL);                                        *)
(*  - STF_CLASS_TWIST_UNITARY: the transport by tau keeps the pairing on     *)
(*    class spaces.                                                          *)
(* In STF_TWISTED_SPECTRAL and STF_TWISTED the members of sk are prime       *)
(* ideals of the ring of integers of k (the set of the primes of l above     *)
(* them is then stable under the Galois group: STF_PRIMES_ABOVE_STABLE).     *)
(*                                                                           *)
(* It builds on the transports of FLT/cbd_stf_twisted.ml, on                 *)
(* STF_SIGMA_CONT_MEMBER, STF_TWISTED_OPERATOR, STF_ABOVE_TEST_FN            *)
(* (FLT/cbd_stf_twisted_member.ml), STF_TWISTED_KERNEL,                      *)
(* STF_TWISTED_DIAGONAL, STF_TWISTED_ELLIPTIC_DIAGONAL                       *)
(* (FLT/cbd_stf_twisted_kernel.ml), the untwisted operator                   *)
(* (FLT/cbd_stf_operator.ml), STF_STABLE (FLT/cbd_stf_action.ml),            *)
(* the class spaces (FLT/cbd_gps_class.ml, cbd_gps_unit.ml,                  *)
(* cbd_gps_domain.ml), the test functions (FLT/cbd_stf_testfn.ml), the       *)
(* kernel (FLT/cbd_gps_kernel.ml, cbd_gps_kernel_folded.ml), the files       *)
(* on Hilbert spaces and two general lemmas on finite orthonormal spanning   *)
(* sets of FLT/cbd_stf_trace.ml.                                             *)
(*                                                                           *)
(* The file uses ORB_VOLUME (FLT/cbd_orb_characters.ml);                     *)
(* STF_CLASS_ORTHOGONAL, STF_CLASS_BASIS (FLT/cbd_stf_forms.ml).             *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(* ========================================================================= *)

let cbd_stf_twisted_spectral_saved_tie = !type_invention_error;;
(* The needs lines of FLT/cbd_stf_twisted.ml in its order (the first 18      *)
(* are those of FLT/cbd_defs.ml that come before its Fourier file, with      *)
(* FLT/adele_glhaar.ml, which must be loaded before that file), then         *)
(* the files whose theorems are used.                                        *)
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
(* The files on Hilbert spaces: IPS_SPACE_IMP_SEMI_SPACE,                    *)
(* IPS_SPACE_SUBSPACE; IPS_FINITE_DIMENSIONAL_MODULE_BASIS,                  *)
(* IPS_FINITE_DIMENSIONAL_ORTHONORMAL_BASIS, IPS_MODULE_TRACE_ORTHONORMAL;   *)
(* INTEGRAL_OPERATOR_LINEAR.                                                 *)
type_invention_error := false;;
needs "FLT/cbd_hs_inner.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_findim.ml";;
type_invention_error := false;;
needs "FLT/cbd_hs_kernel.ml";;
(* GPS_FLAT_CONTINUOUS_COMPACT; GPS_CONVOLUTION_CONTINUOUS_COMPACT.          *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_kernel_folded.ml";;
(* STF_TEST_FN_CONTINUOUS_COMPACT, STF_TEST_FN_ABOVE_CONTINUOUS_COMPACT,     *)
(* STF_TEST_FN_FACTORIZABLE, STF_CONVOLUTION_CONV_OP,                        *)
(* STF_CONV_OP_CONT_MEMBER.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* GPS_WEIGHTED_INTEGRAL, GPS_WEIGHTED_FINITE, GPS_CONT_MEMBERS_SUBSPACE,    *)
(* GPS_CONT_MEMBERS_IPS_SPACE and the lemma GPSD_CXI_DEFINITE_AE;            *)
(* GPS_UNIT; GPS_CLASS_MEMBER, GPS_CLASS_SUBSPACE, GPS_FINDIM.               *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_unit.ml";;
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* STF_STABLE.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
(* STF_OPERATOR_KERNEL, STF_OPERATOR_CONV_OP, INTEGRAL_OPERATOR_KERNEL_NULL, *)
(* INTEGRAL_OPERATOR_ROWS_IN_EIGENSPAN.                                      *)
type_invention_error := false;;
needs "FLT/cbd_stf_operator.ml";;
(* IPS_ORTHONORMAL_SUBSET_FINITE, IPS_TRACE_ORTHONORMAL_SUBFAMILY (general   *)
(* lemmas on finite orthonormal spanning sets).                              *)
type_invention_error := false;;
needs "FLT/cbd_stf_trace.ml";;
(* The transports; STF_SIGMA_CONT_MEMBER, STF_TWISTED_OPERATOR,              *)
(* STF_ABOVE_TEST_FN; STF_TWISTED_KERNEL, STF_TWISTED_DIAGONAL,              *)
(* STF_TWISTED_ELLIPTIC_DIAGONAL.                                            *)
type_invention_error := false;;
needs "FLT/cbd_stf_twisted.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_twisted_member.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_twisted_kernel.ml";;
(* ORB_VOLUME.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
(* STF_CLASS_ORTHOGONAL, STF_CLASS_BASIS.                                    *)
type_invention_error := false;;
needs "FLT/cbd_stf_forms.ml";;
type_invention_error := true;;

let cbd_stf_twisted_spectral_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* On the continuous members the twisted operator is R(ph) after the         *)
(* transport by the inverse generator (STF_TWISTED_OPERATOR; conv_op sees    *)
(* the values on the group only).                                            *)
(* ------------------------------------------------------------------------- *)

let STFTW_TWISTED_OPERATOR_CUT = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md ph u.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\ has_modulus l xc md /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        &0 < cbd_central_volume l nuz omega alpha beta /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) ph /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring l) (adele_topology l))
                cpt /\
               !pt. ~(pt IN cpt) ==> ph pt = Cx(&0)) /\
        u IN cbd_cont_members l s0 xc
        ==> integral_operator (weighted_measure l s0 md)
              (\p. cbd_weighted_kernel l nuz omega alpha beta xc md ph
                     (FST p,sigma_adelic_act l sg (SND p))) u =
            conv_op l ph
              (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                   then u(sigma_adelic_act l
                            (group_inv (galois_group (k,l) h) sg) x)
                   else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(SPEC_ALL STF_TWISTED_OPERATOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[twisted_conv_op; sigma_section_act_on] THEN
  MATCH_MP_TAC STFTW_CONV_OP_EQ_ON THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted composite S' = (operator of the adjoint kernel) o (twisted    *)
(* operator) and S = R(flat ph) R(ph): the transport by the inverse          *)
(* generator maps the eigenvectors of S' in the continuous members to        *)
(* eigenvectors of S for the same eigenvalue (S' = sg-transport o S o        *)
(* tau-transport on the continuous members).                                 *)
(* ------------------------------------------------------------------------- *)

let STFTW_TWISTED_EIGEN = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md ph lam v.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\ has_modulus l xc md /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        &0 < cbd_central_volume l nuz omega alpha beta /\
        continuous_map
         (general_linear_topology (adele_ring l) (adele_topology l),
          euclidean) ph /\
        (?cpt. compact_in
                (general_linear_topology (adele_ring l) (adele_topology l))
                cpt /\
               !pt. ~(pt IN cpt) ==> ph pt = Cx(&0)) /\
        v IN ips_eigenspace (cbd_cont_members l s0 xc)
               (\u. integral_operator (weighted_measure l s0 md)
                      (\p. if FST p IN
                              group_carrier(general_linear_group(adele_ring l))
                           then cbd_weighted_kernel l nuz omega alpha beta xc
                                  md (spectrum_flat l md ph)
                                  (sigma_adelic_act l sg (FST p),SND p)
                           else Cx(&0))
                      (integral_operator (weighted_measure l s0 md)
                         (\p. cbd_weighted_kernel l nuz omega alpha beta xc md
                                ph (FST p,sigma_adelic_act l sg (SND p)))
                         u)) lam
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then v(sigma_adelic_act l
                          (group_inv (galois_group (k,l) h) sg) x)
                 else Cx(&0)) IN
            ips_eigenspace (cbd_cont_members l s0 xc)
              (\u. integral_operator (weighted_measure l s0 md)
                     (cbd_weighted_kernel l nuz omega alpha beta xc md
                        (spectrum_flat l md ph))
                     (integral_operator (weighted_measure l s0 md)
                        (cbd_weighted_kernel l nuz omega alpha beta xc md ph)
                        u)) lam`,
  let v = stftw_fn "v" and ph = stftw_fn "ph" in
  let w = stftw_cut stftw_tau v in
  let u1 = stftw_convop ph w in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN STFTW_INVERSE_TAC THEN
  FIRST_X_ASSUM(fun th ->
    let th' = REWRITE_RULE[IN_ELIM_THM]
               (GEN_REWRITE_RULE RAND_CONV [ips_eigenspace] th) in
    ASSUME_TAC(CONJUNCT1 th') THEN LABEL_TAC "sv" (CONJUNCT2 th')) THEN
  (* the transport w of v is a continuous member *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; stftw_tau; `alpha:real`; `beta:real`;
    stftw_s0; stftw_xc; `md:real`; v; v] STF_SIGMA_CONT_MEMBER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (* the twisted operator at v is R(ph) w; R(ph) w is a continuous member *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; stftw_xc; `md:real`; ph; v]
    STFTW_TWISTED_OPERATOR_CUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`;
    ph; w] STF_CONV_OP_CONT_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_nuz; stftw_omega;
    stftw_xc; `md:real`; ph; w] STF_OPERATOR_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the flat of ph and its operator at R(ph) w *)
  MP_TAC(ISPECL [`l:B ring`; `md:real`; ph] GPS_FLAT_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_nuz; stftw_omega;
    stftw_xc; `md:real`; mk_comb(`spectrum_flat (l:B ring) md`,ph); u1]
    STF_OPERATOR_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the eigen-equation of v in terms of conv_op *)
  REMOVE_THEN "sv" (MP_TAC o REWRITE_RULE[STFTW_CUT_KERNEL_OPERATOR]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sv") THEN
  REWRITE_TAC[ips_eigenspace; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:(((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))`
  THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "sv" (MP_TAC o C AP_THM
     (mk_comb(mk_comb(`sigma_adelic_act (l:B ring)`,stftw_tau),
       `x:(((B->complex)->complex)#
           ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`))) THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
      `x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
      `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION) THEN
    ASM_REWRITE_TAC[RING_UNIT_1] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[conv_op; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* STF_TWISTED_ROWS: the rows of the twisted kernel lie in the closed span   *)
(* of an orthonormal family of continuous members that spans the             *)
(* eigenvectors of the twisted composite for the eigenvalues other than 0:   *)
(* the general statement INTEGRAL_OPERATOR_ROWS_IN_EIGENSPAN at the twisted  *)
(* kernel and its adjoint kernel (STF_TWISTED_KERNEL).                       *)
(* ------------------------------------------------------------------------- *)

let stftw_ktw =
 `\p. cbd_weighted_kernel (l:B ring) nuz omega alpha beta xc md ph
        (FST p,sigma_adelic_act l sg (SND p))`;;

let stftw_ktwa =
 `\p. if FST p IN group_carrier(general_linear_group(adele_ring (l:B ring)))
      then cbd_weighted_kernel l nuz omega alpha beta xc md
             (spectrum_flat l md ph) (sigma_adelic_act l sg (FST p),SND p)
      else Cx(&0)`;;

let STF_TWISTED_ROWS = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a
     (ph:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2->complex)) bas.
    cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data l alpha beta s0 nuz
        omega /\ hecke_character l xc /\
    has_modulus l xc md /\ (!z. ring_unit (adele_ring l) z ==>
        xc(adele_transport (l,l) sg z) = xc z) /\ &0 < (cbd_central_volume l
        nuz omega alpha beta) /\ (?(m:num) fj. (!j. j < m ==>
        is_factorizable_test_fn l (fj j)) /\ ph = (\x. vsum {j | j < m} (\j.
        fj j x))) /\
    cbd_annihilated_by l a ph /\
    bas SUBSET (cbd_cont_members l s0 xc) /\ ips_orthonormal (\u v.
        measure_integral (weighted_measure l s0 md) (\x. cnj(u x) * v x)) bas
        /\
    (!lam. ~(lam = Cx(&0))
           ==> ips_eigenspace (cbd_cont_members l s0 xc)
                 (\u. integral_operator (weighted_measure l s0 md) (\p. if
                     FST p IN group_carrier(general_linear_group(adele_ring
                     l)) then (cbd_weighted_kernel l nuz omega alpha beta xc
                     md (spectrum_flat l md ph)) (sigma_adelic_act l sg (FST
                     p), SND p) else Cx(&0))
                        (integral_operator (weighted_measure l s0 md) (\p.
                            (cbd_weighted_kernel l nuz omega alpha beta xc md
                            ph) (FST p, sigma_adelic_act l sg (SND p))) u))
                            lam
               SUBSET ips_span bas)
    ==> !x. (\y. cnj((\p. (cbd_weighted_kernel l nuz omega alpha beta xc md
        ph) (FST p, sigma_adelic_act l sg (SND p))) (x,y))) IN
            ips_closure (measure_lp (weighted_measure l s0 md) (&2)) (\u v.
                measure_integral (weighted_measure l s0 md) (\x. cnj(u x) * v
                x)) (ips_span bas)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; stftw_xc; `md:real`; `a:B`;
    stftw_fn "ph"] STF_TWISTED_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`]
    GPS_CONT_MEMBERS_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`weighted_measure (l:B ring) s0 md`; stftw_ktwa; stftw_ktw;
    `cbd_cont_members (l:B ring) s0 xc`;
    `bas:((((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)->bool`]
    INTEGRAL_OPERATOR_ROWS_IN_EIGENSPAN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] GPSD_CXI_DEFINITE_AE) THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The transports by the inverse generator and by the generator map a class  *)
(* space into a class space of the same level and bad set, with the same     *)
(* K-type: STF_SIGMA_CLASS at the generator sg and at the generator tau (the *)
(* hypotheses pass to tau by the lemmas above). The transported tables are   *)
(* read off the statement.                                                   *)
(* ------------------------------------------------------------------------- *)

let stftw_class_inst (sgm:term) =
  ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; sgm; `alpha:real`; `beta:real`;
    stftw_s0; stftw_xc; `s:(B->bool)->bool`; stftw_lev;
    mk_icomb(`FST:C#D->C`,mk_icomb(`FST:C#D->C`,stftw_tb));
    mk_icomb(`FST:C#D->C`,
      mk_icomb(`SND:C#D->D`,mk_icomb(`FST:C#D->C`,stftw_tb)));
    mk_icomb(`SND:C#D->D`,
      mk_icomb(`SND:C#D->D`,mk_icomb(`FST:C#D->C`,stftw_tb)));
    mk_icomb(`FST:C#D->C`,mk_icomb(`SND:C#D->D`,stftw_tb));
    mk_icomb(`SND:C#D->D`,mk_icomb(`SND:C#D->D`,stftw_tb));
    stftw_fn "v"] STF_SIGMA_CLASS;;

let stftw_class_sg = stftw_class_inst `sg:B->B`;;
let stftw_class_tau = stftw_class_inst stftw_tau;;

(* the tables of the transports by tau and by sg                             *)

let stftw_tb1 = rand(rand(snd(dest_imp(concl stftw_class_sg))));;
let stftw_tb2 =
  subst [`sg:B->B`,
         `group_inv (galois_group (k:A ring,l:B ring) h)
            (group_inv (galois_group (k,l) h) sg)`]
    (rand(rand(snd(dest_imp(concl stftw_class_tau)))));;

let STFTW_CLASS_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 xc s lev tb.
        cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
        is_slab_fundamental_domain l alpha beta s0 /\
        hecke_character l xc /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        cbd_level l s lev /\
        (!x. x IN lev ==> sigma_adelic_act l sg x IN lev) /\
        (!pr. pr IN s ==> IMAGE sg pr IN s) /\
        FST(SND tb) IN cbd_ktypes l
        ==> (?tb'. FST(SND tb') = FST(SND tb) /\
                   !v. v IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb
                       ==> (\x. if x IN group_carrier
                                     (general_linear_group(adele_ring l))
                                then v(sigma_adelic_act l
                                        (group_inv (galois_group (k,l) h) sg)
                                        x)
                                else Cx(&0)) IN
                           cbd_class_space l s0 xc lev s (cbd_ktypes l) tb') /\
            (?tb'. FST(SND tb') = FST(SND tb) /\
                   !v. v IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb
                       ==> (\x. if x IN group_carrier
                                     (general_linear_group(adele_ring l))
                                then v(sigma_adelic_act l sg x)
                                else Cx(&0)) IN
                           cbd_class_space l s0 xc lev s (cbd_ktypes l) tb')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN CONJ_TAC THENL
   [EXISTS_TAC stftw_tb1 THEN REWRITE_TAC[FST; SND] THEN
    X_GEN_TAC (stftw_fn "v") THEN DISCH_TAC THEN
    MP_TAC stftw_class_sg THEN REWRITE_TAC[PAIR] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STFTW_INVERSE_TAC THEN
  SUBGOAL_THEN
   `(lev:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool) SUBSET
    group_carrier(general_linear_group(adele_ring (l:B ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cbd_level]) THEN
    REWRITE_TAC[subgroup_of] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; stftw_lev]
    STFTW_LEVEL_STABLE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s:(B->bool)->bool`]
    STFTW_PRIMES_STABLE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC stftw_tb2 THEN REWRITE_TAC[FST; SND] THEN
  X_GEN_TAC (stftw_fn "v") THEN DISCH_TAC THEN
  MP_TAC stftw_class_tau THEN ASM_REWRITE_TAC[PAIR]);;

(* The transport by the generator is injective on the functions that vanish  *)
(* off GL2.                                                                  *)

let STFTW_CUT_INJECTIVE = prove
 (`!(k:A ring) (l:B ring) h sg e e'.
        cbd_cyclic_extension (k,l) h sg /\
        (!x. ~(x IN group_carrier(general_linear_group(adele_ring l)))
             ==> e x = Cx(&0)) /\
        (!x. ~(x IN group_carrier(general_linear_group(adele_ring l)))
             ==> e' x = Cx(&0)) /\
        (\x. if x IN group_carrier(general_linear_group(adele_ring l))
             then e(sigma_adelic_act l sg x) else Cx(&0)) =
        (\x. if x IN group_carrier(general_linear_group(adele_ring l))
             then e'(sigma_adelic_act l sg x) else Cx(&0))
        ==> e = e'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:(((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM
   `sigma_adelic_act (l:B ring) (group_inv (galois_group (k:A ring,l) h) sg)
      (x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)`) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted class basis (statement (i) of the route): the transports by   *)
(* the generator sg of the members of a class basis of ph (STF_CLASS_BASIS)  *)
(* are orthonormal continuous members (STF_SIGMA_CONT_MEMBER), span the      *)
(* eigenvectors of the twisted composite for the eigenvalues other than 0    *)
(* (STFTW_TWISTED_EIGEN) and lie in class spaces (STFTW_CLASS_TRANSPORT).    *)
(* ------------------------------------------------------------------------- *)

let stftw_bas0 =
 `bas0:((((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
       ->bool`;;

let STFTW_TWISTED_BASIS = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a s lev s1 ph.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\ has_modulus l xc md /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        &0 < cbd_central_volume l nuz omega alpha beta /\
        real_infinite_places l = {} /\
        cbd_level l s lev /\
        (!x. x IN lev ==> sigma_adelic_act l sg x IN lev) /\
        (!pr. pr IN s ==> IMAGE sg pr IN s) /\
        cbd_test_fn l (cbd_ktypes l) lev s1 ph /\
        cbd_annihilated l a md ph
        ==> ?bas.
              bas SUBSET cbd_cont_members l s0 xc /\
              ips_orthonormal
                (\u v. measure_integral (weighted_measure l s0 md)
                         (\x. cnj(u x) * v x)) bas /\
              (!lam. ~(lam = Cx(&0))
                     ==> ips_eigenspace (cbd_cont_members l s0 xc)
                           (\u. integral_operator (weighted_measure l s0 md)
                                  (\p. if FST p IN
                                          group_carrier
                                           (general_linear_group(adele_ring l))
                                       then cbd_weighted_kernel l nuz omega
                                              alpha beta xc md
                                              (spectrum_flat l md ph)
                                              (sigma_adelic_act l sg (FST p),
                                               SND p)
                                       else Cx(&0))
                                  (integral_operator
                                     (weighted_measure l s0 md)
                                     (\p. cbd_weighted_kernel l nuz omega
                                            alpha beta xc md ph
                                            (FST p,
                                             sigma_adelic_act l sg (SND p)))
                                     u)) lam
                         SUBSET ips_span bas) /\
              (!e. e IN bas
                   ==> ?tb. FST(SND tb) IN cbd_ktypes l /\
                            e IN cbd_class_space l s0 xc lev s
                                   (cbd_ktypes l) tb)`,
  let ph = stftw_fn "ph" and e = stftw_fn "e" and e' = stftw_fn "e'"
  and v = stftw_fn "v" and u = stftw_fn "u" in
  let w = stftw_cut stftw_tau v in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; stftw_lev; `s1:(B->bool)->bool`; ph]
    STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_nuz; stftw_omega;
    stftw_xc; `md:real`; `a:B`; `s:(B->bool)->bool`; stftw_lev;
    `s1:(B->bool)->bool`; ph] STF_CLASS_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN stftw_bas0 (fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "on" (el 1 ths) THEN
    LABEL_TAC "sp" (el 3 ths) THEN LABEL_TAC "cl" (el 4 ths))) THEN
  SUBGOAL_THEN
   `!e. e IN bas0 ==> e IN cbd_cont_members (l:B ring) s0 xc`
  (LABEL_TAC "mem") THENL
   [FIRST_ASSUM(ACCEPT_TAC o GEN_REWRITE_RULE I [SUBSET]); ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN bas0
        ==> !x. ~(x IN group_carrier
                        (general_linear_group(adele_ring (l:B ring))))
                ==> (e:(((B->complex)->complex)#
                        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                       ->complex) x = Cx(&0)`
  (LABEL_TAC "van") THENL
   [X_GEN_TAC e THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; stftw_s0; stftw_xc; e]
      STFTW_CONT_MEMBER_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN cbd_cont_members (l:B ring) s0 xc /\
          v IN cbd_cont_members l s0 xc
          ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                   then v(sigma_adelic_act l sg x) else Cx(&0)) IN
              cbd_cont_members l s0 xc /\
              measure_integral (weighted_measure l s0 md)
               (\x. cnj(if x IN
                           group_carrier(general_linear_group(adele_ring l))
                        then u(sigma_adelic_act l sg x) else Cx(&0)) *
                    (if x IN group_carrier(general_linear_group(adele_ring l))
                     then v(sigma_adelic_act l sg x) else Cx(&0))) =
              measure_integral (weighted_measure l s0 md)
               (\x. cnj(u x) * v x)`
  (LABEL_TAC "tr") THENL
   [MAP_EVERY X_GEN_TAC [u; v] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
      `beta:real`; stftw_s0; stftw_xc; `md:real`; u; v]
      STF_SIGMA_CONT_MEMBER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   (mk_icomb(mk_icomb(`IMAGE:(C->D)->(C->bool)->D->bool`,
      `\e x. if x IN group_carrier(general_linear_group(adele_ring (l:B ring)))
             then (e:(((B->complex)->complex)#
                      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                     ->complex) (sigma_adelic_act l sg x)
             else Cx(&0)`),stftw_bas0)) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC e THEN DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPECL [e; e]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    REWRITE_TAC[ips_orthonormal; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    X_GEN_TAC e THEN DISCH_TAC THEN X_GEN_TAC e' THEN DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPECL [e; e']) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    USE_THEN "on" (MP_TAC o SPECL [e; e'] o
      GEN_REWRITE_RULE I [ips_orthonormal]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_THEN SUBST1_TAC THEN REFL_TAC; DISCH_TAC] THEN
    MATCH_MP_TAC STFTW_CUT_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `lam:complex` THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC v THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[IN_ELIM_THM] o
      GEN_REWRITE_RULE RAND_CONV [ips_eigenspace]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
      `beta:real`; stftw_s0; stftw_nuz; stftw_omega; stftw_xc; `md:real`;
      ph; `lam:complex`; v] STFTW_TWISTED_EIGEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "sp" (MP_TAC o SPEC `lam:complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SUBSET]] THEN
    DISCH_THEN(MP_TAC o SPEC w) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `sg:B->B`; stftw_bas0; w] STFTW_CUT_SPAN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; v]
      STFTW_CUT_CUT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; stftw_s0; stftw_xc; v]
        STFTW_CONT_MEMBER_FACTS) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[];
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC e THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC e) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `ev:(B->bool)#((B->bool)->complex)#((B->bool)->complex)`
     (X_CHOOSE_THEN `chi:(B->real)->complex^2^2->complex`
     (X_CHOOSE_THEN
       `cht:(((B->complex)->complex)^2^2->complex)->complex`
     (X_CHOOSE_THEN `fa:((B->complex)->complex)^2^2->complex`
       STRIP_ASSUME_TAC)))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
      `beta:real`; stftw_s0; stftw_xc; `s:(B->bool)->bool`; stftw_lev;
      `(ev:(B->bool)#((B->bool)->complex)#((B->bool)->complex)),
       (chi:(B->real)->complex^2^2->complex),
       (cht:(((B->complex)->complex)^2^2->complex)->complex)`]
      STFTW_CLASS_TRANSPORT) THEN
    REWRITE_TAC[FST; SND] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    DISCH_THEN(X_CHOOSE_THEN (mk_var("tb'",type_of stftw_tb))
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC e))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC (mk_var("tb'",type_of stftw_tb)) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE TWISTED CLASS TRACES (statement (iii) of the route), in pieces.       *)
(* First: on the continuous members the twisted operator of a convolution    *)
(* ph1 * ph2 is R(ph1) after the twisted operator of ph2 (as integral        *)
(* operators), and the twisted operator of ph2 has values in the continuous  *)
(* members.                                                                  *)
(* ------------------------------------------------------------------------- *)

let STFTW_TWISTED_CONV_OP = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md ph1 ph2 u.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\ has_modulus l xc md /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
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
        u IN cbd_cont_members l s0 xc
        ==> twisted_conv_op l (group_inv (galois_group (k,l) h) sg)
              (cbd_convolution l ph1 ph2) u =
            integral_operator (weighted_measure l s0 md)
              (cbd_weighted_kernel l nuz omega alpha beta xc md ph1)
              (integral_operator (weighted_measure l s0 md)
                 (\p. cbd_weighted_kernel l nuz omega alpha beta xc md ph2
                        (FST p,sigma_adelic_act l sg (SND p))) u) /\
            integral_operator (weighted_measure l s0 md)
              (\p. cbd_weighted_kernel l nuz omega alpha beta xc md ph2
                     (FST p,sigma_adelic_act l sg (SND p))) u IN
            cbd_cont_members l s0 xc`,
  let u = stftw_fn "u" and ph1 = stftw_fn "ph1" and ph2 = stftw_fn "ph2" in
  let w = stftw_cut stftw_tau u in
  let u2 = stftw_convop ph2 w in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN STFTW_INVERSE_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; stftw_tau; `alpha:real`; `beta:real`;
    stftw_s0; stftw_xc; `md:real`; u; u] STF_SIGMA_CONT_MEMBER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`l:B ring`; stftw_s0; stftw_xc; w]
    STFTW_CONT_MEMBER_FACTS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; stftw_xc; `md:real`; ph2; u]
    STFTW_TWISTED_OPERATOR_CUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`;
    ph2; w] STF_CONV_OP_CONT_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_nuz; stftw_omega;
    stftw_xc; `md:real`; ph1; u2] STF_OPERATOR_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[twisted_conv_op; sigma_section_act_on] THEN
  MP_TAC(ISPECL [`l:B ring`; ph1; ph2; w] STF_CONVOLUTION_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC STFTW_CONV_OP_EQ_ON THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A class of cbd_classes is a class space of a table with a K-type of the   *)
(* family, lies in the continuous members, is an inner product space for the *)
(* pairing of L2 of the weighted measure, and has a finite orthonormal       *)
(* spanning set (GPS_UNIT, GPS_FINDIM and the bridges of the files on        *)
(* Hilbert spaces).                                                          *)
(* ------------------------------------------------------------------------- *)

let STFTW_CLASS_FINITE_BASIS = prove
 (`!(k:A ring) alpha beta s0 xc md s lev W.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev /\
        W IN cbd_classes k s0 xc lev s (cbd_ktypes k)
        ==> W SUBSET cbd_cont_members k s0 xc /\
            ips_space W
             (\u v. measure_integral (weighted_measure k s0 md)
                      (\x. cnj(u x) * v x)) /\
            (?b. FINITE b /\ b SUBSET W /\
                 ips_orthonormal
                  (\u v. measure_integral (weighted_measure k s0 md)
                           (\x. cnj(u x) * v x)) b /\
                 ips_span b = W) /\
            (?tb. FST(SND tb) IN cbd_ktypes k /\
                  W = cbd_class_space k s0 xc lev s (cbd_ktypes k) tb)`,
  let s0 =
   `s0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
  and xc =
   `xc:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`
  and lev =
   `lev:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`
  and ev = `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
  and chi = `chi:(A->real)->complex^2^2->complex`
  and cht = `cht:(((A->complex)->complex)^2^2->complex)->complex`
  and fa = `fa:((A->complex)->complex)^2^2->complex`
  and gf (n:string) =
    mk_var(n,
     `:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`) in
  let tb = mk_pair(ev,mk_pair(chi,cht)) in
  let cls =
    mk_comb(`cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)`,tb)
  and cxi = `cbd_cont_members (k:A ring) s0 xc`
  and ipl =
   `\u v. measure_integral (weighted_measure (k:A ring) s0 md)
            (\x. cnj(u x) * v x)` in
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN ev (X_CHOOSE_THEN chi (X_CHOOSE_THEN cht
   (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> ASSUME_TAC(CONJUNCT2 th) THEN
                SUBST_ALL_TAC(CONJUNCT1 th)))))) THEN
  FIRST_X_ASSUM(MP_TAC o
    REWRITE_RULE[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] o
    check (is_neg o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN (gf "f") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; s0; xc; `md:real`; lev;
    `s:(A->bool)->bool`; ev; chi; cht; gf "f"] GPS_UNIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN fa STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; s0; xc; `md:real`; lev;
    `s:(A->bool)->bool`; ev; chi; cht; fa] GPS_FINDIM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; s0; xc; `s:(A->bool)->bool`; lev; tb]
    GPS_CLASS_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "sub")] THEN
  SUBGOAL_THEN
   `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) (ev,chi,cht) SUBSET
    cbd_cont_members k s0 xc`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC (gf "v") THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; s0; xc; lev; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
      tb; gf "v"] GPS_CLASS_MEMBER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`; s0; xc; `md:real`]
    GPS_CONT_MEMBERS_IPS_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [cxi; ipl; cls] IPS_SPACE_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPEC cls IPS_FINITE_DIMENSIONAL_MODULE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [cls; ipl] IPS_FINITE_DIMENSIONAL_ORTHONORMAL_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC tb THEN ASM_REWRITE_TAC[FST; SND]);;

(* ------------------------------------------------------------------------- *)
(* The twisted operator of ph1 * ph2 maps the class space of a table into    *)
(* ONE class space (of the transported table): transport by the inverse      *)
(* generator (STFTW_CLASS_TRANSPORT), then R(ph2) and R(ph1), which keep     *)
(* class spaces (STF_STABLE).                                                *)
(* ------------------------------------------------------------------------- *)

let STFTW_TWISTED_CLASS_MAP = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 xc md s lev s1 s2 ph1 ph2 tb.
        cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
        is_slab_fundamental_domain l alpha beta s0 /\
        hecke_character l xc /\ has_modulus l xc md /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        cbd_level l s lev /\
        (!x. x IN lev ==> sigma_adelic_act l sg x IN lev) /\
        (!pr. pr IN s ==> IMAGE sg pr IN s) /\
        cbd_test_fn l (cbd_ktypes l) lev s1 ph1 /\
        cbd_test_fn l (cbd_ktypes l) lev s2 ph2 /\
        FST(SND tb) IN cbd_ktypes l
        ==> ?tb'. FST(SND tb') IN cbd_ktypes l /\
                  !u. u IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb
                      ==> twisted_conv_op l
                            (group_inv (galois_group (k,l) h) sg)
                            (cbd_convolution l ph1 ph2) u IN
                          cbd_class_space l s0 xc lev s (cbd_ktypes l) tb'`,
  let u = stftw_fn "u" and ph1 = stftw_fn "ph1" and ph2 = stftw_fn "ph2" in
  let w = stftw_cut stftw_tau u in
  let tb' = mk_var("tb'",type_of stftw_tb) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; stftw_lev; `s1:(B->bool)->bool`;
    ph1] STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; stftw_lev; `s2:(B->bool)->bool`;
    ph2] STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_xc; `s:(B->bool)->bool`; stftw_lev; stftw_tb]
    STFTW_CLASS_TRANSPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  DISCH_THEN(X_CHOOSE_THEN tb'
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ct"))) THEN
  EXISTS_TAC tb' THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC u THEN DISCH_TAC THEN
  USE_THEN "ct" (MP_TAC o SPEC u) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; stftw_s0; stftw_xc; stftw_lev; `s:(B->bool)->bool`;
    `cbd_ktypes (l:B ring)`; tb'; w] GPS_CLASS_MEMBER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`l:B ring`; stftw_s0; stftw_xc; w]
    STFTW_CONT_MEMBER_FACTS) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[twisted_conv_op; sigma_section_act_on] THEN
  SUBGOAL_THEN
   (mk_eq(stftw_convop `cbd_convolution (l:B ring) ph1 ph2`
            (mk_abs(stftw_pt "y",
               mk_comb(u,
                 mk_comb(mk_comb(`sigma_adelic_act (l:B ring)`,stftw_tau),
                         stftw_pt "y")))),
          stftw_convop ph1 (stftw_convop ph2 w)))
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; ph1; ph2; w] STF_CONVOLUTION_CONV_OP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC STFTW_CONV_OP_EQ_ON THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`;
    stftw_lev; `s:(B->bool)->bool`; `s2:(B->bool)->bool`; tb'; ph2; w]
    STF_STABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`;
    stftw_lev; `s:(B->bool)->bool`; `s1:(B->bool)->bool`; tb'; ph1;
    stftw_convop ph2 w] STF_STABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* On the continuous members the twisted operator of ph1 * ph2 is additive   *)
(* and homogeneous: it is a composite of two integral operators whose        *)
(* kernels have all rows in L2 (STF_OPERATOR_KERNEL, STF_TWISTED_KERNEL;     *)
(* INTEGRAL_OPERATOR_LINEAR).                                                *)
(* ------------------------------------------------------------------------- *)

let stftw_op1 =
 `integral_operator (weighted_measure (l:B ring) s0 md)
    (cbd_weighted_kernel l nuz omega alpha beta xc md ph1)`;;

let stftw_tw2 =
 `integral_operator (weighted_measure (l:B ring) s0 md)
    (\p. cbd_weighted_kernel l nuz omega alpha beta xc md ph2
           (FST p,sigma_adelic_act l sg (SND p)))`;;

let stftw_ttw =
 `twisted_conv_op (l:B ring) (group_inv (galois_group (k:A ring,l) h) sg)
    (cbd_convolution l ph1 ph2)`;;

let STFTW_TWISTED_LINEAR = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a1 a2 ph1 ph2.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\ has_modulus l xc md /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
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
        (?(m:num) fj.
            (!j. j < m ==> is_factorizable_test_fn l (fj j)) /\
            ph1 = (\x. vsum {j | j < m} (\j. fj j x))) /\
        (?(m:num) fj.
            (!j. j < m ==> is_factorizable_test_fn l (fj j)) /\
            ph2 = (\x. vsum {j | j < m} (\j. fj j x))) /\
        cbd_annihilated_by l a1 ph1 /\ cbd_annihilated_by l a2 ph2
        ==> (!x y. x IN cbd_cont_members l s0 xc /\
                   y IN cbd_cont_members l s0 xc
                   ==> twisted_conv_op l (group_inv (galois_group (k,l) h) sg)
                         (cbd_convolution l ph1 ph2) (\a. x a + y a) =
                       (\a. twisted_conv_op l
                              (group_inv (galois_group (k,l) h) sg)
                              (cbd_convolution l ph1 ph2) x a +
                            twisted_conv_op l
                              (group_inv (galois_group (k,l) h) sg)
                              (cbd_convolution l ph1 ph2) y a)) /\
            (!c x. x IN cbd_cont_members l s0 xc
                   ==> twisted_conv_op l (group_inv (galois_group (k,l) h) sg)
                         (cbd_convolution l ph1 ph2) (\a. c * x a) =
                       (\a. c * twisted_conv_op l
                                  (group_inv (galois_group (k,l) h) sg)
                                  (cbd_convolution l ph1 ph2) x a))`,
  let x = stftw_fn "x" and y = stftw_fn "y" and z = stftw_fn "z"
  and ph1 = stftw_fn "ph1" and ph2 = stftw_fn "ph2" in
  let cxi = `cbd_cont_members (l:B ring) s0 xc`
  and wm = `weighted_measure (l:B ring) s0 md` in
  let kw1 = rand stftw_op1 and ktw2 = rand stftw_tw2 in
  let f1 =
    mk_forall(z,mk_imp(stftw_in z cxi,
      mk_conj(mk_eq(mk_comb(stftw_ttw,z),
                    mk_comb(stftw_op1,mk_comb(stftw_tw2,z))),
              stftw_in (mk_comb(stftw_tw2,z)) cxi))) in
  let f1_tac t =
    USE_THEN "f1" (MP_TAC o SPEC t) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  SUBGOAL_THEN f1 (LABEL_TAC "f1") THENL
   [X_GEN_TAC z THEN DISCH_TAC THEN
    MATCH_MP_TAC STFTW_TWISTED_CONV_OP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`]
    GPS_CONT_MEMBERS_SUBSPACE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sub"))] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_nuz; stftw_omega;
    stftw_xc; `md:real`; `a1:B`; ph1] STF_OPERATOR_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      let th' = MATCH_MP (ISPECL [wm; kw1] INTEGRAL_OPERATOR_LINEAR)
                         (CONJUNCT1(CONJUNCT2 th)) in
      LABEL_TAC "op_add" (CONJUNCT1 th') THEN
      LABEL_TAC "op_mul" (CONJUNCT2 th'))] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; stftw_xc; `md:real`; `a2:B`; ph2]
    STF_TWISTED_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      let th' = MATCH_MP (ISPECL [wm; ktw2] INTEGRAL_OPERATOR_LINEAR)
                         (CONJUNCT1(CONJUNCT2 th)) in
      LABEL_TAC "tw_add" (CONJUNCT1 th') THEN
      LABEL_TAC "tw_mul" (CONJUNCT2 th'))] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [x; y] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (stftw_in
       `\a. (x:(((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
               ->complex) a + y a` cxi)
    ASSUME_TAC THENL
     [USE_THEN "sub" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    f1_tac x THEN f1_tac y THEN
    f1_tac `\a. (x:(((B->complex)->complex)#
                    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                   ->complex) a + y a` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "tw_add" (MP_TAC o SPECL [x; y]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN STFTW_IN_SUBSET_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "op_add" (MP_TAC o SPECL
      [mk_comb(stftw_tw2,x); mk_comb(stftw_tw2,y)]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN STFTW_IN_SUBSET_TAC; DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`c:complex`; x] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (stftw_in
       `\a. (c:complex) *
            (x:(((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
               ->complex) a` cxi)
    ASSUME_TAC THENL
     [USE_THEN "sub" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    f1_tac x THEN
    f1_tac `\a. (c:complex) *
                (x:(((B->complex)->complex)#
                    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                   ->complex) a` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "tw_mul" (MP_TAC o SPECL [`c:complex`; x]) THEN
    ANTS_TAC THENL [STFTW_IN_SUBSET_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "op_mul" (MP_TAC o SPECL
      [`c:complex`; mk_comb(stftw_tw2,x)]) THEN
    ANTS_TAC THENL [STFTW_IN_SUBSET_TAC; DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A member n of a class space that is orthogonal to the members of the      *)
(* twisted basis in that class is killed by the twisted operator of ph: the  *)
(* other members of the basis lie in other classes (STF_CLASS_ORTHOGONAL),   *)
(* so n is orthogonal to the span of the basis (IPS_ORTHOGONAL_SPAN), hence  *)
(* to the eigenvectors of the twisted composite, and the general statement   *)
(* INTEGRAL_OPERATOR_KERNEL_NULL applies at the twisted pair of kernels.     *)
(* ------------------------------------------------------------------------- *)

let stftw_cxi = `cbd_cont_members (l:B ring) s0 xc`;;
let stftw_wm = `weighted_measure (l:B ring) s0 md`;;

let stftw_kn =
  REWRITE_RULE[]
   (ISPECL [stftw_wm; stftw_ktwa; stftw_ktw; stftw_cxi; stftw_fn "n"]
      INTEGRAL_OPERATOR_KERNEL_NULL);;

let stftw_kn_ants = conjuncts(fst(dest_imp(concl stftw_kn)));;

let STFTW_TWISTED_KILL = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a s lev ph bas
    tb n.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\ has_modulus l xc md /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        &0 < cbd_central_volume l nuz omega alpha beta /\
        cbd_level l s lev /\
        (?(m:num) fj.
            (!j. j < m ==> is_factorizable_test_fn l (fj j)) /\
            ph = (\x. vsum {j | j < m} (\j. fj j x))) /\
        cbd_annihilated_by l a ph /\
        bas SUBSET cbd_cont_members l s0 xc /\
        (!lam. ~(lam = Cx(&0))
               ==> ips_eigenspace (cbd_cont_members l s0 xc)
                     (\u. integral_operator (weighted_measure l s0 md)
                            (\p. if FST p IN
                                    group_carrier
                                     (general_linear_group(adele_ring l))
                                 then cbd_weighted_kernel l nuz omega alpha
                                        beta xc md (spectrum_flat l md ph)
                                        (sigma_adelic_act l sg (FST p),SND p)
                                 else Cx(&0))
                            (integral_operator (weighted_measure l s0 md)
                               (\p. cbd_weighted_kernel l nuz omega alpha beta
                                      xc md ph
                                      (FST p,sigma_adelic_act l sg (SND p)))
                               u)) lam
                   SUBSET ips_span bas) /\
        (!e. e IN bas
             ==> ?tb. FST(SND tb) IN cbd_ktypes l /\
                      e IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb) /\
        FST(SND tb) IN cbd_ktypes l /\
        n IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb /\
        (!e. e IN bas /\ e IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb
             ==> measure_integral (weighted_measure l s0 md)
                   (\x. cnj(e x) * n x) = Cx(&0))
        ==> integral_operator (weighted_measure l s0 md)
              (\p. cbd_weighted_kernel l nuz omega alpha beta xc md ph
                     (FST p,sigma_adelic_act l sg (SND p))) n =
            (\a. Cx(&0))`,
  let e = stftw_fn "e" and n = stftw_fn "n" and ph = stftw_fn "ph" in
  let tbe = mk_var("tbe",type_of stftw_tb) in
  let bas = mk_var("bas",mk_fun_ty (type_of e) bool_ty) in
  let ipl =
   `\u v. measure_integral (weighted_measure (l:B ring) s0 md)
            (\x. cnj(u x) * v x)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5;6;7;8;9;12;13])
    THEN LABEL_TAC "sp" (el 10 ths) THEN LABEL_TAC "cl" (el 11 ths) THEN
    LABEL_TAC "or" (el 14 ths)) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; `md:real`]
    GPS_WEIGHTED_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; stftw_xc; `md:real`; `a:B`; ph]
    STF_TWISTED_KERNEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`]
    GPS_CONT_MEMBERS_SUBSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`]
    GPS_CONT_MEMBERS_IPS_SPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; stftw_s0; stftw_xc; stftw_lev; `s:(B->bool)->bool`;
    `cbd_ktypes (l:B ring)`; stftw_tb; n] GPS_CLASS_MEMBER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (* every member of the basis is orthogonal to n *)
  SUBGOAL_THEN
   (mk_forall(e,mk_imp(stftw_in e bas,
      mk_eq(mk_comb(mk_comb(ipl,e),n),`Cx(&0)`))))
  MP_TAC THENL
   [REWRITE_TAC[] THEN X_GEN_TAC e THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC e) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN tbe STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`;
      `s:(B->bool)->bool`; stftw_lev; tbe; stftw_tb]
      STF_CLASS_ORTHOGONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (MP_TAC o SPECL [e; n])) THENL
     [USE_THEN "or" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "all")] THEN
  (* hence n is orthogonal to the span of the basis *)
  SUBGOAL_THEN
   (stftw_in n (list_mk_icomb "ips_orthogonal"
      [stftw_cxi; ipl; mk_icomb(`ips_span:((C->complex)->bool)
                                           ->(C->complex)->bool`,bas)]))
  MP_TAC THENL
   [MP_TAC(ISPECL [stftw_cxi; ipl; bas] IPS_ORTHOGONAL_SPAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ips_orthogonal; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ips_orthogonal; IN_ELIM_THM] THEN
    DISCH_THEN(LABEL_TAC "os" o CONJUNCT2)] THEN
  (* the three hypotheses of the general statement that are not yet there *)
  SUBGOAL_THEN (el 9 stftw_kn_ants) ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] GPSD_CXI_DEFINITE_AE) THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc;
      `md:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (el 13 stftw_kn_ants) ASSUME_TAC THENL
   [STFTW_IN_SUBSET_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (el 14 stftw_kn_ants) ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "os" MATCH_MP_TAC THEN
    USE_THEN "sp" (MP_TAC o SPEC `lam:complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SUBSET]] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC stftw_kn THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted class trace (statement (iii) of the route). For a class W the *)
(* members of the twisted basis in W are finitely many, and the guarded      *)
(* trace of the twisted operator of ph1 * ph2 on W is the sum over them of   *)
(* the diagonal terms. If the twisted operator does not map W into W the     *)
(* class space of the transported table is another class space, orthogonal   *)
(* to W, and all terms vanish; if it does, the trace is taken over a finite  *)
(* orthonormal spanning set of W and reduced to the basis members by         *)
(* IPS_TRACE_ORTHONORMAL_SUBFAMILY and STFTW_TWISTED_KILL.                   *)
(* ------------------------------------------------------------------------- *)

let stftw_f1 =
  let z = stftw_fn "z" in
  mk_forall(z,mk_imp(stftw_in z stftw_cxi,
    mk_conj(mk_eq(mk_comb(stftw_ttw,z),
                  mk_comb(stftw_op1,mk_comb(stftw_tw2,z))),
            stftw_in (mk_comb(stftw_tw2,z)) stftw_cxi)));;

let stftw_ipl =
 `\u v. measure_integral (weighted_measure (l:B ring) s0 md)
          (\x. cnj(u x) * v x)`;;

let stftw_cls =
  mk_comb(`cbd_class_space (l:B ring) s0 xc lev s (cbd_ktypes l)`,stftw_tb);;

let stftw_bas = mk_var("bas",mk_fun_ty (type_of(stftw_fn "e")) bool_ty);;

(* the members of the basis in the class; the guard of the twisted trace     *)

let stftw_c =
  vsubst [stftw_cls,mk_var("cl",type_of stftw_bas)]
   `{e | e IN bas /\
         (e:(((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)
         IN cl}`;;

let stftw_guard =
  let u = stftw_fn "u" in
  mk_forall(u,mk_imp(stftw_in u stftw_cls,
                     stftw_in (mk_comb(stftw_ttw,u)) stftw_cls));;

let STFTW_TWISTED_CLASS_TRACE = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xc md a s lev s1 s2
    ph1 ph2 bas W.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data l alpha beta s0 nuz omega /\
        hecke_character l xc /\ has_modulus l xc md /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z) /\
        &0 < cbd_central_volume l nuz omega alpha beta /\
        real_infinite_places l = {} /\
        cbd_level l s lev /\
        (!x. x IN lev ==> sigma_adelic_act l sg x IN lev) /\
        (!pr. pr IN s ==> IMAGE sg pr IN s) /\
        cbd_test_fn l (cbd_ktypes l) lev s1 ph1 /\
        cbd_test_fn l (cbd_ktypes l) lev s2 ph2 /\
        cbd_annihilated l a md ph1 /\ cbd_annihilated l a md ph2 /\
        bas SUBSET cbd_cont_members l s0 xc /\
        ips_orthonormal
          (\u v. measure_integral (weighted_measure l s0 md)
                   (\x. cnj(u x) * v x)) bas /\
        (!lam. ~(lam = Cx(&0))
               ==> ips_eigenspace (cbd_cont_members l s0 xc)
                     (\u. integral_operator (weighted_measure l s0 md)
                            (\p. if FST p IN
                                    group_carrier
                                     (general_linear_group(adele_ring l))
                                 then cbd_weighted_kernel l nuz omega alpha
                                        beta xc md (spectrum_flat l md ph2)
                                        (sigma_adelic_act l sg (FST p),SND p)
                                 else Cx(&0))
                            (integral_operator (weighted_measure l s0 md)
                               (\p. cbd_weighted_kernel l nuz omega alpha beta
                                      xc md ph2
                                      (FST p,sigma_adelic_act l sg (SND p)))
                               u)) lam
                   SUBSET ips_span bas) /\
        (!e. e IN bas
             ==> ?tb. FST(SND tb) IN cbd_ktypes l /\
                      e IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb) /\
        W IN cbd_classes l s0 xc lev s (cbd_ktypes l)
        ==> FINITE {e | e IN bas /\ e IN W} /\
            twisted_conv_trace_on l (group_inv (galois_group (k,l) h) sg) W
              (cbd_convolution l ph1 ph2) =
            vsum {e | e IN bas /\ e IN W}
              (\e. measure_integral (weighted_measure l s0 md)
                     (\x. cnj(e x) *
                          integral_operator (weighted_measure l s0 md)
                            (cbd_weighted_kernel l nuz omega alpha beta xc md
                               ph1)
                            (integral_operator (weighted_measure l s0 md)
                               (\p. cbd_weighted_kernel l nuz omega alpha beta
                                      xc md ph2
                                      (FST p,sigma_adelic_act l sg (SND p)))
                               e) x))`,
  let e = stftw_fn "e" and u = stftw_fn "u" and n = stftw_fn "n"
  and ph1 = stftw_fn "ph1" and ph2 = stftw_fn "ph2" in
  let b = mk_var("b",type_of stftw_bas)
  and tb' = mk_var("tb'",type_of stftw_tb) in
  let f1_tac t =
    USE_THEN "f1" (MP_TAC o SPEC t) THEN
    ANTS_TAC THENL [STFTW_IN_SUBSET_TAC; ALL_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     (map (fun i -> el i ths) [0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;18]) THEN
    LABEL_TAC "on" (el 15 ths) THEN LABEL_TAC "sp" (el 16 ths) THEN
    LABEL_TAC "cl" (el 17 ths)) THEN
  STFTW_BASICS_TAC THEN
  (* the two test functions: continuous with compact support, finite sums    *)
  (* of factorizable functions, annihilated                                  *)
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; stftw_lev; `s1:(B->bool)->bool`;
    ph1] STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; stftw_lev; `s2:(B->bool)->bool`;
    ph2] STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; stftw_lev; `s1:(B->bool)->bool`;
    ph1] STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; stftw_lev; `s2:(B->bool)->bool`;
    ph2] STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `cbd_annihilated_by (l:B ring) a ph1 /\ cbd_annihilated_by l a ph2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `cbd_annihilated (l:B ring) a md ph1`;
      UNDISCH_TAC `cbd_annihilated (l:B ring) a md ph2`] THEN
    REWRITE_TAC[cbd_annihilated] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the class: a class space of a table tb, with a finite orthonormal       *)
  (* spanning set b                                                          *)
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`;
    `s:(B->bool)->bool`; stftw_lev;
    mk_var("W",type_of stftw_bas)] STFTW_CLASS_FINITE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN b STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN stftw_tb
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))))) THEN
  MP_TAC(ISPECL [stftw_cls; stftw_ipl] IPS_SPACE_IMP_SEMI_SPACE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN (stftw_subset stftw_c stftw_cls) ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "ips_orthonormal" [stftw_ipl; stftw_c])
  ASSUME_TAC THENL
   [USE_THEN "on" MP_TAC THEN
    REWRITE_TAC[ips_orthonormal; IN_ELIM_THM] THEN DISCH_TAC THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [stftw_cls; stftw_ipl; b; stftw_c]
    IPS_ORTHONORMAL_SUBSET_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the twisted operator on the continuous members, and on the class        *)
  SUBGOAL_THEN stftw_f1 (LABEL_TAC "f1") THENL
   [X_GEN_TAC (stftw_fn "z") THEN DISCH_TAC THEN
    MATCH_MP_TAC STFTW_TWISTED_CONV_OP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_xc; `md:real`; `s:(B->bool)->bool`; stftw_lev;
    `s1:(B->bool)->bool`; `s2:(B->bool)->bool`; ph1; ph2; stftw_tb]
    STFTW_TWISTED_CLASS_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN tb'
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "map"))) THEN
  REWRITE_TAC[twisted_conv_trace_on] THEN
  ASM_CASES_TAC stftw_guard THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* the guard fails: every term is 0 *)
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[COMPLEX_VEC_0; IN_ELIM_THM] THEN
    X_GEN_TAC e THEN STRIP_TAC THEN
    f1_tac e THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    USE_THEN "map" (MP_TAC o SPEC e) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_xc; `md:real`;
      `s:(B->bool)->bool`; stftw_lev; stftw_tb; tb']
      STF_CLASS_ORTHOGONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
     (MP_TAC o SPECL [e; mk_comb(stftw_ttw,e)])) THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      X_GEN_TAC u THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      USE_THEN "map" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[]]] THEN
  (* the guard holds: the trace over the finite orthonormal spanning set b   *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; stftw_xc; `md:real`; `a:B`; `a:B`;
    ph1; ph2] STFTW_TWISTED_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tadd") (LABEL_TAC "tmul")) THEN
  SUBGOAL_THEN (list_mk_icomb "ips_linear" [stftw_cls; stftw_ttw])
  ASSUME_TAC THENL
   [REWRITE_TAC[ips_linear] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "tadd" MATCH_MP_TAC THEN
      CONJ_TAC THEN STFTW_IN_SUBSET_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "tmul" MATCH_MP_TAC THEN
      STFTW_IN_SUBSET_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [stftw_cls; stftw_ipl; b; stftw_ttw]
    IPS_MODULE_TRACE_ORTHONORMAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o REWRITE_RULE[])) THEN
  REWRITE_TAC[trace_on; LET_DEF; LET_END_DEF] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC b THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [stftw_cls; stftw_ipl; b; stftw_c; stftw_ttw]
    IPS_TRACE_ORTHONORMAL_SUBFAMILY) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC n THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nc")) THEN
    f1_tac n THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
      `beta:real`; stftw_s0; stftw_nuz; stftw_omega; stftw_xc; `md:real`;
      `a:B`; `s:(B->bool)->bool`; stftw_lev; ph2; stftw_bas; stftw_tb; n]
      STFTW_TWISTED_KILL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC e THEN STRIP_TAC THEN
      USE_THEN "nc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[integral_operator; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC e THEN STRIP_TAC THEN
  f1_tac e THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* STF_TWISTED_SPECTRAL: the spectral half of the twisted trace formula. The *)
(* twisted class traces are summable over the classes and the central volume *)
(* times their sum is the integral of the kernel of ph1 * ph2 over the slab  *)
(* domain at the points (x, sg x).                                           *)
(* Route: the twisted class basis for ph2 (STFTW_TWISTED_BASIS; the test     *)
(* functions above are test functions of l by STF_ABOVE_TEST_FN, the bad set *)
(* is stable by STF_PRIMES_ABOVE_STABLE), the rows statement and the         *)
(* diagonal statement at this basis (STF_TWISTED_ROWS, STF_TWISTED_DIAGONAL) *)
(* give the sum over the basis; every member of the basis lies in exactly    *)
(* one class, the sum is regrouped by classes (FAMILY_SUMS_PARTITION) and    *)
(* the sum over the members in a class is the twisted class trace            *)
(* (STFTW_TWISTED_CLASS_TRACE).                                              *)
(* ------------------------------------------------------------------------- *)

let stftw_xil = mk_var("xil",type_of stftw_xc);;
let stftw_uu = mk_var("U",type_of stftw_lev);;
let stftw_ss = `cbd_primes_above (k:A ring,l:B ring) h sk`;;
let stftw_classes =
  list_mk_comb(`cbd_classes (l:B ring) s0`,
    [stftw_xil; stftw_uu; stftw_ss; `cbd_ktypes (l:B ring)`]);;
let stftw_ww = mk_var("W",type_of stftw_bas);;

(* the class of a member of the basis, and the twisted class trace           *)

let stftw_pmap =
  let e = stftw_fn "e" in
  mk_abs(e,mk_select(stftw_ww,
    mk_conj(stftw_in stftw_ww stftw_classes,stftw_in e stftw_ww)));;

let stftw_gtr =
  mk_abs(stftw_ww,
    list_mk_comb(`twisted_conv_trace_on (l:B ring)
                    (group_inv (galois_group (k:A ring,l) h) sg)`,
      [stftw_ww; `cbd_convolution (l:B ring) ph1 ph2`]));;

let STF_TWISTED_SPECTRAL = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xil md U sk sk1
    a ph1 ph2.
      cbd_cyclic_extension (k,l) h sg /\
      cbd_measure_data l alpha beta s0 nuz omega /\
      hecke_character l xil /\ has_modulus l xil md /\
      (!z. ring_unit (adele_ring l) z
           ==> xil(adele_transport (l,l) sg z) = xil z) /\
      real_infinite_places l = {} /\
      cbd_level l (cbd_primes_above (k,l) h sk) U /\
      (!p. p IN sk ==> prime_ideal (ring_of_integers k) p) /\
      (!g. g IN U ==> sigma_adelic_act l sg g IN U) /\
      cbd_test_fn_above (k,l) h (cbd_ktypes l) U sk1 ph1 /\
      cbd_test_fn_above (k,l) h (cbd_ktypes l) U sk1 ph2 /\
      cbd_annihilated l a md ph1 /\ cbd_annihilated l a md ph2
      ==> family_summable
            (cbd_classes l s0 xil U (cbd_primes_above (k,l) h sk)
                         (cbd_ktypes l))
            (\W. twisted_conv_trace_on l
                   (group_inv (galois_group (k,l) h) sg) W
                   (cbd_convolution l ph1 ph2)) /\
          Cx(cbd_central_volume l nuz omega alpha beta) *
          family_sum
            (cbd_classes l s0 xil U (cbd_primes_above (k,l) h sk)
                         (cbd_ktypes l))
            (\W. twisted_conv_trace_on l
                   (group_inv (galois_group (k,l) h) sg) W
                   (cbd_convolution l ph1 ph2)) =
          measure_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring l)) (general_linear_topology
              (adele_ring l) (adele_topology l)) m) s0)
            (\x. cbd_kernel l nuz omega xil (cbd_convolution l ph1 ph2) x
                   (sigma_adelic_act l sg x))`,
  let ph1 = stftw_fn "ph1" and ph2 = stftw_fn "ph2" and e = stftw_fn "e" in
  let xil = stftw_xil and uu = stftw_uu and ss = stftw_ss
  and basv = stftw_bas and ww = stftw_ww in
  let tbv = stftw_tb and tbv' = mk_var("tb'",type_of stftw_tb) in
  let clsof t =
    mk_comb(list_mk_comb(`cbd_class_space (l:B ring) s0`,
              [xil; uu; ss; `cbd_ktypes (l:B ring)`]),t) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; stftw_nuz; stftw_omega]
    ORB_VOLUME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the bad set is stable under the generator *)
  SUBGOAL_THEN
   `!pr. pr IN cbd_primes_above (k:A ring,l:B ring) h sk
         ==> IMAGE sg pr IN cbd_primes_above (k,l) h sk`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_PRIMES_ABOVE_STABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the test functions above are test functions of l *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; ss; uu;
    `sk1:(A->bool)->bool`; ph1] STF_ABOVE_TEST_FN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `s1:(B->bool)->bool`)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; ss; uu;
    `sk1:(A->bool)->bool`; ph2] STF_ABOVE_TEST_FN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `s2:(B->bool)->bool`)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; uu; `s1:(B->bool)->bool`; ph1]
    STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_ktypes (l:B ring)`; uu; `s2:(B->bool)->bool`; ph2]
    STF_TEST_FN_FACTORIZABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `cbd_annihilated_by (l:B ring) a ph1 /\ cbd_annihilated_by l a ph2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `cbd_annihilated (l:B ring) a md ph1`;
      UNDISCH_TAC `cbd_annihilated (l:B ring) a md ph2`] THEN
    REWRITE_TAC[cbd_annihilated] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the twisted class basis for ph2, the rows, the diagonal *)
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; xil; `md:real`; `a:B`; ss; uu;
    `s2:(B->bool)->bool`; ph2] STFTW_TWISTED_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN basv (fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 0 ths) THEN LABEL_TAC "on" (el 1 ths) THEN
    LABEL_TAC "sp" (el 2 ths) THEN LABEL_TAC "cl" (el 3 ths))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; xil; `md:real`; `a:B`; ph2; basv]
    STF_TWISTED_ROWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`; `beta:real`;
    stftw_s0; stftw_nuz; stftw_omega; xil; `md:real`; `a:B`; `a:B`; ph1;
    ph2; basv] STF_TWISTED_DIAGONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dg")] THEN
  (* the twisted class traces *)
  SUBGOAL_THEN
   (mk_forall(ww,mk_imp(stftw_in ww stftw_classes,
      snd(dest_imp(snd(strip_forall(concl
       (ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
          `beta:real`; stftw_s0; stftw_nuz; stftw_omega; xil; `md:real`;
          `a:B`; ss; uu; `s1:(B->bool)->bool`; `s2:(B->bool)->bool`; ph1;
          ph2; basv; ww] STFTW_TWISTED_CLASS_TRACE))))))))
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC ww THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `alpha:real`;
      `beta:real`; stftw_s0; stftw_nuz; stftw_omega; xil; `md:real`;
      `a:B`; ss; uu; `s1:(B->bool)->bool`; `s2:(B->bool)->bool`; ph1;
      ph2; basv; ww] STFTW_TWISTED_CLASS_TRACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the members of the basis have norm 1 and are not 0 *)
  SUBGOAL_THEN
   `!e. e IN bas
        ==> measure_integral (weighted_measure (l:B ring) s0 md)
              (\x. cnj(e x) * e x) = Cx(&1)`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC e THEN DISCH_TAC THEN
    USE_THEN "on" (MP_TAC o SPECL [e; e] o
      GEN_REWRITE_RULE I [ips_orthonormal]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN bas
        ==> ~(e = (\x:(((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2.
                  Cx(&0)))`
  (LABEL_TAC "c0") THENL
   [X_GEN_TAC e THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC
     `\x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2. Cx(&0)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; CX_INJ; REAL_OF_NUM_EQ; ARITH];
    ALL_TAC] THEN
  (* a member of the basis lies in at most one class *)
  SUBGOAL_THEN
   (list_mk_forall([e; tbv; tbv'],
      mk_imp(list_mk_conj
        [stftw_in e basv;
         stftw_in (mk_icomb(`FST:C#D->C`,mk_icomb(`SND:C#D->D`,tbv)))
                  `cbd_ktypes (l:B ring)`;
         stftw_in (mk_icomb(`FST:C#D->C`,mk_icomb(`SND:C#D->D`,tbv')))
                  `cbd_ktypes (l:B ring)`;
         stftw_in e (clsof tbv); stftw_in e (clsof tbv')],
        mk_eq(clsof tbv,clsof tbv'))))
  (LABEL_TAC "c3") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; xil; `md:real`; ss;
      uu; tbv; tbv'] STF_CLASS_ORTHOGONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (MP_TAC o SPECL [e; e])) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "c1" (MP_TAC o SPEC e) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_forall([e; mk_var("W1",type_of ww); mk_var("W2",type_of ww)],
      mk_imp(list_mk_conj
        [stftw_in e basv;
         stftw_in (mk_var("W1",type_of ww)) stftw_classes;
         stftw_in (mk_var("W2",type_of ww)) stftw_classes;
         stftw_in e (mk_var("W1",type_of ww));
         stftw_in e (mk_var("W2",type_of ww))],
        mk_eq(mk_var("W1",type_of ww),mk_var("W2",type_of ww)))))
  (LABEL_TAC "c3w") THENL
   [REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    USE_THEN "c3" MATCH_MP_TAC THEN EXISTS_TAC e THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* and in at least one *)
  SUBGOAL_THEN
   (mk_forall(e,mk_imp(stftw_in e basv,
      mk_exists(ww,mk_conj(stftw_in ww stftw_classes,stftw_in e ww)))))
  (LABEL_TAC "c2") THENL
   [X_GEN_TAC e THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC e) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN tbv STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (clsof tbv) THEN
    ASM_REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [mk_icomb(`FST:C#D->C`,tbv);
      mk_icomb(`FST:C#D->C`,mk_icomb(`SND:C#D->D`,tbv));
      mk_icomb(`SND:C#D->D`,mk_icomb(`SND:C#D->D`,tbv))] THEN
    ASM_REWRITE_TAC[PAIR; SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP] THEN
    EXISTS_TAC e THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "c0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the class of a member of the basis *)
  SUBGOAL_THEN
   (mk_forall(e,mk_imp(stftw_in e basv,
      mk_conj(stftw_in (mk_comb(stftw_pmap,e)) stftw_classes,
              stftw_in e (mk_comb(stftw_pmap,e))))))
  (LABEL_TAC "p1") THENL
   [REWRITE_TAC[] THEN X_GEN_TAC e THEN DISCH_TAC THEN
    USE_THEN "c2" (MP_TAC o SPEC e) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[];
    USE_THEN "p1" (fun th -> REMOVE_THEN "p1" (K ALL_TAC) THEN
                             LABEL_TAC "p1" (REWRITE_RULE[] th))] THEN
  SUBGOAL_THEN
   (list_mk_forall([e; ww],
      mk_imp(mk_conj(stftw_in e basv,stftw_in ww stftw_classes),
        mk_eq(mk_eq(mk_comb(stftw_pmap,e),ww),stftw_in e ww))))
  (LABEL_TAC "p2") THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "p1" (MP_TAC o SPEC e) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      DISCH_TAC THEN USE_THEN "c3w" MATCH_MP_TAC THEN
      EXISTS_TAC e THEN
      USE_THEN "p1" (MP_TAC o SPEC e) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]]];
    USE_THEN "p2" (fun th -> REMOVE_THEN "p2" (K ALL_TAC) THEN
                             LABEL_TAC "p2" (REWRITE_RULE[] th))] THEN
  (* regrouping the sum over the basis by the classes *)
  USE_THEN "dg" (fun th ->
    let sm = MATCH_MP FAMILY_SUMS_SUMMABLE th
    and eq = MATCH_MP FAMILY_SUM_UNIQUE th in
    let f = rand(rator(rator(concl th))) in
    MP_TAC(ISPECL [stftw_pmap; basv; stftw_classes; f]
      FAMILY_SUMS_PARTITION) THEN
    REWRITE_TAC[sm; eq]) THEN
  ANTS_TAC THENL
   [X_GEN_TAC e THEN DISCH_TAC THEN
    USE_THEN "p1" (MP_TAC o SPEC e) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "part")] THEN
  USE_THEN "part" (fun th ->
    let c = concl th in
    let s = rand c and l = rand(rator c) and f = rand(rator(rator c)) in
    MP_TAC(ISPECL [s; f; stftw_gtr; l] FAMILY_SUMS_EQ)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC ww THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (vsubst [stftw_classes,mk_var("cs",mk_fun_ty (type_of ww) bool_ty)]
       `{x | x IN bas /\
             (@W. W IN cs /\
                  (x:(((B->complex)->complex)#
                      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                     ->complex) IN W) = W} =
        {e | e IN bas /\ e IN W}`)
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC e THEN ASM_CASES_TAC (stftw_in e basv) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "p2" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o SPEC ww) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_SIMP_TAC[FAMILY_SUM_FINITE];
    DISCH_THEN(LABEL_TAC "fin")] THEN
  (* the unordered sum over the classes *)
  USE_THEN "fin" (fun th ->
    REWRITE_TAC[MATCH_MP FAMILY_SUMS_SUMMABLE th;
                MATCH_MP FAMILY_SUM_UNIQUE th]) THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* STF_TWISTED: the twisted trace formula, from its spectral half and the    *)
(* diagonal statement (under cbd_twisted_elliptic_only the integral of the   *)
(* kernel at the points (x, sg x) is the twisted elliptic side).             *)
(* ------------------------------------------------------------------------- *)

let STF_TWISTED = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega xil md U sk sk1
    a ph1 ph2.
      cbd_cyclic_extension (k,l) h sg /\
      cbd_measure_data l alpha beta s0 nuz omega /\
      hecke_character l xil /\ has_modulus l xil md /\
      (!z. ring_unit (adele_ring l) z
           ==> xil(adele_transport (l,l) sg z) = xil z) /\
      real_infinite_places l = {} /\
      cbd_level l (cbd_primes_above (k,l) h sk) U /\
      (!p. p IN sk ==> prime_ideal (ring_of_integers k) p) /\
      (!g. g IN U ==> sigma_adelic_act l sg g IN U) /\
      cbd_test_fn_above (k,l) h (cbd_ktypes l) U sk1 ph1 /\
      cbd_test_fn_above (k,l) h (cbd_ktypes l) U sk1 ph2 /\
      cbd_annihilated l a md ph1 /\ cbd_annihilated l a md ph2 /\
      cbd_twisted_elliptic_only (k,l) h sg (cbd_convolution l ph1 ph2)
      ==> family_summable
            (cbd_classes l s0 xil U (cbd_primes_above (k,l) h sk)
                         (cbd_ktypes l))
            (\W. twisted_conv_trace_on l
                   (group_inv (galois_group (k,l) h) sg) W
                   (cbd_convolution l ph1 ph2)) /\
          Cx(cbd_central_volume l nuz omega alpha beta) *
          family_sum
            (cbd_classes l s0 xil U (cbd_primes_above (k,l) h sk)
                         (cbd_ktypes l))
            (\W. twisted_conv_trace_on l
                   (group_inv (galois_group (k,l) h) sg) W
                   (cbd_convolution l ph1 ph2)) =
          cbd_twisted_elliptic_side (k,l) h sg s0 nuz omega xil
            (cbd_convolution l ph1 ph2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try MP_TAC(MATCH_MP STF_TEST_FN_ABOVE_CONTINUOUS_COMPACT th)
    with Failure _ -> ALL_TAC) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  STFTW_BASICS_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; stftw_fn "ph1"; stftw_fn "ph2"]
    GPS_CONVOLUTION_CONTINUOUS_COMPACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL STF_TWISTED_SPECTRAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC STF_TWISTED_ELLIPTIC_DIAGONAL THEN
  MAP_EVERY EXISTS_TAC [`alpha:real`; `beta:real`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STF_CLASS_TWIST_UNITARY: the transport by the inverse generator keeps the *)
(* pairing on class spaces. The pairing is the pairing of L2 of the weighted *)
(* measure with the arguments exchanged (GPS_WEIGHTED_INTEGRAL);             *)
(* STF_SIGMA_CONT_MEMBER at the generator tau.                               *)
(* ------------------------------------------------------------------------- *)

let STF_CLASS_TWIST_UNITARY = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 xc md lev s tb tb' v w.
      cbd_cyclic_extension (k,l) h sg /\
      is_slab_fundamental_domain l alpha beta s0 /\ hecke_character l xc /\
      (!z. ring_unit (adele_ring l) z
           ==> xc(adele_transport (l,l) sg z) = xc z) /\
      v IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb /\
      w IN cbd_class_space l s0 xc lev s (cbd_ktypes l) tb'
      ==> measure_integral (restrict_measure (@m. haar_measure
          (general_linear_group(adele_ring l)) (general_linear_topology
          (adele_ring l) (adele_topology l)) m) s0)
            (\x. (if x IN group_carrier(general_linear_group(adele_ring l))
                  then v(sigma_adelic_act l (group_inv (galois_group (k,l) h)
                      sg) x)
                  else Cx(&0)) * cnj((if x IN
                      group_carrier(general_linear_group(adele_ring l))
                  then w(sigma_adelic_act l (group_inv (galois_group (k,l) h)
                      sg) x)
                  else Cx(&0))) *
                 Cx(idele_norm l (ring_matrix_det (adele_ring l) x) rpow
                     --md)) =
          measure_integral (restrict_measure (@m. haar_measure
              (general_linear_group(adele_ring l)) (general_linear_topology
              (adele_ring l) (adele_topology l)) m) s0)
            (\x. v x * cnj(w x) *
                 Cx(idele_norm l (ring_matrix_det (adele_ring l) x) rpow
                     --md))`,
  let v = stftw_fn "v" and w = stftw_fn "w" in
  let cutv = stftw_cut stftw_tau v and cutw = stftw_cut stftw_tau w in
  let tbv' = mk_var("tb'",type_of stftw_tb) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN STFTW_INVERSE_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; stftw_s0; stftw_xc; stftw_lev; `s:(B->bool)->bool`;
    `cbd_ktypes (l:B ring)`; stftw_tb; v] GPS_CLASS_MEMBER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; stftw_s0; stftw_xc; stftw_lev; `s:(B->bool)->bool`;
    `cbd_ktypes (l:B ring)`; tbv'; w] GPS_CLASS_MEMBER) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `!f1 f2. measure_integral
           (restrict_measure
             (@m. haar_measure (general_linear_group(adele_ring (l:B ring)))
                    (general_linear_topology (adele_ring l)
                                             (adele_topology l)) m) s0)
           (\x. f1 x * cnj(f2 x) *
                Cx(idele_norm l (ring_matrix_det (adele_ring l) x)
                   rpow --md)) =
          measure_integral (weighted_measure l s0 md) (\x. cnj(f2 x) * f1 x)`
  (LABEL_TAC "wi") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0; `md:real`;
      `\x. cnj((f2:(((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                  ->complex) x) * f1 x`] GPS_WEIGHTED_INTEGRAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "wi" (MP_TAC o SPECL [cutv; cutw]) THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "wi" (MP_TAC o SPECL [v; w]) THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; stftw_tau; `alpha:real`; `beta:real`;
    stftw_s0; stftw_xc; `md:real`; w; v] STF_SIGMA_CONT_MEMBER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[] o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_stf_twisted_spectral_saved_interface;;
type_invention_error := cbd_stf_twisted_spectral_saved_tie;;
