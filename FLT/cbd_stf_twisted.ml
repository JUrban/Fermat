(* ========================================================================= *)
(* The twisted simple trace formula in class form, first file: the action of *)
(* the Galois group on GL2 of the adeles and the transport of functions,     *)
(* class spaces and Haar measures (the Langlands-Tunnell theorem: cyclic     *)
(* base change for GL2 by a cuspidal simple trace formula).                  *)
(*                                                                           *)
(* Setting: l over k a cyclic extension of number fields of prime degree,    *)
(* sg a generator of its Galois group, tau its inverse; G = GL2 of the       *)
(* adeles of l; sigma_adelic_act l sg the action of sg on G (entrywise,      *)
(* through the transport of the adeles); for a function v on G its           *)
(* transport by an automorphism a is the function that is v o                *)
(* (sigma_adelic_act l a) on G and 0 elsewhere.                              *)
(*                                                                           *)
(* In the order of the file:                                                 *)
(*  - general lemmas (the adelic Galois action, groups);                     *)
(*  - the action of the Galois group on G (STF_SIGMA_ACTION), the inverse    *)
(*    generator, the calculus of transports, the class spaces                *)
(*    (STF_SIGMA_CLASS);                                                     *)
(*  - the Haar measures are preserved by the action (the general statements  *)
(*    HAAR_MEASURE_AUTOMORPHISM_PUSHFORWARD, _INTEGRAL; STF_SIGMA_HAAR), and *)
(*    a transfer of fundamental domains for equivariant maps;                *)
(*  - the integral operator of a kernel that is transported in its first     *)
(*    variable (STFTW_CUT_KERNEL_OPERATOR).                                  *)
(*                                                                           *)
(* The statements on the continuous members, the twisted operator and test   *)
(* functions above are in FLT/cbd_stf_twisted_member.ml, the twisted         *)
(* kernel and its diagonals in FLT/cbd_stf_twisted_kernel.ml, and the        *)
(* derivations (STF_TWISTED_ROWS, the twisted class basis and class traces,  *)
(* STF_TWISTED_SPECTRAL, STF_TWISTED, STF_CLASS_TWIST_UNITARY), which use    *)
(* them, in FLT/cbd_stf_twisted_spectral.ml.                                 *)
(*                                                                           *)
(* The file uses FIB_CONJUGATE (FLT/cbd_fib_conjugate.ml).                   *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 44 theorems of this file are kept.  *)

let cbd_stf_twisted_saved_tie = !type_invention_error;;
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
(* FIB_CONJUGATE.                                                            *)
type_invention_error := false;;
needs "FLT/cbd_fib_conjugate.ml";;
type_invention_error := true;;

let cbd_stf_twisted_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* x IN s from two assumptions x IN c and c SUBSET s.                        *)

let (STFTW_IN_SUBSET_TAC:tactic) =
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if is_comb tm && is_comb(rator tm) && is_const(rator(rator tm)) &&
       fst(dest_const(rator(rator tm))) = "SUBSET"
    then MATCH_MP_TAC(GEN_REWRITE_RULE I [SUBSET] th) THEN
         FIRST_ASSUM ACCEPT_TAC
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The adelic actions of an element of a Galois group and of its inverse are *)
(* inverse to each other on GL2 of the adeles (SIGMA_ADELIC_ACT_MUL,         *)
(* SIGMA_ADELIC_ACT_ONE).                                                    *)
(* ------------------------------------------------------------------------- *)

let SIGMA_ADELIC_ACT_GALOIS_INVERSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg
    (x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2).
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     x IN group_carrier(general_linear_group(adele_ring l))
     ==> sigma_adelic_act l (group_inv (galois_group (k,l) h) sg)
           (sigma_adelic_act l sg x) = x /\
         sigma_adelic_act l sg
           (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x) = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (galois_group (k:A ring,l:B ring) h) sg IN
    group_carrier(galois_group (k,l) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism (l:B ring) sg /\
    ring_automorphism l (group_inv (galois_group (k:A ring,l) h) sg)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`group_inv (galois_group (k:A ring,l:B ring) h) sg IN
       group_carrier(galois_group (k,l) h)`;
      `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`] THEN
    REWRITE_TAC[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`]
    GROUP_MUL_LINV) THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`]
    GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`;
      `group_inv (galois_group (k:A ring,l:B ring) h) sg`; `sg:B->B`;
      `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
      SIGMA_ADELIC_ACT_MUL);
    MP_TAC(ISPECL [`l:B ring`; `sg:B->B`;
      `group_inv (galois_group (k:A ring,l:B ring) h) sg`;
      `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
      SIGMA_ADELIC_ACT_MUL)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[SIGMA_ADELIC_ACT_ONE]);;

(* ------------------------------------------------------------------------- *)
(* STF_SIGMA_ACTION: the action of the generator and of its inverse on GL2   *)
(* of the adeles of l: inverse bijections, multiplicative, the scalar of an  *)
(* idele goes to the scalar of its transport, the idele norm of the          *)
(* determinant is kept (SIGMA_ADELIC_ACT_DET, IDELE_NORM_GALOIS_INVARIANT).  *)
(* ------------------------------------------------------------------------- *)

let STF_SIGMA_ACTION = prove
 (`!(k:A ring) (l:B ring) h sg
     (x:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2))
     (y:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2)) z.
    cbd_cyclic_extension (k,l) h sg /\ x IN
        group_carrier(general_linear_group(adele_ring l)) /\ y IN
        group_carrier(general_linear_group(adele_ring l)) /\
    ring_unit (adele_ring l) z
    ==> (sigma_adelic_act l sg x) IN
        group_carrier(general_linear_group(adele_ring l)) /\
        (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x) IN
        group_carrier(general_linear_group(adele_ring l)) /\
        (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg)
            (sigma_adelic_act l sg x)) = x /\
        (sigma_adelic_act l sg (sigma_adelic_act l (group_inv (galois_group
            (k,l) h) sg) x)) = x /\
        (sigma_adelic_act l sg (ring_matrix_mul (adele_ring l) x y)) =
            (ring_matrix_mul (adele_ring l) (sigma_adelic_act l sg x)
            (sigma_adelic_act l sg y)) /\
        (sigma_adelic_act l sg (ring_matrix_scalar (adele_ring l) z)) =
            (ring_matrix_scalar (adele_ring l) (adele_transport (l,l) sg z))
            /\
        ring_unit (adele_ring l) (adele_transport (l,l) sg z) /\
        idele_norm l (adele_transport (l,l) sg z) = idele_norm l z /\
        (idele_norm l (ring_matrix_det (adele_ring l) (sigma_adelic_act l sg
            x))) = (idele_norm l (ring_matrix_det (adele_ring l) x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv (galois_group (k:A ring,l:B ring) h) sg IN
    group_carrier(galois_group (k,l) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_automorphism (l:B ring) sg /\
    ring_automorphism l (group_inv (galois_group (k:A ring,l) h) sg)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`group_inv (galois_group (k:A ring,l:B ring) h) sg IN
       group_carrier(galois_group (k,l) h)`;
      `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`] THEN
    REWRITE_TAC[CONJUNCT1 GALOIS_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `sg:B->B`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
    SIGMA_ADELIC_ACT_DET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `group_inv (galois_group (k:A ring,l:B ring) h) sg`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
    SIGMA_ADELIC_ACT_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
    SIGMA_ADELIC_ACT_GALOIS_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (l:B ring))
      (ring_matrix_det (adele_ring l)
        (x:(((B->complex)->complex)#
            ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (l:B ring)))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ring_unit (adele_ring (l:B ring)) w
        ==> idele_norm l (adele_transport (l,l) sg w) = idele_norm l w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDELE_NORM_GALOIS_INVARIANT THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`adele_ring (l:B ring)`; `adele_ring (l:B ring)`;
      `adele_transport (l:B ring,l) sg`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
      `y:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`] o
     CONJUNCT2) THEN
    ASM_REWRITE_TAC[sigma_adelic_act];
    REWRITE_TAC[sigma_adelic_act] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SCALAR THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element and its inverse generate the same subgroup (as groups; the     *)
(* equality of carriers is SUBGROUP_GENERATED_SING_INV of                    *)
(* FLT/modulipointcyc.ml); in a finite group the inverse of an               *)
(* element is one of its powers.                                             *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_GENERATED_INV_SING = prove
 (`!G x:A.
        x IN group_carrier G
        ==> subgroup_generated G {group_inv G x} = subgroup_generated G {x}`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
  REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; SING_SUBSET] THENL
   [MATCH_MP_TAC IN_SUBGROUP_INV THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_REWRITE_TAC[SING_SUBSET; IN_SING];
    MP_TAC(ISPECL
     [`G:A group`;
      `group_carrier(subgroup_generated G {group_inv G (x:A)})`;
      `group_inv G (x:A)`] IN_SUBGROUP_INV) THEN
    ASM_SIMP_TAC[GROUP_INV_INV; SUBGROUP_SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_SIMP_TAC[SING_SUBSET; IN_SING; GROUP_INV]]);;

let GROUP_INV_EQ_POW_FINITE = prove
 (`!G x:A.
        FINITE(group_carrier G) /\ x IN group_carrier G
        ==> ?n. group_inv G x = group_pow G x n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_GROUP_ELEMENT_ORDER_NONZERO) THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`] GROUP_POW_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `group_element_order G (x:A)` num_CASES) THEN
  REWRITE_TAC[NOT_SUC; group_pow] THEN DISCH_TAC THEN
  EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[GROUP_LINV_EQ; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The cyclic extension with the inverse of the generator. The Galois group  *)
(* is finite (the degree is a prime, so the extension is finite), the        *)
(* inverse tau of the generator sg is a power of sg and generates the group. *)
(* ------------------------------------------------------------------------- *)

let STFTW_CYCLIC_FINITE = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> FINITE(group_carrier(galois_group (k,l) h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GALOIS_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  ASM_CASES_TAC `finite_extension (k:A ring,l:B ring) h` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `prime(extension_degree (k:A ring,l:B ring) h)` THEN
  ASM_REWRITE_TAC[PRIME_0]);;

let STFTW_INVERSE_POW = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> ?m. group_inv (galois_group (k,l) h) sg =
                group_pow (galois_group (k,l) h) sg m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_INV_EQ_POW_FINITE THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC STFTW_CYCLIC_FINITE THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
    SIMP_TAC[]]);;

let STFTW_CYCLIC_INVERSE = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> cbd_cyclic_extension (k,l) h
              (group_inv (galois_group (k,l) h) sg) /\
            group_inv (galois_group (k,l) h)
              (group_inv (galois_group (k,l) h) sg) = sg`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_cyclic_extension] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV; SUBGROUP_GENERATED_INV_SING]);;

(* ------------------------------------------------------------------------- *)
(* The transport of the adeles by the identity, and by an element of a       *)
(* Galois group and its inverse.                                             *)
(* ------------------------------------------------------------------------- *)

let ADELE_TRANSPORT_I = prove
 (`!(l:B ring) z.
        number_field l /\ z IN ring_carrier(adele_ring l)
        ==> adele_transport (l,l) I z = z`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
              adele_transport; PAIR_EQ; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(B->complex)->complex`;
    `a:(B->bool)->(num->B->bool)#(num->B->bool)->bool`] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_TRANSPORT_I];
    ASM_SIMP_TAC[FINITE_ADELE_TRANSPORT_I; DEDEKIND_RING_OF_INTEGERS]]);;

let STFTW_GALOIS_AUTOMORPHISM = prove
 (`!(k:A ring) (l:B ring) h sg.
        sg IN group_carrier(galois_group (k,l) h)
        ==> ring_automorphism l sg /\
            ring_automorphism l (group_inv (galois_group (k,l) h) sg) /\
            group_inv (galois_group (k,l) h) sg IN
            group_carrier(galois_group (k,l) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_inv (galois_group (k:A ring,l:B ring) h) sg IN
    group_carrier(galois_group (k,l) h)`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN SIMP_TAC[]);;

let ADELE_TRANSPORT_GALOIS_INVERSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) sg z.
     number_field l /\ sg IN group_carrier(galois_group (k,l) h) /\
     z IN ring_carrier(adele_ring l)
     ==> adele_transport (l,l) (group_inv (galois_group (k,l) h) sg)
           (adele_transport (l,l) sg z) = z /\
         adele_transport (l,l) sg
           (adele_transport (l,l) (group_inv (galois_group (k,l) h) sg) z) =
         z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    STFTW_GALOIS_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[ring_automorphism] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`]
    GROUP_MUL_LINV) THEN
  MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`]
    GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `l:B ring`; `l:B ring`; `sg:B->B`;
    `group_inv (galois_group (k:A ring,l:B ring) h) sg`;
    `z:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
    ADELE_TRANSPORT_COMPOSE) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `l:B ring`; `l:B ring`;
    `group_inv (galois_group (k:A ring,l:B ring) h) sg`; `sg:B->B`;
    `z:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
    ADELE_TRANSPORT_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[ADELE_TRANSPORT_I]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses of the twisted statements pass from the generator sg to    *)
(* its inverse: the invariance of the central character, the stability of    *)
(* the level and of the bad set.                                             *)
(* ------------------------------------------------------------------------- *)

let STFTW_XINV_INVERSE = prove
 (`!(k:A ring) (l:B ring) h sg
    (xc:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex).
        cbd_cyclic_extension (k,l) h sg /\
        (!z. ring_unit (adele_ring l) z
             ==> xc(adele_transport (l,l) sg z) = xc z)
        ==> !z. ring_unit (adele_ring l) z
                ==> xc(adele_transport (l,l)
                         (group_inv (galois_group (k,l) h) sg) z) = xc z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "inv")) THEN
  X_GEN_TAC `z:((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool)` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    STFTW_GALOIS_AUTOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `group_inv (galois_group (k:A ring,l:B ring) h) sg`;
    `group_id(general_linear_group(adele_ring (l:B ring))):
     (((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
    SIGMA_ADELIC_ACT_DET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GROUP_ID]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  USE_THEN "inv" (MP_TAC o SPEC
   `adele_transport (l:B ring,l)
      (group_inv (galois_group (k:A ring,l) h) sg) z`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `z:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
    ADELE_TRANSPORT_GALOIS_INVERSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let STFTW_LEVEL_STABLE_INVERSE = prove
 (`!(k:A ring) (l:B ring) h sg
    (lev:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool).
        cbd_cyclic_extension (k,l) h sg /\
        lev SUBSET group_carrier(general_linear_group(adele_ring l)) /\
        (!x. x IN lev ==> sigma_adelic_act l sg x IN lev)
        ==> !x. x IN lev
                ==> sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x
                    IN lev`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st"))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
    MATCH_MP STFTW_INVERSE_POW) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  SUBGOAL_THEN
   `!n. ring_automorphism (l:B ring)
          (group_pow (galois_group (k:A ring,l) h) sg n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`; `n:num`]
      GROUP_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[IN_GALOIS_GROUP] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_automorphism (l:B ring) sg` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)` THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[group_pow; CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
  X_GEN_TAC `x:(((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  (SUBGOAL_THEN
    `(x:(((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
     group_carrier(general_linear_group(adele_ring (l:B ring)))`
   ASSUME_TAC THENL [STFTW_IN_SUBSET_TAC; ALL_TAC]) THENL
   [ASM_SIMP_TAC[SIGMA_ADELIC_ACT_ONE];
    MP_TAC(ISPECL
     [`l:B ring`; `sg:B->B`;
      `group_pow (galois_group (k:A ring,l:B ring) h) sg m`;
      `x:(((B->complex)->complex)#
          ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`]
      SIGMA_ADELIC_ACT_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "st" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let STFTW_PRIMES_STABLE_INVERSE = prove
 (`!(k:A ring) (l:B ring) h sg (s:(B->bool)->bool).
        cbd_cyclic_extension (k,l) h sg /\
        (!pr. pr IN s ==> IMAGE sg pr IN s)
        ==> !pr. pr IN s
                 ==> IMAGE (group_inv (galois_group (k,l) h) sg) pr IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
    MATCH_MP STFTW_INVERSE_POW) THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[group_pow; CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP));
              IMAGE_I; IMAGE_o] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_ASSUM MATCH_MP_TAC) THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* STF_PRIMES_ABOVE_STABLE: the set of the primes of l above a set of prime  *)
(* ideals of the ring of integers of k is stable under the Galois group      *)
(* (GALOIS_PRIME_FIBRE_IMAGE of FLT/orbscalar.ml).                           *)
(* ------------------------------------------------------------------------- *)

let STF_PRIMES_ABOVE_STABLE = prove
 (`!(k:A ring) (l:B ring) h sg sk pr.
    cbd_cyclic_extension (k,l) h sg /\ pr IN cbd_primes_above (k,l) h sk /\
    (!p. p IN sk ==> prime_ideal (ring_of_integers k) p)
    ==> IMAGE sg pr IN cbd_primes_above (k,l) h sk`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->bool`
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  EXISTS_TAC `prime_fibre (k:A ring,l:B ring) h p` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_PRIME_FIBRE_IMAGE THEN ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Terms and tactics shared by the proofs below: the variables of the        *)
(* statements at their types, the transport of a function by an automorphism *)
(* as a term, and the facts that every proof draws from the hypotheses       *)
(* cbd_cyclic_extension and cbd_measure_data.                                *)
(* ------------------------------------------------------------------------- *)

let stftw_s0 =
 `s0:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool`;;
let stftw_xc =
 `xc:((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->complex`;;
let stftw_nuz =
 `nuz:(((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))measure_space`;;
let stftw_omega =
 `omega:((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool)->bool`;;
let stftw_lev =
 `lev:(((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool`;;

let stftw_tb =
 `tb:((B->bool)#((B->bool)->complex)#((B->bool)->complex))#
     ((B->real)->complex^2^2->complex)#
     ((((B->complex)->complex)^2^2->complex)->complex)`;;
let stftw_fn (n:string) =
  mk_var(n,
   `:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`);;
let stftw_pt (n:string) =
  mk_var(n,
   `:(((B->complex)->complex)#
      ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`);;
let stftw_tau = `group_inv (galois_group (k:A ring,l:B ring) h) sg`;;
let stftw_in (x:term) (s:term) =
  mk_comb(mk_comb(mk_const("IN",[type_of x,`:A`]),x),s);;
let stftw_subset (s:term) (t:term) =
  mk_comb(mk_comb(mk_const("SUBSET",[fst(dest_fun_ty(type_of s)),`:A`]),
                  s),t);;
let stftw_cut =
  let tm =
   `\x. if x IN group_carrier(general_linear_group(adele_ring (l:B ring)))
        then (v:(((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                ->complex) (sigma_adelic_act l (a:B->B) x)
        else Cx(&0)` in
  fun (a:term) (v:term) ->
    vsubst [a,`a:B->B`; v,stftw_fn "v"] tm;;

(* number_field l, and the slab when cbd_measure_data is assumed.            *)

let (STFTW_BASICS_TAC:tactic) =
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(CONJUNCT2
      (GEN_REWRITE_RULE I [cbd_cyclic_extension] th)))) THEN
  TRY(FIRST_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_measure_data] th))));;

(* The cyclic extension with the inverse generator, and the invariance of    *)
(* the central character xc under it.                                        *)

let (STFTW_INVERSE_TAC:tactic) =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFTW_CYCLIC_INVERSE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; stftw_xc]
    STFTW_XINV_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The calculus of transports. For a function v on GL2 of the adeles of l    *)
(* and an automorphism a, the transport of v by a is the function that is    *)
(* v o (sigma_adelic_act l a) on GL2 and 0 elsewhere. First the facts used   *)
(* throughout: the Haar measure chosen by conv_op, the members of            *)
(* cbd_cont_members, the dependence of conv_op on the values on GL2 only.    *)
(* ------------------------------------------------------------------------- *)

let STFTW_HAAR_GL2 = prove
 (`!k:A ring.
        number_field k
        ==> haar_measure (general_linear_group(adele_ring k))
              (general_linear_topology (adele_ring k) (adele_topology k))
              ((@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               :((((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                measure_space) /\
            measure_carrier
              ((@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               :((((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
                measure_space) =
            group_carrier(general_linear_group(adele_ring k))`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [CONV_TAC SELECT_CONV THEN
    MATCH_MP_TAC EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[]]);;

let STFTW_CONV_OP_EQ_ON = prove
 (`!(k:A ring) f u u'.
        number_field k /\
        (!x. x IN group_carrier(general_linear_group(adele_ring k))
             ==> u x = u' x)
        ==> conv_op k f u = conv_op k f u'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[conv_op; FUN_EQ_THM] THEN
  X_GEN_TAC `gx:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[right_convolution] THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `(!x. x IN measure_carrier m ==> (f1:Z->complex) x = f2 x)
    ==> measure_integral m f1 = measure_integral m f2`) THEN
  ASM_SIMP_TAC[STFTW_HAAR_GL2] THEN
  X_GEN_TAC `y:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]);;

let STFTW_CONT_MEMBER_FACTS = prove
 (`!(k:A ring) s0 xc u.
        u IN cbd_cont_members k s0 xc
        ==> continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) u /\
            is_ls_xi_function k {x | ring_unit (adele_ring k) x} xc u /\
            (!x. ~(x IN group_carrier(general_linear_group(adele_ring k)))
                 ==> u x = Cx(&0))`,
  REWRITE_TAC[cbd_cont_members; cont_member_submodule; member_submodule;
              automorphic_function; is_ls_xi_function; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The transports by the generator and by its inverse undo each other on the *)
(* functions that vanish off GL2.                                            *)

let STFTW_CUT_CUT = prove
 (`!(k:A ring) (l:B ring) h sg v.
        cbd_cyclic_extension (k,l) h sg /\
        (!x. ~(x IN group_carrier(general_linear_group(adele_ring l)))
             ==> v x = Cx(&0))
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then if sigma_adelic_act l
                           (group_inv (galois_group (k,l) h) sg) x IN
                         group_carrier(general_linear_group(adele_ring l))
                      then v(sigma_adelic_act l sg
                              (sigma_adelic_act l
                                 (group_inv (galois_group (k,l) h) sg) x))
                      else Cx(&0)
                 else Cx(&0)) = v /\
            (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then if sigma_adelic_act l sg x IN
                         group_carrier(general_linear_group(adele_ring l))
                      then v(sigma_adelic_act l
                              (group_inv (galois_group (k,l) h) sg)
                              (sigma_adelic_act l sg x))
                      else Cx(&0)
                 else Cx(&0)) = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  CONJ_TAC THEN
  X_GEN_TAC `x:(((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
  ASM_CASES_TAC
   `(x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2) IN
    group_carrier(general_linear_group(adele_ring (l:B ring)))` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `x:(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`;
    `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN SIMP_TAC[]);;

(* The transport of a finite linear combination.                             *)

let STFTW_CUT_SPAN = prove
 (`!(l:B ring) (a:B->B) b w.
        w IN ips_span b
        ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then w(sigma_adelic_act l a x) else Cx(&0)) IN
            ips_span
             (IMAGE (\e x. if x IN
                             group_carrier(general_linear_group(adele_ring l))
                           then e(sigma_adelic_act l a x) else Cx(&0)) b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ips_span; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
   (X_CHOOSE_THEN
     `fs:num->(((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:num->complex`;
    `\(i:num) x. if x IN group_carrier(general_linear_group(adele_ring l))
                 then (fs:num->(((B->complex)->complex)#
                        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                        ->complex) i (sigma_adelic_act (l:B ring) a x)
                 else Cx(&0)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC
     `(fs:num->(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex) i` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:(((B->complex)->complex)#
                 ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]]);;

(* ------------------------------------------------------------------------- *)
(* A class space depends on the central character only through its values on *)
(* the ideles (every clause of the definition uses the character at units).  *)
(* ------------------------------------------------------------------------- *)

let STFTW_CLASS_SPACE_CHARACTER = prove
 (`!(k:A ring) s0 xc xc' lev s chis np ea eb chi cht.
        (!z. ring_unit (adele_ring k) z ==> xc' z = xc z)
        ==> cbd_class_space k s0 xc' lev s chis ((np,ea,eb),chi,cht) =
            cbd_class_space k s0 xc lev s chis ((np,ea,eb),chi,cht)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              adelic_cusp_form; automorphic_function] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  GEN_TAC THEN ASM_SIMP_TAC[RING_UNIT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* STF_SIGMA_CLASS: the transport by the inverse generator maps the class    *)
(* space of a table into the class space of the transported table, for a     *)
(* level and a bad set that are stable under the generator. The fact is      *)
(* FIB_CONJUGATE, applied to the automorphism tau with inverse sg; its       *)
(* level {x | tau x IN lev} is lev, its bad set {P | prime, IMAGE tau P IN   *)
(* s} is s, and its character xc o transport agrees with xc on the ideles.   *)
(* ------------------------------------------------------------------------- *)

let STF_SIGMA_CLASS = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 xc s lev np ea eb chi cht v.
    cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
    is_slab_fundamental_domain l alpha beta s0 /\ hecke_character l xc /\
        (!z. ring_unit (adele_ring l) z ==> xc(adele_transport (l,l) sg z) =
        xc z) /\
    cbd_level l s lev /\ (!x. x IN lev ==> (sigma_adelic_act l sg x) IN lev)
        /\
    (!pr. pr IN s ==> IMAGE sg pr IN s) /\ chi IN (cbd_ktypes l) /\
    v IN (cbd_class_space l s0 xc lev s (cbd_ktypes l) ((np,ea,eb),chi,cht))
    ==> (\x. if x IN group_carrier(general_linear_group(adele_ring l)) then
        v(sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x) else
        Cx(&0)) IN
        (cbd_class_space l s0 xc lev s (cbd_ktypes l) ((np,(\pr. ea(IMAGE
            (group_inv (galois_group (k,l) h) sg) pr)),(\pr. eb(IMAGE
            (group_inv (galois_group (k,l) h) sg) pr))),chi,(\fa. cht(\x. if
            x IN group_carrier(general_linear_group(infinite_adele_ring l))
            then fa(ring_matrix_map (infinite_adele_transport (l,l) sg) x)
            else Cx(&0)))))`,
  let x = stftw_pt "x" and v = stftw_fn "v" in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i ths) [0;1;2;3;4;5;8;9]) THEN
    LABEL_TAC "ls" (el 6 ths) THEN LABEL_TAC "ps" (el 7 ths)) THEN
  STFTW_BASICS_TAC THEN STFTW_INVERSE_TAC THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_cyclic_extension (k:A ring,l:B ring) h sg` THEN
    REWRITE_TAC[cbd_cyclic_extension] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    STFTW_GALOIS_AUTOMORPHISM) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(sg:B->B) o group_inv (galois_group (k:A ring,l:B ring) h) sg = I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`galois_group (k:A ring,l:B ring) h`; `sg:B->B`]
      GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
                CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
    ALL_TAC] THEN
  (* the level and the bad set are stable under tau *)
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
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "lt")] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `s:(B->bool)->bool`]
    STFTW_PRIMES_STABLE_INVERSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pt")] THEN
  (* the K-type is a weight type *)
  UNDISCH_TAC `chi IN cbd_ktypes (l:B ring)` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [cbd_ktypes] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:int`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  (* the conjugate by tau *)
  MP_TAC(ISPECL
   [`l:B ring`; stftw_tau; `sg:B->B`; `alpha:real`; `beta:real`; stftw_s0;
    stftw_xc; stftw_lev; `s:(B->bool)->bool`;
    `np:B->bool`; `ea:(B->bool)->complex`; `eb:(B->bool)->complex`;
    `wt:int`; `cht:(((B->complex)->complex)^2^2->complex)->complex`; v]
    FIB_CONJUGATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_const(rand(concl th)) &&
      fst(dest_const(rand(concl th))) = "I")) THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; I_THM] THEN SIMP_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `{gx | gx IN group_carrier(general_linear_group(adele_ring (l:B ring))) /\
          sigma_adelic_act l (group_inv (galois_group (k:A ring,l) h) sg) gx
          IN lev} = lev`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC x THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; x; x;
        `ring_1(adele_ring (l:B ring))`] STF_SIGMA_ACTION) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_UNIT_1];
        DISCH_THEN(SUBST1_TAC o SYM o el 3 o CONJUNCTS)] THEN
      USE_THEN "ls" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN CONJ_TAC THENL
       [STFTW_IN_SUBSET_TAC;
        USE_THEN "lt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers (l:B ring)) P /\
         IMAGE (group_inv (galois_group (k:A ring,l) h) sg) P IN s} = s`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN
       `P = IMAGE (sg:B->B)
              (IMAGE (group_inv (galois_group (k:A ring,l:B ring) h) sg) P)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[GSYM IMAGE_o; IMAGE_I]; ALL_TAC] THEN
      USE_THEN "ps" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o el 4 o CONJUNCTS o
          GEN_REWRITE_RULE I [cbd_level]) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        USE_THEN "pt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP STFTW_CLASS_SPACE_CHARACTER th]));;

(* ------------------------------------------------------------------------- *)
(* HAAR_MEASURE_AUTOMORPHISM_PUSHFORWARD,                                    *)
(* HAAR_MEASURE_AUTOMORPHISM_INTEGRAL. A group automorphism of finite order  *)
(* preserves a Haar measure: its modulus c satisfies c pow n = 1             *)
(* (HAAR_MODULUS_COMPOSE, HAAR_MODULUS_ID, HAAR_MODULUS_UNIQUE), so c = 1    *)
(* and the pushforward of the measure is the measure (HAAR_MODULUS_EQ_1);    *)
(* then the change of variables MEASURE_INTEGRAL_PUSHFORWARD.                *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_AUTOMORPHISM_PUSHFORWARD = prove
 (`!(gr:A group) top m (au:A->A) n.
        haar_measure gr top m /\ second_countable top /\
        group_automorphism gr au /\ homeomorphic_map (top,top) au /\
        ~(n = 0) /\ (!x. x IN group_carrier gr ==> ITER n au x = x)
        ==> pushforward_measure au (group_carrier gr) m = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (gr:A group)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure gr top (m:A measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. group_automorphism gr (ITER j (au:A->A)) /\
        homeomorphic_map (top,top) (ITER j au) /\
        haar_modulus gr top (ITER j au) = haar_modulus gr top au pow j`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_POINTLESS; real_pow] THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[group_automorphism; I_DEF; GROUP_ISOMORPHISM_ID];
        REWRITE_TAC[HOMEOMORPHIC_MAP_I];
        MATCH_MP_TAC HAAR_MODULUS_ID THEN
        EXISTS_TAC `m:A measure_space` THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM STRIP_ASSUME_TAC THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`gr:A group`; `gr:A group`; `gr:A group`; `ITER j (au:A->A)`;
          `au:A->A`] GROUP_ISOMORPHISM_COMPOSE) THEN
        ASM_REWRITE_TAC[GSYM group_automorphism];
        MATCH_MP_TAC HOMEOMORPHIC_MAP_COMPOSE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`gr:A group`; `top:A topology`; `m:A measure_space`; `au:A->A`;
          `ITER j (au:A->A)`] HAAR_MODULUS_COMPOSE) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `haar_modulus gr top (au:A->A) = &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`gr:A group`; `top:A topology`; `m:A measure_space`; `au:A->A`]
     HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `haar_modulus gr top (ITER n (au:A->A)) = &1` MP_TAC THENL
     [FIRST_ASSUM(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC o
        MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS) THEN
      MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [`m:A measure_space`; `u:A->bool`] THEN
      ASM_REWRITE_TAC[REAL_MUL_LID] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
      AP_TERM_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(!x. x IN s ==> (f:A->A) x = x) ==> IMAGE f s = s`) THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `u:A->bool`]
        MEASURE_FINITE_SUBSET_CARRIER) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`haar_modulus gr top (au:A->A)`; `n:num`]
        REAL_POW_EQ_1_IMP) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < haar_modulus gr top (au:A->A)` THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`gr:A group`; `top:A topology`; `m:A measure_space`; `au:A->A`]
   HAAR_MODULUS_EQ_1) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The entrywise map of a ring automorphism that is a homeomorphism for a    *)
(* topology on the ring and has finite order: an automorphism of the general *)
(* linear group, a homeomorphism of its topology, of finite order. (The      *)
(* first two parts are CR_ADELIC_GL_ISOMORPHISMS_RING_MATRIX_MAP of FLT      *)
(* /cbd_real_adelic.ml, the third is RING_MATRIX_MAP_ITER_FIXED of FLT/      *)
(* cbd_orb_normclass.ml: neither file is in the closure of this one.)        *)
(* ------------------------------------------------------------------------- *)

let STFTW_MATRIX_MAP_AUTOMORPHISM = prove
 (`!(r:A ring) (top:A topology) (f:A->A) f' n.
        ring_homomorphism (r,r) f /\ ring_homomorphism (r,r) f' /\
        (!x. x IN ring_carrier r ==> f'(f x) = x) /\
        (!x. x IN ring_carrier r ==> f(f' x) = x) /\
        topspace top = ring_carrier r /\
        continuous_map (top,top) f /\ continuous_map (top,top) f' /\
        (!x. x IN ring_carrier r ==> ITER n f x = x)
        ==> group_automorphism (general_linear_group r:(A^N^N)group)
              (ring_matrix_map f) /\
            homeomorphic_map
             (general_linear_topology r top:(A^N^N)topology,
              general_linear_topology r top) (ring_matrix_map f) /\
            (!m:A^N^N. m IN group_carrier(general_linear_group r)
                       ==> ITER n (ring_matrix_map f) m = m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_isomorphisms
      (general_linear_group r:(A^N^N)group,general_linear_group r)
      (ring_matrix_map (f:A->A),ring_matrix_map (f':A->A)) /\
    homeomorphic_maps
      (general_linear_topology r top:(A^N^N)topology,
       general_linear_topology r top)
      (ring_matrix_map f,ring_matrix_map f')`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_isomorphisms; homeomorphic_maps;
                TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP;
                 CONTINUOUS_MAP_GENERAL_LINEAR_MATRIX_MAP] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
    REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_automorphism] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM THEN
    EXISTS_TAC `ring_matrix_map (f':A->A):A^N^N->A^N^N` THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_MAP]) THEN
    SIMP_TAC[];
    X_GEN_TAC `m:A^N^N` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; ring_matrix] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j (q:A^N^N). ITER j (ring_matrix_map (f:A->A)) q =
                    ring_matrix_map (ITER j f) q`
     (fun th -> REWRITE_TAC[th])
    THENL
     [INDUCT_TAC THEN
      ASM_SIMP_TAC[ITER; CART_EQ; ring_matrix_map; LAMBDA_BETA];
      ALL_TAC] THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The generator of the cyclic extension has finite order.                   *)
(* ------------------------------------------------------------------------- *)

let STFTW_GENERATOR_ORDER = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> ?n. ~(n = 0) /\ group_pow (galois_group (k,l) h) sg n = I`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `group_element_order (galois_group (k:A ring,l:B ring) h) sg` THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_GROUP_ELEMENT_ORDER_NONZERO THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC STFTW_CYCLIC_FINITE THEN
    EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]]);;

(* ------------------------------------------------------------------------- *)
(* The transports of the adeles and of the infinite adeles by the generator  *)
(* and by its inverse: ring homomorphisms, continuous, inverse to each other *)
(* on the carrier, of finite order (ADELE_GALOIS_ACTION, INFINITE_ADELE_     *)
(* GALOIS_ACTION, GROUP_ACTION_LINV, GROUP_ACTION_RINV, GROUP_ACTION_ITER).  *)
(* ------------------------------------------------------------------------- *)

let stftw_adele (n:string) =
  mk_var(n,
   `:((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;

let STFTW_ACTION_FINITE_ORDER = prove
 (`!G s (a:A->X->X) p n x.
        group_action G s a /\ p IN group_carrier G /\
        group_pow G p n = group_id G /\ x IN s
        ==> ITER n (a p) x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `s:X->bool`; `a:A->X->X`; `p:A`; `x:X`; `n:num`]
   GROUP_ACTION_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_action]) THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let STFTW_TRANSPORT_BASE = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> ring_homomorphism (adele_ring l,adele_ring l)
              (adele_transport (l,l) sg) /\
            ring_homomorphism (adele_ring l,adele_ring l)
              (adele_transport (l,l) (group_inv (galois_group (k,l) h) sg)) /\
            continuous_map (adele_topology l,adele_topology l)
              (adele_transport (l,l) sg) /\
            continuous_map (adele_topology l,adele_topology l)
              (adele_transport (l,l) (group_inv (galois_group (k,l) h) sg)) /\
            (!z. z IN ring_carrier(adele_ring l)
                 ==> adele_transport (l,l)
                       (group_inv (galois_group (k,l) h) sg)
                       (adele_transport (l,l) sg z) = z) /\
            (!z. z IN ring_carrier(adele_ring l)
                 ==> adele_transport (l,l) sg
                       (adele_transport (l,l)
                          (group_inv (galois_group (k,l) h) sg) z) = z) /\
            ?n. ~(n = 0) /\
                !z. z IN ring_carrier(adele_ring l)
                    ==> ITER n (adele_transport (l,l) sg) z = z`,
  let z = stftw_adele "z" in
  REPEAT GEN_TAC THEN DISCH_TAC THEN STFTW_BASICS_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o
    MATCH_MP STFTW_GENERATOR_ORDER) THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (galois_group (k:A ring,l:B ring) h) sg IN
    group_carrier(galois_group (k,l) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gal")) THEN
  USE_THEN "gal" (MP_TAC o SPEC `sg:B->B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ring_automorphism]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM)
   (ASSUME_TAC o CONJUNCT1)) THEN
  USE_THEN "gal" (MP_TAC o
    SPEC `group_inv (galois_group (k:A ring,l:B ring) h) sg`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[ring_automorphism]] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM)
   (ASSUME_TAC o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC z THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_ACTION_LINV THEN
    EXISTS_TAC `ring_carrier(adele_ring (l:B ring))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC z THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_ACTION_RINV THEN
    EXISTS_TAC `ring_carrier(adele_ring (l:B ring))` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC z THEN
    DISCH_TAC THEN MATCH_MP_TAC STFTW_ACTION_FINITE_ORDER THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group (k:A ring,l:B ring) h`;
      `ring_carrier(adele_ring (l:B ring))`] THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]]);;

let STFTW_TRANSPORT_BASE_INF = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> ring_homomorphism (infinite_adele_ring l,infinite_adele_ring l)
              (infinite_adele_transport (l,l) sg) /\
            ring_homomorphism (infinite_adele_ring l,infinite_adele_ring l)
              (infinite_adele_transport (l,l)
                 (group_inv (galois_group (k,l) h) sg)) /\
            continuous_map
              (infinite_adele_topology l,infinite_adele_topology l)
              (infinite_adele_transport (l,l) sg) /\
            continuous_map
              (infinite_adele_topology l,infinite_adele_topology l)
              (infinite_adele_transport (l,l)
                 (group_inv (galois_group (k,l) h) sg)) /\
            (!z. z IN ring_carrier(infinite_adele_ring l)
                 ==> infinite_adele_transport (l,l)
                       (group_inv (galois_group (k,l) h) sg)
                       (infinite_adele_transport (l,l) sg z) = z) /\
            (!z. z IN ring_carrier(infinite_adele_ring l)
                 ==> infinite_adele_transport (l,l) sg
                       (infinite_adele_transport (l,l)
                          (group_inv (galois_group (k,l) h) sg) z) = z) /\
            ?n. ~(n = 0) /\
                !z. z IN ring_carrier(infinite_adele_ring l)
                    ==> ITER n (infinite_adele_transport (l,l) sg) z = z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o
    MATCH_MP STFTW_GENERATOR_ORDER) THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv (galois_group (k:A ring,l:B ring) h) sg IN
    group_carrier(galois_group (k,l) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    INFINITE_ADELE_GALOIS_ACTION) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "gal")) THEN
  USE_THEN "gal" (MP_TAC o SPEC `sg:B->B`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "gal" (MP_TAC o
    SPEC `group_inv (galois_group (k:A ring,l:B ring) h) sg`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT THEN
    MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_MAP_INFINITE_ADELE_TRANSPORT THEN
    MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:(B->complex)->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_ACTION_LINV THEN
    EXISTS_TAC `ring_carrier(infinite_adele_ring (l:B ring))` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:(B->complex)->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC GROUP_ACTION_RINV THEN
    EXISTS_TAC `ring_carrier(infinite_adele_ring (l:B ring))` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:(B->complex)->complex` THEN
    DISCH_TAC THEN MATCH_MP_TAC STFTW_ACTION_FINITE_ORDER THEN
    MAP_EVERY EXISTS_TAC
     [`galois_group (k:A ring,l:B ring) h`;
      `ring_carrier(infinite_adele_ring (l:B ring))`] THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)]]);;

(* ------------------------------------------------------------------------- *)
(* The automorphisms that the generator induces preserve the Haar measures   *)
(* (W1 of the mathematical note of the family): each is a group automorphism *)
(* and a homeomorphism of finite order, so HAAR_MEASURE_AUTOMORPHISM_        *)
(* PUSHFORWARD applies. First GL2 of the adeles with the chosen Haar         *)
(* measure.                                                                  *)
(* ------------------------------------------------------------------------- *)

let stftw_haar =
 `(@m. haar_measure (general_linear_group(adele_ring (l:B ring)))
         (general_linear_topology (adele_ring l) (adele_topology l)) m)
  :((((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)measure_space`;;

let stftw_gltop =
 `general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
  :((((B->complex)->complex)#
     ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2)topology`;;

let STFTW_HAAR_CARRIER = prove
 (`!(gr:A group) top m.
        haar_measure gr top m ==> measure_carrier m = group_carrier gr`,
  SIMP_TAC[haar_measure; left_invariant_measure]);;

let STFTW_PUSHFORWARD_INTEGRAL = prove
 (`!(p:A->A) c (m:A measure_space) (f:A->real^N).
        measure_carrier m = c /\ (!x. x IN c ==> p x IN c) /\
        pushforward_measure p c m = m
        ==> (measure_integrable m (\x. f(p x)) <=> measure_integrable m f) /\
            measure_integral m (\x. f(p x)) = measure_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:A->A`; `c:A->bool`; `m:A measure_space`; `f:A->real^N`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[o_DEF] THEN SIMP_TAC[]);;

let STFTW_SIGMA_GL2_PUSHFORWARD = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> group_automorphism (general_linear_group(adele_ring l))
              (sigma_adelic_act l sg) /\
            homeomorphic_map
              (general_linear_topology (adele_ring l) (adele_topology l),
               general_linear_topology (adele_ring l) (adele_topology l))
              (sigma_adelic_act l sg) /\
            pushforward_measure (sigma_adelic_act l sg)
              (group_carrier(general_linear_group(adele_ring l)))
              (@m. haar_measure (general_linear_group(adele_ring l))
                     (general_linear_topology (adele_ring l)
                                              (adele_topology l)) m) =
            (@m. haar_measure (general_linear_group(adele_ring l))
                   (general_linear_topology (adele_ring l)
                                            (adele_topology l)) m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STFTW_BASICS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFTW_TRANSPORT_BASE) THEN
  MP_TAC(ISPECL
   [`adele_ring (l:B ring)`; `adele_topology (l:B ring)`;
    `adele_transport (l:B ring,l) sg`;
    `adele_transport (l:B ring,l)
       (group_inv (galois_group (k:A ring,l) h) sg)`; `n:num`]
   (INST_TYPE [`:2`,`:N`] STFTW_MATRIX_MAP_AUTOMORPHISM)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_transport (l:B ring,l) sg) =
    sigma_adelic_act l sg`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; sigma_adelic_act]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAAR_MEASURE_AUTOMORPHISM_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [stftw_gltop; `n:num`] THEN
  ASM_SIMP_TAC[STFTW_HAAR_GL2;
               SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* The same for the ideles (the transport is continuous for the idele        *)
(* topology by IDELE_BASECHANGE_CLOSED_EMBEDDING), for the additive group of *)
(* the adeles, and for GL2 of the infinite adeles with arch_haar_gl2.        *)
(* ------------------------------------------------------------------------- *)

let STFTW_SIGMA_IDELE_PUSHFORWARD = prove
 (`!(k:A ring) (l:B ring) h sg nuz.
        cbd_cyclic_extension (k,l) h sg /\
        haar_measure (unit_group(adele_ring l)) (idele_topology l) nuz
        ==> pushforward_measure (adele_transport (l,l) sg)
              (group_carrier(unit_group(adele_ring l))) nuz = nuz`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFTW_TRANSPORT_BASE) THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l) (sg:B->B) /\
    ring_homomorphism (l,l)
      (group_inv (galois_group (k:A ring,l:B ring) h) sg)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
      STFTW_GALOIS_AUTOMORPHISM) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension]) THEN
      SIMP_TAC[];
      REWRITE_TAC[ring_automorphism] THEN
      SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_AUTOMORPHISM_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`idele_topology (l:B ring)`; `n:num`] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_automorphism] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM THEN
    EXISTS_TAC `adele_transport (l:B ring,l)
                  (group_inv (galois_group (k:A ring,l) h) sg)` THEN
    REWRITE_TAC[group_isomorphisms; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; RING_UNIT_IN_CARRIER];
    MP_TAC(ISPECL
     [`idele_topology (l:B ring)`; `idele_topology (l:B ring)`;
      `adele_transport (l:B ring,l) sg`;
      `adele_transport (l:B ring,l)
         (group_inv (galois_group (k:A ring,l) h) sg)`]
     HOMEOMORPHIC_MAPS_MAP) THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> q`) THEN
    REWRITE_TAC[homeomorphic_maps] THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
                 RING_UNIT_IN_CARRIER] THEN
    CONJ_TAC THEN MATCH_MP_TAC EMBEDDING_IMP_CONTINUOUS_MAP THEN
    ASM_SIMP_TAC[IDELE_BASECHANGE_CLOSED_EMBEDDING];
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

let STFTW_SIGMA_ADELE_PUSHFORWARD = prove
 (`!(k:A ring) (l:B ring) h sg mA.
        cbd_cyclic_extension (k,l) h sg /\
        haar_measure (ring_additive_group(adele_ring l)) (adele_topology l) mA
        ==> pushforward_measure (adele_transport (l,l) sg)
              (group_carrier(ring_additive_group(adele_ring l))) mA = mA`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFTW_TRANSPORT_BASE) THEN
  MATCH_MP_TAC HAAR_MEASURE_AUTOMORPHISM_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC [`adele_topology (l:B ring)`; `n:num`] THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY; RING_ADDITIVE_GROUP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_automorphism] THEN
    MATCH_MP_TAC GROUP_ISOMORPHISMS_IMP_ISOMORPHISM THEN
    EXISTS_TAC `adele_transport (l:B ring,l)
                  (group_inv (galois_group (k:A ring,l) h) sg)` THEN
    REWRITE_TAC[group_isomorphisms; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP];
    MP_TAC(ISPECL
     [`adele_topology (l:B ring)`; `adele_topology (l:B ring)`;
      `adele_transport (l:B ring,l) sg`;
      `adele_transport (l:B ring,l)
         (group_inv (galois_group (k:A ring,l) h) sg)`]
     HOMEOMORPHIC_MAPS_MAP) THEN
    MATCH_MP_TAC(TAUT `p ==> (p <=> q /\ r) ==> q`) THEN
    REWRITE_TAC[homeomorphic_maps] THEN
    ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY]]);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the infinite adeles with arch_haar_gl2 (a Haar measure: the proof  *)
(* of SPM_ARCH_HAAR_GL2 of FLT/archsplittheta.ml, a file that is not         *)
(* under the needs lines of this one), and STF_SIGMA_HAAR.                   *)
(* ------------------------------------------------------------------------- *)

let STFTW_SIGMA_ARCH_PUSHFORWARD = prove
 (`!(k:A ring) (l:B ring) h sg.
        cbd_cyclic_extension (k,l) h sg
        ==> group_automorphism
              (general_linear_group(infinite_adele_ring l)
               :(((B->complex)->complex)^2^2)group)
              (ring_matrix_map (infinite_adele_transport (l,l) sg)) /\
            pushforward_measure
              (ring_matrix_map (infinite_adele_transport (l,l) sg))
              (group_carrier(general_linear_group(infinite_adele_ring l)))
              (arch_haar_gl2 l) = arch_haar_gl2 l /\
            measure_carrier (arch_haar_gl2 l) =
            group_carrier(general_linear_group(infinite_adele_ring l))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN STFTW_BASICS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFTW_TRANSPORT_BASE_INF) THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (l:B ring)`; `infinite_adele_topology (l:B ring)`;
    `infinite_adele_transport (l:B ring,l) sg`;
    `infinite_adele_transport (l:B ring,l)
       (group_inv (galois_group (k:A ring,l) h) sg)`; `n:num`]
   (INST_TYPE [`:2`,`:N`] STFTW_MATRIX_MAP_AUTOMORPHISM)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `haar_measure (general_linear_group(infinite_adele_ring (l:B ring)))
      (general_linear_topology (infinite_adele_ring l)
         (infinite_adele_topology l)) (arch_haar_gl2 l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[arch_haar_gl2] THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[EXISTS_HAAR_MEASURE_GL2_INFINITE_ADELE_NUMBER_FIELD];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_AUTOMORPHISM_PUSHFORWARD THEN
    MAP_EVERY EXISTS_TAC
     [`general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology l)
       :(((B->complex)->complex)^2^2)topology`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY THEN
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY;
                 SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
    MATCH_MP_TAC STFTW_HAAR_CARRIER THEN
    EXISTS_TAC
     `general_linear_topology (infinite_adele_ring (l:B ring))
         (infinite_adele_topology l)
       :(((B->complex)->complex)^2^2)topology` THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let STFTW_AUTOMORPHISM_CARRIER = prove
 (`!(gr:A group) au.
        group_automorphism gr au
        ==> !x. x IN group_carrier gr ==> au x IN group_carrier gr`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* STF_SIGMA_HAAR: the four changes of variable by the generator.            *)
(* ------------------------------------------------------------------------- *)

let STF_SIGMA_HAAR = prove
 (`!(k:A ring) (l:B ring) h sg nuz mA
     (hg:((((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2->complex))
     (hz:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))->complex)
   (ht:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
       bool))->complex) (ha:((B->complex)->complex)^2^2->complex).
    cbd_cyclic_extension (k,l) h sg /\
    haar_measure (unit_group(adele_ring l)) (idele_topology l) nuz /\
    haar_measure (ring_additive_group(adele_ring l)) (adele_topology l) mA
    ==> ((measure_integrable (@m. haar_measure
        (general_linear_group(adele_ring l)) (general_linear_topology
        (adele_ring l) (adele_topology l)) m) (\x. hg (sigma_adelic_act l sg
        x)) <=>
          measure_integrable (@m. haar_measure
              (general_linear_group(adele_ring l)) (general_linear_topology
              (adele_ring l) (adele_topology l)) m) hg) /\
         measure_integral (@m. haar_measure (general_linear_group(adele_ring
             l)) (general_linear_topology (adele_ring l) (adele_topology l))
             m) (\x. hg (sigma_adelic_act l sg x)) =
         measure_integral (@m. haar_measure (general_linear_group(adele_ring
             l)) (general_linear_topology (adele_ring l) (adele_topology l))
             m) hg) /\
        ((measure_integrable nuz (\z. hz(adele_transport (l,l) sg z)) <=>
          measure_integrable nuz hz) /\
         measure_integral nuz (\z. hz(adele_transport (l,l) sg z)) =
         measure_integral nuz hz) /\
        ((measure_integrable mA (\t. ht(adele_transport (l,l) sg t)) <=>
          measure_integrable mA ht) /\
         measure_integral mA (\t. ht(adele_transport (l,l) sg t)) =
         measure_integral mA ht) /\
        ((measure_integrable (arch_haar_gl2 l)
            (\x. ha(ring_matrix_map (infinite_adele_transport (l,l) sg) x))
                <=>
          measure_integrable (arch_haar_gl2 l) ha) /\
         measure_integral (arch_haar_gl2 l)
           (\x. ha(ring_matrix_map (infinite_adele_transport (l,l) sg) x)) =
         measure_integral (arch_haar_gl2 l) ha)`,
  let z = stftw_adele "z" in
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFTW_TRANSPORT_BASE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    STFTW_SIGMA_GL2_PUSHFORWARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP STFTW_AUTOMORPHISM_CARRIER)
   (ASSUME_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    STFTW_SIGMA_ARCH_PUSHFORWARD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP STFTW_AUTOMORPHISM_CARRIER) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; stftw_nuz]
    STFTW_SIGMA_IDELE_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    mk_var("mA",type_of stftw_nuz)] STFTW_SIGMA_ADELE_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  let split_tac =
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONJ_TAC]] in
  split_tac THEN MATCH_MP_TAC STFTW_PUSHFORWARD_INTEGRAL THENL
   [EXISTS_TAC
     `group_carrier(general_linear_group(adele_ring (l:B ring)))
      :(((B->complex)->complex)#
        ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->bool` THEN
    ASM_SIMP_TAC[STFTW_HAAR_GL2];
    EXISTS_TAC `group_carrier(unit_group(adele_ring (l:B ring)))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC STFTW_HAAR_CARRIER THEN
      EXISTS_TAC `idele_topology (l:B ring)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN X_GEN_TAC z THEN
      DISCH_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC
     `group_carrier(ring_additive_group(adele_ring (l:B ring)))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC STFTW_HAAR_CARRIER THEN
      EXISTS_TAC `adele_topology (l:B ring)` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN X_GEN_TAC z THEN
      DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC
     `group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
      :((B->complex)->complex)^2^2->bool` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The preimage of a fundamental domain under a measure preserving map p is  *)
(* a fundamental domain when p is equivariant for a bijection perm of the    *)
(* acting set: p(act z x) = act (perm z) (p x).                              *)
(* (FUNDAMENTAL_DOMAIN_PUSHFORWARD_TRANSFER of                               *)
(* FLT/spectralcuspintegral.ml is the case perm = identity; the proof        *)
(* follows that one.)                                                        *)
(* ------------------------------------------------------------------------- *)

let FUNDAMENTAL_DOMAIN_PUSHFORWARD_TRANSFER_EQUIVARIANT = prove
 (`!(h:B->bool) (act:B->A->A) (m:A measure_space) (n:A measure_space)
    (p:A->A) (perm:B->B) (s:A->bool).
        fundamental_domain h act m s /\
        (!x. x IN measure_carrier n ==> p x IN measure_carrier m) /\
        pushforward_measure p (measure_carrier m) n = m /\
        (!z. z IN h ==> perm z IN h) /\
        (!z. z IN h ==> ?w. w IN h /\ perm w = z) /\
        (!z w. z IN h /\ w IN h /\ perm z = perm w ==> z = w) /\
        (!z x. z IN h /\ x IN measure_carrier n
               ==> act z x IN measure_carrier n /\
                   p(act z x) = act (perm z) (p x))
        ==> fundamental_domain h act n
              {x | x IN measure_carrier n /\ p x IN s}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 ths; el 1 ths; el 2 ths] THEN
    LABEL_TAC "in" (el 3 ths) THEN LABEL_TAC "su" (el 4 ths) THEN
    LABEL_TAC "inj" (el 5 ths) THEN LABEL_TAC "eq" (el 6 ths)) THEN
  MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                 `n:A measure_space`] PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `fundamental_domain (h:B->bool) (act:B->A->A) m s` THEN
  REWRITE_TAC[fundamental_domain] THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ae") (LABEL_TAC "nu"))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`p:A->A`; `measure_carrier(m:A measure_space)`;
                   `n:A measure_space`;
                   `\x:A. ?z:B. z IN h /\ (act:B->A->A) z x IN s`]
      MEASURE_AE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[measure_ae; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    USE_THEN "su" (MP_TAC o SPEC `z:B`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `w:B` THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`z:B`; `w:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `{x:A | x IN measure_carrier n /\
                       p x IN IMAGE ((act:B->A->A) ((perm:B->B) z)) s INTER
                              IMAGE (act (perm w)) s}` THEN
    CONJ_TAC THENL
     [USE_THEN "nu" (MP_TAC o SPECL [`(perm:B->B) z`; `(perm:B->B) w`]) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
        UNDISCH_TAC `~(z:B = w)` THEN REWRITE_TAC[] THEN
        USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[measure_null; IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_cond o lhs o concl)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The transport by the generator maps a fundamental domain of the ideles    *)
(* for the principal ideles to a fundamental domain (the idele half of       *)
(* STF_SIGMA_DOMAIN): the transfer above at p = perm = the transport by the  *)
(* inverse generator.                                                        *)
(* ------------------------------------------------------------------------- *)

let STFTW_PRINCIPAL_IDELES_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) h f.
        number_field l /\ f IN group_carrier(galois_group (k,l) h)
        ==> (!z. z IN principal_ideles l ==> ring_unit (adele_ring l) z) /\
            (!z. z IN principal_ideles l
                 ==> adele_transport (l,l) f z IN principal_ideles l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `l:B ring` PRINCIPAL_IDELES_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    REWRITE_TAC[principal_ideles; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] ADELE_GALOIS_ACTION) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `(f:B->B) y` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[]]);;

let STFTW_SIGMA_DOMAIN_IDELES = prove
 (`!(k:A ring) (l:B ring) h sg nuz omega.
        cbd_cyclic_extension (k,l) h sg /\
        haar_measure (unit_group(adele_ring l)) (idele_topology l) nuz /\
        fundamental_domain (principal_ideles l) (ring_mul (adele_ring l)) nuz
          omega
        ==> fundamental_domain (principal_ideles l) (ring_mul (adele_ring l))
              nuz (IMAGE (adele_transport (l,l) sg) omega)`,
  let z = stftw_adele "z" and w = stftw_adele "w" and x = stftw_adele "x" in
  let tsg = `adele_transport (l:B ring,l) sg`
  and ttau = `adele_transport (l:B ring,l)
                (group_inv (galois_group (k:A ring,l) h) sg)`
  and om = mk_var("omega",mk_fun_ty (type_of(stftw_adele "z")) bool_ty) in
  let unit_tac = MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
                 EXISTS_TAC `adele_ring (l:B ring)` THEN ASM_REWRITE_TAC[] in
  let carrier_tac =
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN USE_THEN "pu" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fd"))) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP STFTW_TRANSPORT_BASE th) in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "i1" (el 4 ths) THEN LABEL_TAC "i2" (el 5 ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP STFTW_CYCLIC_INVERSE) THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h) /\
    group_inv (galois_group (k,l) h) sg IN
    group_carrier(galois_group (k,l) h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `cbd_cyclic_extension (k:A ring,l:B ring) h sg`;
      UNDISCH_TAC
       `cbd_cyclic_extension (k:A ring,l:B ring) h
          (group_inv (galois_group (k,l) h) sg)`] THEN
    REWRITE_TAC[cbd_cyclic_extension] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`]
    STFTW_PRINCIPAL_IDELES_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pu") (LABEL_TAC "ps"))] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; stftw_tau]
    STFTW_PRINCIPAL_IDELES_TRANSPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "pt" o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `measure_carrier nuz = {z | ring_unit (adele_ring (l:B ring)) z}`
  (LABEL_TAC "car") THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (l:B ring))`; `idele_topology (l:B ring)`;
      stftw_nuz] STFTW_HAAR_CARRIER) THEN
    ASM_REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; stftw_tau; stftw_nuz]
    STFTW_SIGMA_IDELE_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    REWRITE_TAC[UNIT_GROUP] THEN DISCH_THEN(LABEL_TAC "pf")] THEN
  SUBGOAL_THEN
   (mk_forall(x,mk_imp(stftw_in x om,
      mk_comb(`ring_unit (adele_ring (l:B ring))`,x))))
  (LABEL_TAC "om") THENL
   [USE_THEN "fd" (MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER o
      CONJUNCT1 o GEN_REWRITE_RULE I [fundamental_domain]) THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th; SUBSET; IN_ELIM_THM]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`principal_ideles (l:B ring)`; `ring_mul (adele_ring (l:B ring))`;
    stftw_nuz; stftw_nuz; ttau; ttau; om]
   FUNDAMENTAL_DOMAIN_PUSHFORWARD_TRANSFER_EQUIVARIANT) THEN
  USE_THEN "car" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fd" ACCEPT_TAC;
      X_GEN_TAC x THEN DISCH_TAC THEN unit_tac;
      USE_THEN "pf" ACCEPT_TAC;
      USE_THEN "pt" ACCEPT_TAC;
      X_GEN_TAC z THEN DISCH_TAC THEN EXISTS_TAC (mk_comb(tsg,z)) THEN
      CONJ_TAC THENL
       [USE_THEN "ps" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "i1" MATCH_MP_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
        USE_THEN "pu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [z; w] THEN STRIP_TAC THEN
      USE_THEN "i2" (fun th -> MP_TAC(SPEC z th) THEN MP_TAC(SPEC w th)) THEN
      ANTS_TAC THENL [carrier_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ANTS_TAC THENL [carrier_tac; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [z; x] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring (l:B ring)) z` ASSUME_TAC THENL
       [USE_THEN "pu" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL] THEN
      MP_TAC(ISPECL
       [`adele_ring (l:B ring)`; `adele_ring (l:B ring)`; ttau]
       RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC x THEN
  EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC (mk_comb(ttau,x)) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "i2" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_THEN w (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `ring_unit (adele_ring (l:B ring)) w` ASSUME_TAC THENL
     [USE_THEN "om" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [unit_tac;
      USE_THEN "i1" (MP_TAC o SPEC w) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]]);;

(* ------------------------------------------------------------------------- *)
(* The GL2 half of STF_SIGMA_DOMAIN. The action of an element of the Galois  *)
(* group maps the global points to global points (SIGMA_ADELIC_ACT_GLOBAL_   *)
(* POINTS).                                                                  *)
(* ------------------------------------------------------------------------- *)

let STFTW_SIGMA_GLOBAL_POINTS = prove
 (`!(k:A ring) (l:B ring) h f z.
        number_field l /\ f IN group_carrier(galois_group (k,l) h) /\
        z IN IMAGE (ring_matrix_map (adele_map l))
                   (group_carrier(general_linear_group l:(B^2^2)group))
        ==> sigma_adelic_act l f z IN
            IMAGE (ring_matrix_map (adele_map l))
                  (group_carrier(general_linear_group l:(B^2^2)group))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B^2^2`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`]
    STFTW_GALOIS_AUTOMORPHISM) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  EXISTS_TAC `ring_matrix_map (f:B->B) (q:B^2^2)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SIGMA_ADELIC_ACT_GLOBAL_POINTS THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `f:B->B`]
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_RING_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The action of the generator maps a slab fundamental domain to a slab      *)
(* fundamental domain: the transfer at the global points acting on the slab, *)
(* p = perm = the action of the inverse generator (it preserves the Haar     *)
(* measure restricted to the slab: PUSHFORWARD_RESTRICT_MEASURE_PREIMAGE).   *)
(* ------------------------------------------------------------------------- *)

let STFTW_SIGMA_DOMAIN_GL2 = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0.
        cbd_cyclic_extension (k,l) h sg /\
        is_slab_fundamental_domain l alpha beta s0
        ==> is_slab_fundamental_domain l alpha beta
              (IMAGE (sigma_adelic_act l sg) s0)`,
  let x = stftw_pt "x" and y = stftw_pt "y" and z = stftw_pt "z"
  and w = stftw_pt "w" in
  let sa = `sigma_adelic_act (l:B ring) sg`
  and ta = `sigma_adelic_act (l:B ring)
              (group_inv (galois_group (k:A ring,l) h) sg)`
  and slab = `det_norm_slab (l:B ring) alpha beta`
  and gam = `IMAGE (ring_matrix_map (adele_map (l:B ring)))
               (group_carrier(general_linear_group l:(B^2^2)group))`
  and one = `ring_1(adele_ring (l:B ring))` in
  let rm = mk_icomb(mk_icomb(`restrict_measure:(C)measure_space->(C->bool)
                                ->(C)measure_space`,stftw_haar),slab) in
  let act = mk_abs(mk_var("a",type_of x),mk_abs(mk_var("b",type_of x),
              list_mk_comb(`ring_matrix_mul (adele_ring (l:B ring))
                 :(((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                  ->(((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2
                  ->(((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`,
               [mk_var("a",type_of x); mk_var("b",type_of x)]))) in
  let fst_lemma = MESON[]
   `(!z:C. P z ==> Q z /\ R z) ==> (!z. P z ==> Q z)` in
  let gam_tac =
    USE_THEN "g1" (fun th -> MATCH_MP_TAC(MATCH_MP fst_lemma th)) THEN
    FIRST_ASSUM ACCEPT_TAC
  and slab_tac =
    USE_THEN "s0" (fun th -> MATCH_MP_TAC(MATCH_MP fst_lemma th)) THEN
    FIRST_ASSUM ACCEPT_TAC in
  let img_tac =
    SUBGOAL_THEN (stftw_in w slab) ASSUME_TAC THENL
     [USE_THEN "ss" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "s0" (MP_TAC o SPEC w) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "a" (MP_TAC o SPEC w) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sl")) THEN
  STFTW_BASICS_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFTW_CYCLIC_INVERSE) THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (k:A ring,l:B ring) h) /\
    group_inv (galois_group (k,l) h) sg IN
    group_carrier(galois_group (k,l) h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `cbd_cyclic_extension (k:A ring,l:B ring) h sg`;
      UNDISCH_TAC
       `cbd_cyclic_extension (k:A ring,l:B ring) h
          (group_inv (galois_group (k,l) h) sg)`] THEN
    REWRITE_TAC[cbd_cyclic_extension] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(adele_ring (l:B ring)))
        ==> sigma_adelic_act l sg x IN
            group_carrier(general_linear_group(adele_ring l)) /\
            sigma_adelic_act l (group_inv (galois_group (k:A ring,l) h) sg) x
            IN group_carrier(general_linear_group(adele_ring l)) /\
            sigma_adelic_act l (group_inv (galois_group (k,l) h) sg)
              (sigma_adelic_act l sg x) = x /\
            sigma_adelic_act l sg
              (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x) =
            x /\
            idele_norm l (ring_matrix_det (adele_ring l)
                            (sigma_adelic_act l sg x)) =
            idele_norm l (ring_matrix_det (adele_ring l) x)`
  (LABEL_TAC "a") THENL
   [X_GEN_TAC x THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; x; x; one]
      STF_SIGMA_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(general_linear_group(adele_ring (l:B ring))) /\
          y IN group_carrier(general_linear_group(adele_ring l))
          ==> sigma_adelic_act l (group_inv (galois_group (k:A ring,l) h) sg)
                (ring_matrix_mul (adele_ring l) x y) =
              ring_matrix_mul (adele_ring l)
                (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x)
                (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) y) /\
              idele_norm l (ring_matrix_det (adele_ring l)
                (sigma_adelic_act l (group_inv (galois_group (k,l) h) sg) x)) =
              idele_norm l (ring_matrix_det (adele_ring l) x)`
  (LABEL_TAC "b") THENL
   [MAP_EVERY X_GEN_TAC [x; y] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; stftw_tau; x; y; one]
      STF_SIGMA_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_UNIT_1]; SIMP_TAC[]];
    ALL_TAC] THEN
  (* the slab, the global points *)
  SUBGOAL_THEN
   `!x. x IN det_norm_slab (l:B ring) alpha beta
        ==> x IN group_carrier(general_linear_group(adele_ring l)) /\
            alpha <= idele_norm l (ring_matrix_det (adele_ring l) x) /\
            idele_norm l (ring_matrix_det (adele_ring l) x) <= beta`
  (LABEL_TAC "s0") THENL
   [REWRITE_TAC[det_norm_slab; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(adele_ring (l:B ring))) /\
        alpha <= idele_norm l (ring_matrix_det (adele_ring l) x) /\
        idele_norm l (ring_matrix_det (adele_ring l) x) <= beta
        ==> x IN det_norm_slab l alpha beta`
  (LABEL_TAC "s1") THENL
   [REWRITE_TAC[det_norm_slab; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `alpha:real`; `beta:real`; stftw_s0]
    GL2_GLOBAL_POINTS_SLAB_GROUP_FACTS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sl" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    LABEL_TAC "gs"
     (CONJUNCT1(GEN_REWRITE_RULE I [subgroup_of] (el 0 ths))) THEN
    LABEL_TAC "sm" (el 3 ths)) THEN
  USE_THEN "sl" (fun th ->
    let ths = CONJUNCTS(GEN_REWRITE_RULE I [is_slab_fundamental_domain] th) in
    ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
    LABEL_TAC "ss" (el 2 ths) THEN LABEL_TAC "fd" (el 3 ths)) THEN
  SUBGOAL_THEN
   `!z. z IN IMAGE (ring_matrix_map (adele_map (l:B ring)))
               (group_carrier(general_linear_group l:(B^2^2)group))
        ==> z IN group_carrier(general_linear_group(adele_ring l)) /\
            idele_norm l (ring_matrix_det (adele_ring l) z) = &1`
  (LABEL_TAC "g1") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `q:B^2^2` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "gs" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC IDELE_NORM_DET_GLOBAL_POINTS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the inverse action maps the slab to itself *)
  SUBGOAL_THEN (mk_forall(x,mk_imp(stftw_in x slab,
                  stftw_in (mk_comb(ta,x)) slab)))
  (LABEL_TAC "ts") THENL
   [X_GEN_TAC x THEN DISCH_TAC THEN
    USE_THEN "s0" (MP_TAC o SPEC x) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "a" (MP_TAC o SPEC x) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "b" (MP_TAC o SPECL [x; x]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the restricted measure is preserved by the inverse action *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; stftw_tau]
    STFTW_SIGMA_GL2_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "p0" o CONJUNCT2 o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `{x | x IN group_carrier(general_linear_group(adele_ring (l:B ring))) /\
         sigma_adelic_act l (group_inv (galois_group (k:A ring,l) h) sg) x
         IN det_norm_slab l alpha beta} =
    det_norm_slab l alpha beta`
  (LABEL_TAC "pre") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC x THEN EQ_TAC THENL
     [STRIP_TAC THEN
      USE_THEN "s0" (MP_TAC o SPEC (mk_comb(ta,x))) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "b" (MP_TAC o SPECL [x; x]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      STRIP_TAC THEN USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN CONJ_TAC THENL
       [slab_tac; USE_THEN "ts" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [stftw_haar; stftw_haar; ta; slab]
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
      USE_THEN "sm" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "pf")] THEN
  MP_TAC(ISPECL [stftw_haar; slab] RESTRICT_MEASURE) THEN
  ANTS_TAC THENL
   [USE_THEN "sm" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "rc" o CONJUNCT1)] THEN
  (* the transfer *)
  MP_TAC(ISPECL [gam; act; rm; rm; ta; ta; stftw_s0]
    FUNDAMENTAL_DOMAIN_PUSHFORWARD_TRANSFER_EQUIVARIANT) THEN
  USE_THEN "rc" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fd" ACCEPT_TAC;
      USE_THEN "ts" ACCEPT_TAC;
      USE_THEN "pf" ACCEPT_TAC;
      X_GEN_TAC z THEN DISCH_TAC THEN
      MATCH_MP_TAC STFTW_SIGMA_GLOBAL_POINTS THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC z THEN DISCH_TAC THEN EXISTS_TAC (mk_comb(sa,z)) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC STFTW_SIGMA_GLOBAL_POINTS THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
        USE_THEN "a" (MP_TAC o SPEC z) THEN
        ANTS_TAC THENL [gam_tac; SIMP_TAC[]]];
      MAP_EVERY X_GEN_TAC [z; w] THEN STRIP_TAC THEN
      USE_THEN "a" (fun th -> MP_TAC(SPEC z th) THEN MP_TAC(SPEC w th)) THEN
      ANTS_TAC THENL
       [gam_tac; DISCH_THEN(SUBST1_TAC o SYM o el 3 o CONJUNCTS)] THEN
      ANTS_TAC THENL
       [gam_tac; DISCH_THEN(SUBST1_TAC o SYM o el 3 o CONJUNCTS)] THEN
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [z; x] THEN STRIP_TAC THEN
      USE_THEN "g1" (MP_TAC o SPEC z) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      USE_THEN "s0" (MP_TAC o SPEC x) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
      CONJ_TAC THENL
       [USE_THEN "s1" MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; z; x] IDELE_NORM_DET_RING_MATRIX_MUL) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[REAL_MUL_LID] THEN
        REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
        MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
        USE_THEN "b" (MP_TAC o SPECL [z; x]) THEN
        ANTS_TAC THENL
         [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]]];
    ALL_TAC] THEN
  (* the preimage of s0 is the image of s0; the assembly *)
  SUBGOAL_THEN
   `{x | x IN det_norm_slab (l:B ring) alpha beta /\
         sigma_adelic_act l (group_inv (galois_group (k:A ring,l) h) sg) x
         IN s0} =
    IMAGE (sigma_adelic_act l sg) s0`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC x THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC (mk_comb(ta,x)) THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "a" (MP_TAC o SPEC x) THEN
      ANTS_TAC THENL [slab_tac; SIMP_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN w (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      img_tac THEN CONJ_TAC THENL
       [USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[is_slab_fundamental_domain] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC w THEN DISCH_TAC THEN img_tac THEN
  USE_THEN "s1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* STF_SIGMA_DOMAIN: the measure data transported by the generator.          *)
(* ------------------------------------------------------------------------- *)

let STF_SIGMA_DOMAIN = prove
 (`!(k:A ring) (l:B ring) h sg alpha beta s0 nuz omega.
    cbd_cyclic_extension (k,l) h sg /\ cbd_measure_data l alpha beta s0 nuz
        omega
    ==> cbd_measure_data l alpha beta (IMAGE (sigma_adelic_act l sg) s0) nuz
          (IMAGE (adele_transport (l,l) sg) omega)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_measure_data] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC STFTW_SIGMA_DOMAIN_GL2 THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC STFTW_SIGMA_DOMAIN_IDELES THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral operator of a kernel that is transported in its first        *)
(* variable and cut off is the transport of the integral operator.           *)
(* ------------------------------------------------------------------------- *)

let STFTW_CUT_KERNEL_OPERATOR = prove
 (`!(l:B ring) (a:B->B) (m:C measure_space) ker u.
        integral_operator m
          (\p. if FST p IN group_carrier(general_linear_group(adele_ring l))
               then ker(sigma_adelic_act l a (FST p),SND p) else Cx(&0)) u =
        (\x. if x IN group_carrier(general_linear_group(adele_ring l))
             then integral_operator m ker u (sigma_adelic_act l a x)
             else Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integral_operator; FUN_EQ_THM; FST; SND] THEN
  X_GEN_TAC `x:(((B->complex)->complex)#
               ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

(* The term conv_op l f v (used by FLT/cbd_stf_twisted_member.ml and by      *)
(* FLT/cbd_stf_twisted_spectral.ml).                                         *)

let stftw_convop =
  let c = `conv_op (l:B ring)` in
  fun (f:term) (v:term) -> list_mk_comb(c,[f;v]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_stf_twisted_saved_interface;;
type_invention_error := cbd_stf_twisted_saved_tie;;
