(* ========================================================================= *)
(* The Euler factorization of the Rankin-Selberg integral                    *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(*   RS_ZETA_EULER     for two nonzero members x1, x2 of spherical class     *)
(*                     spaces there is a position (Haar measure and domain   *)
(*                     of the ideles, a tensor, a level, members y1, y2 of   *)
(*                     the class spaces of the same tables, base points g1,  *)
(*                     g2) at which the Rankin-Selberg integral is a         *)
(*                     positive constant times two integrals over the        *)
(*                     infinite ideles times the partial Euler product.      *)
(*                                                                           *)
(* The position. sb = the bad sets of the two forms, the primes of the       *)
(* different and the primes with non unitary parameters (RSP_SB). Base       *)
(* points: RS_WHITTAKER_NONZERO_BASE gives a point arch(y) g1 where the      *)
(* Whittaker function is not 0; y = b c with b upper triangular and c row    *)
(* isometries (INFINITE_ADELE_GL2_IWASAWA), arch(c) commutes with g1 and is  *)
(* removed by sphericity (RS_MEMBER_SPHERICAL), arch(b) = n(x) z(u) d(t)     *)
(* (RSP_BASE_POINT). f_i = the right translate of x_i by g_i (RS_TRANSLATE). *)
(* Ideles: d0 with positive valuation exactly on sb (RSP_LEVEL_IDELE), then  *)
(* multiples by integral finite adeles from RS_LEVEL_PRINCIPAL (level of     *)
(* f2), RS_WHITTAKER_CUTOFF_ALL (y1 = the cut-off of f1) and RS_LEVEL_       *)
(* PRINCIPAL again (the common level Ub, an intersection: RSS_LEVEL_INTER);  *)
(* the valuations stay positive on sb (RSP_POS_MUL). y2 = f2. The measures:  *)
(* EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD (FLT/idele_haarexist.ml, the       *)
(* one needs line beyond those of the family) and EXISTS_FUNDAMENTAL_DOMAIN_ *)
(* PRINCIPAL_IDELES_INTEGRABLE.                                              *)
(*                                                                           *)
(* The orthogonality clause (RSP_ORTH_COMBINATION): y1 is a finite           *)
(* combination of right translates of x1 by finite elements, y2 a right      *)
(* translate of x2; all such translates are orthogonal by                    *)
(* RS_ORTH_TRANSLATES, and the pairing is additive since each integrand is   *)
(* integrable.                                                               *)
(*                                                                           *)
(* The identity (RS_ZETA_ANALYTIC_BLOCK): RS_UNFOLD for the pairs (y1,y2),   *)
(* (y1,y1), (y2,y2) with a Haar measure of the maximal compact subgroup      *)
(* (RS_MAXIMAL_COMPACT_HAAR_EXISTS, FLT/adelic_maxcompact_haar.ml),          *)
(* then the two lemmas of the analytic block: RS_ZETA_COMPACT_INTEGRAL       *)
(* (FLT/cbd_rs_compactintegral.ml: the integral over the maximal             *)
(* compact subgroup is a constant kap times the integral over pairs of       *)
(* ideles of the value at the identity) and RS_ZETA_TORUS_INTEGRALS          *)
(* (FLT/cbd_rs_torusintegrals.ml: that integral is a constant rho times      *)
(* the two integrals over the infinite ideles times the Euler product; the   *)
(* diagonal integrals are finite). c1 = c0 * kap * rho, a constant function. *)
(*                                                                           *)
(* RS_LOCAL_SERIES (the local series of the Euler product), which            *)
(* FLT/cbd_rs_torusintegrals.ml uses, stands in                              *)
(* FLT/cbd_rs_localseries.ml.                                                *)
(*                                                                           *)
(* The file uses RS_MEMBER_SPHERICAL (FLT/cbd_rs_arch.ml); RS_UNFOLD         *)
(* (FLT/cbd_rs_zeta.ml). Numeral priorities are pinned for the text and      *)
(* the interface is restored at the end; type_invention_error is on for the  *)
(* text.                                                                     *)
(*                                                                           *)
(* The first section holds the general lemmas; lemmas on finite ideles, the  *)
(* embedding of GL2 of the infinite adeles and the s-part measures have the  *)
(* prefix RSP_.                                                              *)
(* ========================================================================= *)

let cbd_rs_factorization_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "FLT/spectralcarrier.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;
needs "FLT/cuspspectral.ml";;
type_invention_error := false;;
needs "FLT/adelic_height_compact.ml";;
type_invention_error := false;;
needs "FLT/siegelvolume.ml";;
type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/adele_glhaar.ml";;
type_invention_error := false;;
needs "FLT/measurelp2.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;
needs "FLT/archgl2.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;
needs "FLT/cfunspectral.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
needs "FLT/archcomplex.ml";;
type_invention_error := false;;
needs "FLT/archcasimir.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
type_invention_error := false;;
needs "FLT/idele_haarexist.ml";;
(* GPS_SHRINK;                                                               *)
(* MEASURE_INTEGRAL_EQ_ON_CARRIER, GENERAL_LINEAR_GROUP_MUL_IN;              *)
(* RS_TRANSLATE.                                                             *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_translate.ml";;
(* RS_MAXIMAL_COMPACT_HAAR_EXISTS.                                           *)
type_invention_error := false;;
needs "FLT/adelic_maxcompact_haar.ml";;
(* RS_ORTH_TRANSLATES and the lemmas RSO_GL_MUL, RSO_GL_ID; the laws of the  *)
(* Whittaker function, RS_LEVEL_ENLARGE, RS_MEMBER_ENLARGE,                  *)
(* RS_WHITTAKER_NONZERO_BASE; RS_LEVEL_PRINCIPAL, RS_WHITTAKER_CUTOFF_ALL    *)
(* and the lemma RSS_LEVEL_INTER.                                            *)
type_invention_error := false;;
needs "FLT/cbd_rs_orthtranslates.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker_base.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_cutoff.ml";;
(* The two lemmas of the analytic block: RS_ZETA_COMPACT_INTEGRAL with the   *)
(* lemmas RSZC_GA_ASSOC, RSZC_MEMBER_BASIC, RS_ZETA_TORUS_INTEGRALS.         *)
type_invention_error := false;;
needs "FLT/cbd_rs_compactintegral.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_torusintegrals.ml";;
(* RS_CENTRAL_PARAMETER.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_rs_orthogonal.ml";;
(* RS_MEMBER_SPHERICAL.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_rs_arch.ml";;
(* RS_UNFOLD.                                                                *)
type_invention_error := false;;
needs "FLT/cbd_rs_zeta.ml";;
type_invention_error := true;;

let cbd_rs_factorization_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The hypotheses of a statement as assumptions, split at conjunctions only  *)
(* (quantified and existential hypotheses stay as they are, so that          *)
(* ASM_REWRITE_TAC discharges the same clauses of an assumed statement).     *)

let RSP_ASSUME_TAC : tactic =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* Substitute everywhere the assumption "v = t" for the variable named s.    *)

let RSP_SUBST_VAR_TAC (s:string) : tactic =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = s));;

(* ------------------------------------------------------------------------- *)
(* GENERAL LEMMAS (no notion of this proof). Convenience forms of theorems   *)
(* of the tree: the scalar matrices and the matrices [t 0; 0 1] of units in  *)
(* the general linear group (instances of                                    *)
(* IN_GENERAL_LINEAR_GROUP_MAT2_UPPER), and an upper triangular matrix [a b; *)
(* 0 d] with d e = 1 as [1 b e; 0 1] [d 0; 0 d] [a e 0; 0 1] (the            *)
(* decomposition beside RING_MAT2_UNIPOTENT_SCALAR_DIAGONAL_MUL of           *)
(* FLT/adele_glhaar.ml). (The single clauses of GENERAL_LINEAR_GROUP,        *)
(* the associativity for members of the group and the integral half of       *)
(* MEASURE_INTEGRAL_EQ_ON come from the files above: RSO_GL_MUL, RSO_GL_ID,  *)
(* RSZC_GA_ASSOC, MEASURE_INTEGRAL_EQ_ON_CARRIER.)                           *)
(* ------------------------------------------------------------------------- *)

let IN_GENERAL_LINEAR_GROUP_MAT2_SCALAR = prove
 (`!(r:A ring) u.
        ring_unit r u
        ==> ring_mat2 u (ring_0 r) (ring_0 r) u IN
            group_carrier(general_linear_group r)`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_0; RING_MUL; RING_MUL_RZERO; RING_SUB_RZERO;
               RING_UNIT_MUL]);;

let IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL_1 = prove
 (`!(r:A ring) t.
        ring_unit r t
        ==> ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r)`,
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_RZERO;
               RING_SUB_RZERO]);;

let RING_MAT2_UPPER_UNIPOTENT_SCALAR_DIAGONAL = prove
 (`!(r:A ring) a b d e.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        d IN ring_carrier r /\ e IN ring_carrier r /\
        ring_mul r d e = ring_1 r
        ==> ring_mat2 a b (ring_0 r) d =
            ring_matrix_mul r
             (ring_mat2 (ring_1 r) (ring_mul r b e) (ring_0 r) (ring_1 r))
             (ring_matrix_mul r
               (ring_mat2 d (ring_0 r) (ring_0 r) d)
               (ring_mat2 (ring_mul r a e) (ring_0 r) (ring_0 r)
                          (ring_1 r)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_RID; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_0; RING_1; RING_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles as a group: the finite subgroup. (Products of members:  *)
(* GENERAL_LINEAR_GROUP_MUL_IN of FLT/cbd_stf_testfn.ml; the finite          *)
(* subgroup lies in the group: STFT_FINITE_SUBSET_GL of                      *)
(* FLT/cbd_stf_translate.ml.)                                                *)
(* ------------------------------------------------------------------------- *)

let RSP_FING_MUL = prove
 (`!(k:A ring) (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2) y.
        x IN finite_adelic_gl_subgroup k /\ y IN finite_adelic_gl_subgroup k
            ==> (ring_matrix_mul (adele_ring k) (x) (y)) IN
            finite_adelic_gl_subgroup k`,
  GEN_TAC THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (SPEC `k:A ring` FINITE_ADELIC_GL_SUBGROUP))
      THEN
  REWRITE_TAC[subgroup_of; RSO_GL_MUL] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The orthogonality clause. A finite combination of right translates of x1  *)
(* by finite elements pairs to 0 with a right translate of x2, when the      *)
(* characters agree and the translates that are integral outside s1 UNION    *)
(* s2 are orthogonal: RS_ORTH_TRANSLATES for each term, and the integral of  *)
(* the finite sum (each term is integrable).                                 *)
(* ------------------------------------------------------------------------- *)

let RSP_ORTH_COMBINATION = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2 chis
    N1 a1 b1 chi1 ac1 N2 a2 b2 chi2 ac2 x1 x2
    (n:num) (cf:num->complex)
        (h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2) (g1:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2)
        (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2).
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
     hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
     (!u. ring_unit (adele_ring k) u ==> xc1 u = xc2 u) /\
     cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
     x1 IN cbd_class_space k s0 xc1 U1 s1 chis ((N1,a1,b1),chi1,ac1) /\
     x2 IN cbd_class_space k s0 xc2 U2 s2 chis ((N2,a2,b2),chi2,ac2) /\
     (!(g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2) (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2). g1 IN finite_adelic_gl_subgroup k /\ g2
         IN finite_adelic_gl_subgroup k /\ (!P. prime_ideal (ring_of_integers
         k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s1 UNION s2) ==> local_at k P g1
         IN local_integral_set k P /\ local_at k P g2 IN local_integral_set k
         P) ==> measure_integral (restrict_measure (@m. haar_measure
         (general_linear_group(adele_ring k)) (general_linear_topology
         (adele_ring k) (adele_topology k)) m) s0) (\gx. x1(ring_matrix_mul
         (adele_ring k) gx g1) * cnj(x2(ring_matrix_mul (adele_ring k) gx g2))
         * Cx(idele_norm k (ring_matrix_det (adele_ring k) gx) rpow (-- &1))) =
         Cx(&0)) /\
     g1 IN finite_adelic_gl_subgroup k /\ g2 IN finite_adelic_gl_subgroup k /\
         (!i. i < n ==> h i IN finite_adelic_gl_subgroup k)
     ==> spectrum_pairing k s0 (&1) ((\gx. vsum {i | i < n} (\i. cf i *
         (\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2. if gx IN
         group_carrier(general_linear_group(adele_ring k)) then
         (\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2. if gx IN
         group_carrier(general_linear_group(adele_ring k)) then
         x1((ring_matrix_mul (adele_ring k) (gx) (g1))) else
         Cx(&0))((ring_matrix_mul (adele_ring k) (gx) (h i))) else Cx(&0))
         gx))) ((\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
         A->bool)->bool))^2^2. if gx IN
         group_carrier(general_linear_group(adele_ring k)) then
         x2((ring_matrix_mul (adele_ring k) (gx) (g2))) else Cx(&0))) =
         Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`;
    `xc1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)->complex`; `xc2:((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool)->complex`;
    `U1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `s1:(A->bool)->bool`;
    `U2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `s2:(A->bool)->bool`;
    `chis:((A->real)->complex^2^2->complex)->bool`;
    `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `chi2:(A->real)->complex^2^2->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `x2:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2->complex`] RS_ORTH_TRANSLATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "tr")] THEN
  MP_TAC(ISPECL [`k:A ring`; `alpha:real`; `beta:real`;
      `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`;
                 `&1:real`] SLAB_FUNDAMENTAL_DOMAIN_WEIGHT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> measure_integrable (restrict_measure (@m. haar_measure
            (general_linear_group(adele_ring k)) (general_linear_topology
            (adele_ring k) (adele_topology k)) m) s0)
              (\gx. cf i * (x1:(((A->complex)->complex)#((A->bool)->(num->A->
                  bool)#(num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
                  (adele_ring k) gx ((ring_matrix_mul (adele_ring k)
                  ((h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2) (i:num))
                  (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2)))) *
                  cnj((x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
                  (adele_ring k) gx (g2:(((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm
                  k (ring_matrix_det (adele_ring k) gx) rpow (-- &1))) /\
            measure_integral (restrict_measure (@m. haar_measure
                (general_linear_group(adele_ring k)) (general_linear_topology
                (adele_ring k) (adele_topology k)) m) s0)
              (\gx. cf i * (x1:(((A->complex)->complex)#((A->bool)->(num->A->
                  bool)#(num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
                  (adele_ring k) gx ((ring_matrix_mul (adele_ring k)
                  ((h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2) (i:num))
                  (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2)))) *
                  cnj((x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                  (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
                  (adele_ring k) gx (g2:(((A->complex)->complex)#((A->bool)->
                  (num->A->bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm
                  k (ring_matrix_det (adele_ring k) gx) rpow (-- &1))) =
                  Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPECL [`(ring_matrix_mul (adele_ring k)
        ((h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2) (i:num))
        (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))`; `g2:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RSP_FING_MUL]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`(restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
         (general_linear_topology (adele_ring k) (adele_topology k)) m)
         (s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool))`;
         `(\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2. (x1:(((A->complex)->complex)#((A->bool)->(num->A->
         bool)#(num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring
         k) gx ((ring_matrix_mul (adele_ring k)
         ((h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2) (i:num))
         (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)))) * cnj((x2:(((A->complex)->complex)#((A->bool)->
         (num->A->bool)#(num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
         (adele_ring k) gx (g2:(((A->complex)->complex)#((A->bool)->(num->A->
         bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm k (ring_matrix_det
         (adele_ring k) gx) rpow (-- &1)))`; `(cf:num->complex) i`]
     MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[spectrum_pairing] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral (restrict_measure (@m. haar_measure
       (general_linear_group(adele_ring k)) (general_linear_topology
       (adele_ring k) (adele_topology k)) m) s0)
     (\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2. vsum {i | i < n}
        (\i. cf i * (x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring k)
            gx ((ring_matrix_mul (adele_ring k)
            ((h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
            A->bool)->bool))^2^2) (i:num))
            (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)))) * cnj((x2:(((A->complex)->complex)#((A->
            bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->
            complex)(ring_matrix_mul (adele_ring k) gx
            (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) * Cx(idele_norm k (ring_matrix_det (adele_ring
            k) gx) rpow (-- &1))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k))` ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `!(s:Z->bool) t x. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2) i IN
        group_carrier(general_linear_group(adele_ring k)) /\
        (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
        k))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[STFT_FINITE_SUBSET_GL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; RSZC_GA_ASSOC] THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(restrict_measure (@m. haar_measure (general_linear_group(adele_ring k))
       (general_linear_topology (adele_ring k) (adele_topology k)) m)
       (s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool))`;
    `\(i:num) (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2). cf i *
        (x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex)(ring_matrix_mul (adele_ring k) gx
        ((ring_matrix_mul (adele_ring k)
        ((h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2) (i:num))
        (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)))) * cnj((x2:(((A->complex)->complex)#((A->bool)->
        (num->A->bool)#(num->A->bool)->bool))^2^2->complex)(ring_matrix_mul
        (adele_ring k) gx (g2:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm k (ring_matrix_det
        (adele_ring k) gx) rpow (-- &1))`;
    `{i:num | i < n}`] MEASURE_INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* The bad set of the position: the bad sets of the two forms, the primes of *)
(* the different and the primes with non unitary parameters. (Levels: the    *)
(* bad set of a level is a finite set of nonzero primes: RSZT_LEVEL_FACTS of *)
(* FLT/cbd_rs_torusintegrals.ml; the intersection of two levels with         *)
(* the same bad set is a level: RSS_LEVEL_INTER of                           *)
(* FLT/cbd_rs_cutoff.ml.)                                                    *)
(* ------------------------------------------------------------------------- *)

let RSP_FINITE_PRIMES_CONTAINING = prove
 (`!k:A ring m.
        number_field k /\ ring_ideal (ring_of_integers k) m /\
        ~(m = {ring_0 k})
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ m SUBSET P}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?t:A. t IN m /\ ~(t = ring_0 k)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `m:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(dedekind_valuation (ring_of_integers k,k) I P (t:A) = &0)}` THEN
  ASM_SIMP_TAC[NUMBER_FIELD_VALUATION_FINITE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t:A) IN P` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let RSP_SB = prove
 (`!(k:A ring) (s1:(A->bool)->bool) (s2:(A->bool)->bool)
    (t1:(A->bool)->bool) (t2:(A->bool)->bool).
     number_field k /\
     FINITE s1 /\ (!P. P IN s1 ==> (prime_ideal (ring_of_integers k) P /\ ~(P =
         {ring_0 k}))) /\
     FINITE s2 /\ (!P. P IN s2 ==> (prime_ideal (ring_of_integers k) P /\ ~(P =
         {ring_0 k}))) /\
     FINITE t1 /\ FINITE t2
     ==> ?sb. FINITE sb /\ (!P. P IN sb ==> (prime_ideal (ring_of_integers k) P
         /\ ~(P = {ring_0 k}))) /\
              s1 SUBSET sb /\ s2 SUBSET sb /\
              (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
                  (number_field_different (subfield_generated k {},k) I) SUBSET
                  P ==> P IN sb) /\
              (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
                  ~(P IN sb) ==> ~(P IN t1) /\ ~(P IN t2))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `(s1:(A->bool)->bool) UNION s2 UNION
    {P | (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (number_field_different (subfield_generated k {},k) I) SUBSET P} UNION
    {P | (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ (P IN t1
        \/ P IN t2)}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THENL
     [EXISTS_TAC
       `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
             (number_field_different (subfield_generated k {},k) I) SUBSET P}`
                 THEN
      CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
      MATCH_MP_TAC RSP_FINITE_PRIMES_CONTAINING THEN
      ASM_REWRITE_TAC[RING_IDEAL_NUMBER_FIELD_DIFFERENT] THEN
      MATCH_MP_TAC NUMBER_FIELD_DIFFERENT_NONZERO THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                   RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
                   NUMBER_FIELD_IMP_FIELD];
      EXISTS_TAC `(t1:(A->bool)->bool) UNION t2` THEN
      ASM_REWRITE_TAC[FINITE_UNION] THEN SET_TAC[]];
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    SET_TAC[];
    SET_TAC[];
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The embedding of GL2 of the infinite adeles: as a 2 x 2 matrix of pairs,  *)
(* in GL2 of the adeles, multiplicative, commuting with the finite elements. *)
(* ------------------------------------------------------------------------- *)

let RSP_ARCH_MAT2 = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        (arch_gl_embedding k y:(((A->complex)->complex)#((A->bool)->(num->A->
            bool)#(num->A->bool)->bool))^2^2) =
        ring_mat2 (y$1$1,(ring_1(finite_adele_ring(ring_of_integers k))))
            (y$1$2,(ring_0(finite_adele_ring(ring_of_integers k))))
            (y$2$1,(ring_0(finite_adele_ring(ring_of_integers k))))
            (y$2$2,(ring_1(finite_adele_ring(ring_of_integers k))))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[arch_gl_embedding; LAMBDA_BETA; DIMINDEX_2; ARITH]);;

let RSP_ARCH_MUL = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2)
     (y':((A->complex)->complex)^2^2).
        ring_matrix (infinite_adele_ring k) y /\
        ring_matrix (infinite_adele_ring k) y'
        ==> (arch_gl_embedding k
               (ring_matrix_mul (infinite_adele_ring k) y
                   y'):(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                   (num->A->bool)->bool))^2^2) =
            (ring_matrix_mul (adele_ring k) (arch_gl_embedding k y)
                (arch_gl_embedding k y'))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2] THEN
  REWRITE_TAC[RSP_ARCH_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; adele_ring; PROD_RING; IN_CROSS;
               RING_0; RING_1] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  SIMP_TAC[RING_MAT2_EQ; PAIR_EQ; RING_MUL_LID; RING_MUL_LZERO;
           RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1]);;

let RSP_ARCH_FING = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2)
     (gf:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2).
        ring_matrix (infinite_adele_ring k) y /\ gf IN
            finite_adelic_gl_subgroup k
        ==> (ring_matrix_mul (adele_ring k) (arch_gl_embedding k y) (gf)) =
            (ring_matrix_mul (adele_ring k) (gf) (arch_gl_embedding k y))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; FORALL_PAIR_THM; RING_MATRIX_MAT2;
              finite_adelic_gl_subgroup; IN_ELIM_THM;
              IN_GENERAL_LINEAR_GROUP_MAT2; DIMINDEX_2; FORALL_1_2_2;
              RING_MAT2_COMPONENT; ARITH_EQ] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl))) THEN
  REWRITE_TAC[RSP_ARCH_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; adele_ring; PROD_RING; IN_CROSS;
               RING_0; RING_1] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_SIMP_TAC[RING_MAT2_EQ; PAIR_EQ; RING_MUL_LID; RING_MUL_RID;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_0; RING_1]);;

let RSP_GINF_MATRIX = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        y IN group_carrier(general_linear_group(infinite_adele_ring k)) ==>
            ring_matrix (infinite_adele_ring k) y`,
  SIMP_TAC[IN_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Members of class spaces: the right translate of a spherical member by a   *)
(* unitary element at infinity. (The pins of the box: RSWA_PINS_BOX of       *)
(* FLT/cbd_rs_whittaker.ml; the basic properties of a member:                *)
(* RSZC_MEMBER_BASIC of FLT/cbd_rs_compactintegral.ml.)                      *)
(* ------------------------------------------------------------------------- *)

let RSP_SPHERICAL_TRANSLATE = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f
     (y:((A->complex)->complex)^2^2).
     number_field k /\ real_infinite_places k = {} /\
         is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s U /\
     cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac) /\
     f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!e. e IN complex_embeddings k
          ==> complex_row_isometry ((lambda i j. (y$i$j) e):complex^2^2))
     ==> (\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2. if gx IN
         group_carrier(general_linear_group(adele_ring k)) then
         f((ring_matrix_mul (adele_ring k) (gx) (arch_gl_embedding k y))) else
         Cx(&0)) = f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2` THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`;
         `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
      `xc:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool)->complex`; `U:(((A->complex)->complex)#((A->bool)->(num->A->
          bool)#(num->A->bool)->bool))^2^2->bool`; `s:(A->bool)->bool`;
      `N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
      `chi:(A->real)->complex^2^2->complex`;
      `ac:(((A->complex)->complex)^2^2->complex)->complex`;
          `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
      `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2`; `y:((A->complex)->complex)^2^2`] RS_MEMBER_SPHERICAL)
          THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP RSZC_MEMBER_BASIC) THEN
    DISCH_THEN(MP_TAC o SPEC
        `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An upper triangular element of GL2 of the infinite adeles, embedded, is   *)
(* n(x) z(u) d(t) with ideles u and t of finite part 1.                      *)
(* ------------------------------------------------------------------------- *)

let RSP_ARCH_UPPER = prove
 (`!(k:A ring) (y:((A->complex)->complex)^2^2).
        y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
            y$2$1 = ring_0(infinite_adele_ring k)
        ==> ?x u t. x IN ring_carrier(adele_ring k) /\
                    ring_unit (adele_ring k) u /\ ring_unit (adele_ring k) t /\
                        SND t = (ring_1(finite_adele_ring(ring_of_integers k)))
                        /\
                    (arch_gl_embedding k y:(((A->complex)->complex)#((A->
                        bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
                    (ring_matrix_mul (adele_ring k) ((ring_mat2
                        (ring_1(adele_ring k)) (x) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                        bool)->(num->A->bool)#(num->A->bool)->bool))^2^2))
                        ((ring_matrix_mul (adele_ring k) ((ring_mat2 (u)
                        (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (u):(((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool))^2^2)) ((ring_mat2 (t)
                        (ring_0(adele_ring k)) (ring_0(adele_ring k))
                        (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                        bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)))))`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MAT2_COMPONENT;
              IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC
   [`a:(A->complex)->complex`; `b:(A->complex)->complex`;
    `c:(A->complex)->complex`; `d:(A->complex)->complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_eq o concl)) THEN
  FIRST_X_ASSUM(MP_TAC o check
   (can (term_match [] `ring_unit (r:((A->complex)->complex)ring) x`) o
    concl)) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL;
               RING_UNIT_MUL_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `?e. e IN ring_carrier(infinite_adele_ring (k:A ring)) /\
        ring_mul (infinite_adele_ring k) d e =
        ring_1(infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (infinite_adele_ring (k:A ring)) e`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(ring_mul (infinite_adele_ring (k:A ring)) b
       e,(ring_0(finite_adele_ring(ring_of_integers (k:A ring)))))`;
    `(d:(A->complex)->complex,(ring_1(finite_adele_ring(ring_of_integers (k:A
        ring)))))`;
    `(ring_mul (infinite_adele_ring (k:A ring)) a
        e,(ring_1(finite_adele_ring(ring_of_integers (k:A ring)))))`] THEN
  REWRITE_TAC[SND] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
    ASM_SIMP_TAC[RING_MUL; RING_0];
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
    ASM_REWRITE_TAC[RING_UNIT_1];
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_1];
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`;
         `(a:(A->complex)->complex,(ring_1(finite_adele_ring(ring_of_integers
         (k:A ring)))))`;
      `(b:(A->complex)->complex,(ring_0(finite_adele_ring(ring_of_integers (k:A
          ring)))))`;
      `(d:(A->complex)->complex,(ring_1(finite_adele_ring(ring_of_integers (k:A
          ring)))))`;
      `(e:(A->complex)->complex,(ring_1(finite_adele_ring(ring_of_integers (k:A
          ring)))))`] RING_MAT2_UPPER_UNIPOTENT_SCALAR_DIAGONAL) THEN
    REWRITE_TAC[RSP_ARCH_MAT2; RING_MAT2_COMPONENT; adele_ring; PROD_RING;
                IN_CROSS] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_SIMP_TAC[PAIR_EQ; RING_0; RING_1; RING_MUL_LID; RING_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The base point. A nonzero member of a spherical class space whose bad set *)
(* contains the primes of the different has a finite element g1, trivial     *)
(* outside the bad set, and an idele t of finite part 1 with W(f, d(t) g1)   *)
(* not 0: RS_WHITTAKER_NONZERO_BASE gives a point arch(y) g1; y = yb yc      *)
(* (Iwasawa at infinity), arch(yc) commutes with g1 and is removed by        *)
(* sphericity, arch(yb) = n(x) z(u) d(t), and the laws remove n(x), z(u).    *)
(* ------------------------------------------------------------------------- *)

let RSP_BASE_POINT = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f.
     number_field k /\ real_infinite_places k = {} /\
         is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s U /\
     cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac) /\
     f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac) /\
     (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
         (number_field_different (subfield_generated k {},k) I) SUBSET P ==> P
         IN s) /\
     ~(f = (\gx. Cx(&0)))
     ==> ?(g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2) t.
           g1 IN finite_adelic_gl_subgroup k /\
           (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
               ~(P IN s) ==> local_at k P (g1) = group_id(general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers k) P))))
               /\
           ring_unit (adele_ring k) t /\ SND t =
               (ring_1(finite_adele_ring(ring_of_integers k))) /\
           ~(cbd_whittaker k (f) ((ring_matrix_mul (adele_ring k) ((ring_mat2
               (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
               (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->
               (num->A->bool)#(num->A->bool)->bool))^2^2)) (g1))) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s:(A->bool)->bool`;
    `cbd_ktypes (k:A ring)`;
        `((N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex),chi:(A->real)->
        complex^2^2->complex,ac:(((A->complex)->complex)^2^2->complex)->
        complex)`; `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2->complex`]
   RS_WHITTAKER_NONZERO_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` (X_CHOOSE_THEN `y:((A->complex)->complex)^2^2`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:((A->complex)->complex)^2^2` o CONJUNCT1 o
    MATCH_MP INFINITE_ADELE_GL2_IWASAWA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `yb:((A->complex)->complex)^2^2` (X_CHOOSE_THEN
      `yc:((A->complex)->complex)^2^2`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN
   `(arch_gl_embedding k (yb:((A->complex)->complex)^2^2):(((A->complex)->
       complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
       group_carrier(general_linear_group(adele_ring k)) /\
    (arch_gl_embedding k (yc:((A->complex)->complex)^2^2):(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring k)) /\
    (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
    ring_matrix (infinite_adele_ring (k:A ring))
        (yb:((A->complex)->complex)^2^2) /\
    ring_matrix (infinite_adele_ring k) (yc:((A->complex)->complex)^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RSWA_ARCH_EMBEDDING_IN_GL;
     STFT_FINITE_SUBSET_GL; RSP_GINF_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring k) (arch_gl_embedding k (ring_matrix_mul
       (infinite_adele_ring k) (yb:((A->complex)->complex)^2^2) yc)) (g1)) =
    (ring_matrix_mul (adele_ring k) ((ring_matrix_mul (adele_ring k)
        (arch_gl_embedding k yb) (g1))) (arch_gl_embedding k yc))`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[RSP_ARCH_MUL] THEN ASM_SIMP_TAC[RSZC_GA_ASSOC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RSP_ARCH_FING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))^2^2->complex`; `(ring_matrix_mul (adele_ring k)
       (arch_gl_embedding k (yb:((A->complex)->complex)^2^2))
       (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2))`;
    `(arch_gl_embedding k (yc:((A->complex)->complex)^2^2):(((A->complex)->
        complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`]
        RS_WHITTAKER_TRANSLATE) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s:(A->bool)->bool`;
    `N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `chi:(A->real)->complex^2^2->complex`;
        `ac:(((A->complex)->complex)^2^2->complex)->complex`;
    `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `yc:((A->complex)->complex)^2^2`]
        RSP_SPHERICAL_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `yb:((A->complex)->complex)^2^2`] RSP_ARCH_UPPER)
      THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `xa:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)` (X_CHOOSE_THEN `ua:((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool)`
   (X_CHOOSE_THEN `ta:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool)` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
                             fst(dest_const t) = "arch_gl_embedding"))
        (lhs(concl th)))) THEN
  SUBGOAL_THEN
   `(ring_mat2 (ring_1(adele_ring k)) (xa) (ring_0(adele_ring k))
       (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2) IN
       group_carrier(general_linear_group(adele_ring k)) /\ (ring_mat2 (ua)
       (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (ua):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring k))
       /\ (ring_mat2 (ta) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2) IN
       group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP;
                 IN_GENERAL_LINEAR_GROUP_MAT2_SCALAR;
                 IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_mul (adele_ring k) ((ring_matrix_mul (adele_ring k)
       ((ring_mat2 (ring_1(adele_ring k)) (xa) (ring_0(adele_ring k))
       (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2)) ((ring_matrix_mul (adele_ring k)
       ((ring_mat2 (ua) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (ua):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)) ((ring_mat2 (ta) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)))))) (g1:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2)) =
    (ring_matrix_mul (adele_ring k) ((ring_mat2 (ring_1(adele_ring k)) (xa)
        (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (ua)
        (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ua):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (ta)
        (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) (g1))))))`
  SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[RSZC_GA_ASSOC; GENERAL_LINEAR_GROUP_MUL_IN]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s:(A->bool)->bool`;
    `cbd_ktypes (k:A ring)`;
        `((N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex),chi:(A->real)->
        complex^2^2->complex,ac:(((A->complex)->complex)^2^2->complex)->
        complex)`; `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2->complex`;
    `xa:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`; `(ring_matrix_mul (adele_ring k) ((ring_mat2 (ua)
        (ring_0(adele_ring k)) (ring_0(adele_ring k))
        (ua):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (ta)
        (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) (g1:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2))))`]
   RS_WHITTAKER_UNIPOTENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s:(A->bool)->bool`;
    `cbd_ktypes (k:A ring)`;
        `((N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex),chi:(A->real)->
        complex^2^2->complex,ac:(((A->complex)->complex)^2^2->complex)->
        complex)`; `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))^2^2->complex`;
    `ua:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`; `(ring_matrix_mul (adele_ring k) ((ring_mat2 (ta)
        (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
        k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)) (g1:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2))`] RS_WHITTAKER_CENTRE) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) &&
    can (find_term (fun t -> t =
        `xa:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`g1:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2`;
      `ta:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite ideles: an integral finite idele that is a unit outside a given    *)
(* finite set of primes and has positive valuation at each of its primes     *)
(* (the product of the uniformizer ideles; the valuation of a product of     *)
(* units is FINITE_ADELE_VALUATION_MUL_UNIT of the tree).                    *)
(* ------------------------------------------------------------------------- *)

let RSP_LEVEL_IDELE_LEMMA = prove
 (`!(k:A ring).
        number_field k
        ==> !sb. FINITE sb
                 ==> (!P. P IN sb ==> (prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})))
                     ==> ?d0. ring_unit (finite_adele_ring(ring_of_integers k))
                         d0 /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P =
                         {ring_0 k}) ==> &0 <= finite_adele_valuation
                         (ring_of_integers k) P d0) /\ (!P. prime_ideal
                         (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
                         sb) ==> finite_adele_valuation (ring_of_integers k) P
                         d0 = &0) /\
                              (!P. P IN sb
                                   ==> &0 < finite_adele_valuation
                                              (ring_of_integers k) P d0)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `(ring_1(finite_adele_ring(ring_of_integers (k:A
       ring))))` THEN
    REWRITE_TAC[NOT_IN_EMPTY; RING_UNIT_1] THEN
    ASM_SIMP_TAC[FINITE_ADELE_VALUATION_1; RING_OF_INTEGERS; INT_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`Q:A->bool`; `s:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `Q:A->bool`] UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o MATCH_MP IDELE_FINITE_PART) THEN
  ABBREV_TAC `pq:(A->bool)->(num->A->bool)#(num->A->bool)->bool =
      SND(uniformizer_idele (k:A ring) Q)` THEN
  EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers k))
      (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool) pq` THEN
  SUBGOAL_THEN
   `!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}))
        ==> finite_adele_valuation (ring_of_integers k) P
              (ring_mul (finite_adele_ring(ring_of_integers k))
                  (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool) pq) =
            finite_adele_valuation (ring_of_integers k) P d0 +
            (if P = Q then &1 else &0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                   `d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                       `pq:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
      FINITE_ADELE_VALUATION_MUL_UNIT) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_MUL];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= v /\ &0 <= e ==> &0 <= v + e:int`) THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[INT_ADD_LID; INT_ADD_RID];
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= v ==> &0 < v + &1:int`) THEN
    ASM_SIMP_TAC[INT_LE_REFL];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(prime_ideal (ring_of_integers k) (P:A->bool) /\
        ~((P:A->bool) = {ring_0 k}))` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(INT_ARITH `&0 < v /\ &0 <= e ==> &0 < v + e:int`) THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN INT_ARITH_TAC]);;

let RSP_LEVEL_IDELE = prove
 (`!(k:A ring) sb.
        number_field k /\ FINITE sb /\ (!P. P IN sb ==> (prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k})))
        ==> ?d0. ring_unit (finite_adele_ring(ring_of_integers k)) d0 /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0 <=
            finite_adele_valuation (ring_of_integers k) P d0) /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P d0 = &0) /\
                 (!P. P IN sb
                      ==> &0 < finite_adele_valuation (ring_of_integers k)
                                 P d0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RSP_LEVEL_IDELE_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `sb:(A->bool)->bool`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The analytic block at a prepared position, from its two lemmas (the       *)
(* integral over the maximal compact subgroup and the two idele integrals:   *)
(* FLT/cbd_rs_compactintegral.ml, cbd_rs_torusintegrals.ml), RS_UNFOLD       *)
(* for the pairs (y1,f2), (y1,y1), (f2,f2), and the existence of a Haar      *)
(* measure of the maximal compact subgroup. c1 = c0 * kap * rho.             *)
(* ------------------------------------------------------------------------- *)

let RSP_W0_IN_KTYPES = prove
 (`!(k:A ring). cbd_weight_type k (&0) IN cbd_ktypes k`,
  REWRITE_TAC[cbd_ktypes; IN_IMAGE; IN_INSERT] THEN MESON_TAC[]);;

let RS_ZETA_ANALYTIC_BLOCK = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 sb Ub V1 V2 N1 a1 b1 ac1 N2 a2 b2 ac2
  f1 f2 y1 d3 d mi dom c.
   number_field k /\ real_infinite_places k = {} /\ is_slab_fundamental_domain
       k alpha beta s0 /\
   hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
   hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
   (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
       (number_field_different (subfield_generated k {},k) I) SUBSET P ==> P IN
       sb) /\
   (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P IN sb)
       ==> (?al be. norm al = &1 /\ norm be = &1 /\ a1 P = al + be /\ b1 P = al
       * be) /\ (?al be. norm al = &1 /\ norm be = &1 /\ a2 P = al + be /\ b2 P
       = al * be)) /\
   (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P IN sb)
        ==> b1 P = Cx(&(ideal_norm (ring_of_integers k) P)) *
            xc1(uniformizer_idele k P) /\
            b2 P = Cx(&(ideal_norm (ring_of_integers k) P)) *
                xc2(uniformizer_idele k P)) /\
   cbd_level k sb Ub /\ cbd_level k sb V1 /\ cbd_level k sb V2 /\
   Ub SUBSET V1 /\ Ub SUBSET V2 /\
   f1 IN cbd_class_space k s0 xc1 V1 sb (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
   f2 IN cbd_class_space k s0 xc2 V2 sb (cbd_ktypes k)
       ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\
   y1 IN cbd_class_space k s0 xc1 Ub sb (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
   ring_unit (finite_adele_ring(ring_of_integers k)) d3 /\ (!P. prime_ideal
       (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0 <=
       finite_adele_valuation (ring_of_integers k) P d3) /\ (!P. prime_ideal
       (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb) ==>
       finite_adele_valuation (ring_of_integers k) P d3 = &0) /\ (!P. P IN sb
       ==> &0 < finite_adele_valuation (ring_of_integers k) P (d3)) /\
       {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN adelic_level_zero
       k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\ i <= 2 /\ 1 <= j
       /\ j <= 2 ==> ?z. z IN integral_finite_adeles(ring_of_integers k) /\
       SND(y$i$j) = ring_add (finite_adele_ring(ring_of_integers k)) (if i = j
       then (ring_1(finite_adele_ring(ring_of_integers k))) else
       (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d3) z)} SUBSET V2 /\
   (!(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) t. gx IN group_carrier(general_linear_group(adele_ring k))
       /\ (!P. P IN sb ==> local_at k P (gx) = group_id(general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers k) P)))) /\
       ring_unit (adele_ring k) t ==> cbd_whittaker k (y1) ((ring_matrix_mul
       (adele_ring k) (gx) ((ring_mat2 (t) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)))) = if ?z. z IN (integral_finite_adeles(ring_of_integers
       k)) /\ !P. P IN sb ==> SND t P = ring_add
       (finite_adele_ring(ring_of_integers k))
       (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d3) z) P then cbd_whittaker k
       (f1) ((ring_matrix_mul (adele_ring k) (gx) ((ring_mat2 (idele_part_at k
       ({q | prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})} DIFF sb)
       t) (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)))) else Cx(&0)) /\
   ring_unit (finite_adele_ring(ring_of_integers k)) d /\ (!P. prime_ideal
       (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0 <=
       finite_adele_valuation (ring_of_integers k) P d) /\ (!P. prime_ideal
       (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN sb) ==>
       finite_adele_valuation (ring_of_integers k) P d = &0) /\ (!P. P IN sb
       ==> &0 < finite_adele_valuation (ring_of_integers k) P (d)) /\
       {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN adelic_level_zero
       k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\ i <= 2 /\ 1 <= j
       /\ j <= 2 ==> ?z. z IN integral_finite_adeles(ring_of_integers k) /\
       SND(y$i$j) = ring_add (finite_adele_ring(ring_of_integers k)) (if i = j
       then (ring_1(finite_adele_ring(ring_of_integers k))) else
       (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) (d) z)} SUBSET Ub /\
   (?t. ring_unit (adele_ring k) t /\ SND t =
       (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker k
       (f1) ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
       (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2)) = Cx(&0))) /\ (?t. ring_unit
       (adele_ring k) t /\ SND t = (ring_1(finite_adele_ring(ring_of_integers
       k))) /\ ~(cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
       (ring_0(adele_ring k)) (ring_1(adele_ring
       k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)) = Cx(&0))) /\
   cbd_table_spherical k (cbd_ktypes k) ((N1,a1,b1),cbd_weight_type k (&0),ac1)
       /\
   cbd_table_spherical k (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k (&0),ac2)
       /\
   haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
       fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) mi dom
       /\ &0 < c
   ==> ?c1. &0 < c1 /\
        !x. &1 < x /\ x <= &2
            ==> measure_real_integrable (s_part_measure k {} mi) (\t.
                norm(cbd_whittaker k (f1) ((ring_mat2 (t) (ring_0(adele_ring
                k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2))
                /\ measure_real_integrable (s_part_measure k {} mi) (\t.
                norm(cbd_whittaker k (f2) ((ring_mat2 (t) (ring_0(adele_ring
                k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                A->bool)->bool))^2^2))) pow 2 * idele_norm k t rpow ((x) - &2))
                /\
                ?z. ((\P. cbd_rs_factor (a1 P) (b1 P) (a2 P) (b2 P)
                    (Cx(&(ideal_norm (ring_of_integers k) P) rpow (--(x)))))
                    family_products z) {P | prime_ideal (ring_of_integers k) P
                    /\ ~(P = {ring_0 k}) /\ ~(P IN sb)} /\
                    spectrum_pairing k s0 (&1) (\gx. y1 gx * cbd_rs_eis k mi
                        dom (cbd_rs_tensor k c d
                        (ring_0(finite_adele_ring(ring_of_integers k)))
                        (ring_1(finite_adele_ring(ring_of_integers k))))
                        ((\u:((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool). xc1 u * cnj(xc2 u) *
                        Cx(idele_norm k u rpow (-- &2)))) (x) gx) (f2) =
                    Cx c1 * measure_integral (s_part_measure k {} mi) (\t.
                        cbd_whittaker k (f1) ((ring_mat2 (t) (ring_0(adele_ring
                        k)) (ring_0(adele_ring k)) (ring_1(adele_ring
                        k)):(((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker
                        k (f2) ((ring_mat2 (t) (ring_0(adele_ring k))
                        (ring_0(adele_ring k)) (ring_1(adele_ring
                        k)):(((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm k t
                        rpow ((x) - &2))) * measure_integral (s_part_measure k
                        {} mi) (\u. xc1 u * cnj(xc2 u) * Cx(exp(--(c) * sum
                        (complex_embeddings k) (\e. norm(FST(u) e) pow 2)) *
                        idele_norm k u rpow (&2 * (x) - &2))) * z`,
  REPEAT GEN_TAC THEN RSP_ASSUME_TAC THEN
  MP_TAC(SPEC `k:A ring` RS_MAXIMAL_COMPACT_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mK:((((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))^2^2)measure_space`) THEN
  SUBGOAL_THEN `(f2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2->complex) IN cbd_class_space k s0 xc2 Ub sb
      (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k (&0),ac2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`;
         `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
         `xc2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex`; `V2:(((A->complex)->complex)#((A->bool)->
         (num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
         `sb:(A->bool)->bool`;
      `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2->bool`; `sb:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
      `((N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->
          complex),cbd_weight_type (k:A ring)
          (&0):(A->real)->complex^2^2->complex,ac2:(((A->complex)->
          complex)^2^2->complex)->complex)`] GPS_SHRINK) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))measure_space`;
       `dom:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->bool`;
    `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)measure_space`] RS_UNFOLD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unf"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `xc2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `sb:(A->bool)->bool`;
    `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `N1:A->bool`; `a1:(A->bool)->complex`;
    `b1:(A->bool)->complex`;
        `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)measure_space`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space`; `c:real`]
   RS_ZETA_COMPACT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k12"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `xc1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `sb:(A->bool)->bool`;
    `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `N1:A->bool`; `a1:(A->bool)->complex`;
    `b1:(A->bool)->complex`;
        `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)measure_space`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space`; `c:real`]
   RS_ZETA_COMPACT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap1:real` (LABEL_TAC "k11" o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc2:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `xc2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `sb:(A->bool)->bool`;
    `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `N2:A->bool`; `a2:(A->bool)->complex`;
    `b2:(A->bool)->complex`;
        `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `mK:((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2)measure_space`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space`; `c:real`]
   RS_ZETA_COMPACT_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kap2:real` (LABEL_TAC "k22" o CONJUNCT2)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `xc2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `sb:(A->bool)->bool`;
    `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `V1:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->bool`;
        `V2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->bool`;
    `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
    `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `f2:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2->complex`;
        `y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`;
    `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))measure_space`; `c:real`]
   RS_ZETA_TORUS_INTEGRALS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tor"))) THEN
  EXISTS_TAC `c0 * kap * rho:real` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  USE_THEN "unf" (MP_TAC o ISPECL
   [`xc1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `xc2:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`;
    `sb:(A->bool)->bool`; `Ub:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->bool`; `sb:(A->bool)->bool`;
    `(N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->complex)`;
    `cbd_weight_type (k:A ring) (&0)`;
        `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `(N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->complex)`;
    `cbd_weight_type (k:A ring) (&0)`;
        `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `f2:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2->complex`; `c:real`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`;
        `(ring_1(finite_adele_ring(ring_of_integers (k:A ring))))`; `x:real`])
        THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RSP_W0_IN_KTYPES; RING_0; RING_1]; ALL_TAC] THEN STRIP_TAC
       THEN
  USE_THEN "unf" (MP_TAC o ISPECL
   [`xc1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`;
    `sb:(A->bool)->bool`; `Ub:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->bool`; `sb:(A->bool)->bool`;
    `(N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->complex)`;
    `cbd_weight_type (k:A ring) (&0)`;
        `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `(N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->complex)`;
    `cbd_weight_type (k:A ring) (&0)`;
        `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `y1:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2->complex`; `c:real`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`;
        `(ring_1(finite_adele_ring(ring_of_integers (k:A ring))))`; `x:real`])
        THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RSP_W0_IN_KTYPES; RING_0; RING_1]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "unf" (MP_TAC o ISPECL
   [`xc2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `xc2:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`;
    `sb:(A->bool)->bool`; `Ub:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->bool`; `sb:(A->bool)->bool`;
    `(N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->complex)`;
    `cbd_weight_type (k:A ring) (&0)`;
        `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `(N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->complex)`;
    `cbd_weight_type (k:A ring) (&0)`;
        `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `f2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `f2:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2->complex`; `c:real`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `(ring_0(finite_adele_ring(ring_of_integers (k:A ring))))`;
        `(ring_1(finite_adele_ring(ring_of_integers (k:A ring))))`; `x:real`])
        THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RSP_W0_IN_KTYPES; RING_0; RING_1]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "k12" (MP_TAC o SPECL
   [`y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`; `f2:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2->complex`; `x:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  USE_THEN "k11" (MP_TAC o SPECL
   [`y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`; `y1:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2->complex`; `x:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "k22" (MP_TAC o SPECL
   [`f2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`; `f2:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2->complex`; `x:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "tor" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CX_MUL; COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Small lemmas for the assembly: the identity is an integral unit; the      *)
(* integral finite adeles; the valuation of d * z for an integral z; the     *)
(* principal congruence subgroups decrease; the measure of the infinite      *)
(* ideles is carried by the ideles; the integrals over it for a translate.   *)
(* ------------------------------------------------------------------------- *)

let RSP_ID_LOCAL_INTEGRAL = prove
 (`!(k:A ring) P.
        group_id(general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers k) P))) IN local_integral_set k P`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[local_integral_set; integral_units_set; IN_ELIM_THM;
              GROUP_INV_ID; GROUP_ID] THEN
  REWRITE_TAC[RSO_GL_ID; RING_MATRIX_1_MAT2; integral_matrix_set;
              IN_ELIM_THM; FORALL_1_2_2; RING_MAT2_COMPONENT;
              RING_0_IN_SUBRING_GENERATED; RING_1_IN_SUBRING_GENERATED]);;

let RSP_OHAT_FACTS = prove
 (`!(k:A ring).
        (!z. z IN (integral_finite_adeles(ring_of_integers k)) ==> z IN
            ring_carrier (finite_adele_ring(ring_of_integers k))) /\
        (!z w. z IN (integral_finite_adeles(ring_of_integers k)) /\ w IN
            (integral_finite_adeles(ring_of_integers k)) ==> (ring_mul
            (finite_adele_ring(ring_of_integers k)) (z) (w)) IN
            (integral_finite_adeles(ring_of_integers k)))`,
  GEN_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of; SUBSET] THEN SIMP_TAC[]);;

let RSP_VALUATION_MUL_INTEGRAL = prove
 (`!(k:A ring) P (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z.
        number_field k /\ (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\ z IN
            (integral_finite_adeles(ring_of_integers k)) /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) (z))
        ==> finite_adele_valuation (ring_of_integers k) P (d) <=
            finite_adele_valuation (ring_of_integers k) P ((ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) (z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier (finite_adele_ring(ring_of_integers k))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RSP_OHAT_FACTS]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (finite_adele_ring(ring_of_integers k))
      (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_MUL_EQ; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                 `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                     `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_VALUATION_MUL_UNIT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(INT_ARITH `&0 <= v ==> u <= u + v:int`) THEN
  SUBGOAL_THEN `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN (IMAGE
      (ring_fractionate (adic_completion_ring (ring_of_integers k) P) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) P) a})
      (ring_carrier(adic_completion_ring (ring_of_integers k) P)))` ASSUME_TAC
      THENL
   [UNDISCH_TAC `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       (integral_finite_adeles(ring_of_integers k))` THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
                RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `P:A->bool`]
    FINITE_IDELE_COMPONENT_NONZERO) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
      `z:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_VALUATION_INTEGRAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let RSP_POS_MUL = prove
 (`!(k:A ring) sb (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) z.
        number_field k /\ (!P. P IN sb ==> (prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k}))) /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\ z IN
            (integral_finite_adeles(ring_of_integers k)) /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) (z)) /\
        (!P. P IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P
            (d))
        ==> (!P. P IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P
            ((ring_mul (finite_adele_ring(ring_of_integers k)) (d) (z))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(INT_ARITH `!u v:int. &0 < u /\ u <= v ==> &0 < v`) THEN
  EXISTS_TAC `finite_adele_valuation (ring_of_integers k) P
      (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN ASM_SIMP_TAC[]
      THEN
  MATCH_MP_TAC RSP_VALUATION_MUL_INTEGRAL THEN ASM_SIMP_TAC[]);;

let RSP_KD_MONO = prove
 (`!(k:A ring) (d:(A->bool)->(num->A->bool)#(num->A->bool)->bool) wz.
        d IN ring_carrier (finite_adele_ring(ring_of_integers k)) /\ wz IN
            (integral_finite_adeles(ring_of_integers k))
        ==> {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) ((ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) (wz))) z)} SUBSET
            {y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
            adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1
            <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
            integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
            (finite_adele_ring(ring_of_integers k)) (if i = j then
            (ring_1(finite_adele_ring(ring_of_integers k))) else
            (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC
      `y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(ring_mul (finite_adele_ring(ring_of_integers k))
      (wz:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (w:(A->bool)->(num->A->bool)#(num->A->bool)->bool))` THEN
  ASM_SIMP_TAC[RSP_OHAT_FACTS; RING_MUL_ASSOC]);;

let RSP_SPART_CARRIER = prove
 (`!(k:A ring) s mi.
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi
        ==> measure_carrier (s_part_measure k s mi) = {x | ring_unit
            (adele_ring k) x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s_part_measure] THEN
  MP_TAC(ISPECL
   [`idele_part_at (k:A ring) s`;
       `{x:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool) | ring_unit (adele_ring k) x}`;
    `restrict_measure (mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
        (num->A->bool)->bool))measure_space)
       (unit_ideles_outside (k:A ring) s)`] PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN `unit_ideles_outside (k:A ring) s IN measure_sets mi`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[UNIT_IDELES_OUTSIDE_IN_MEASURE_SETS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
  REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
  SIMP_TAC[IDELE_PART_AT_UNIT]);;

let RSP_TINT_TRANSLATE = prove
 (`!(k:A ring) mi x1 x2 (g1:(((A->complex)->complex)#((A->bool)->(num->A->
     bool)#(num->A->bool)->bool))^2^2)
     (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2) x.
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\ g1 IN
            group_carrier(general_linear_group(adele_ring k)) /\ g2 IN
            group_carrier(general_linear_group(adele_ring k))
        ==> measure_integral (s_part_measure k {} mi) (\t. cbd_whittaker k (x1)
            ((ring_matrix_mul (adele_ring k) ((ring_mat2 (t) (ring_0(adele_ring
            k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) (g1))) * cnj(cbd_whittaker k (x2)
            ((ring_matrix_mul (adele_ring k) ((ring_mat2 (t) (ring_0(adele_ring
            k)) (ring_0(adele_ring k)) (ring_1(adele_ring
            k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)) (g2)))) * Cx(idele_norm k t rpow ((x) - &2))) =
            measure_integral (s_part_measure k {} mi) (\t. cbd_whittaker k
            ((\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2. if gx IN
            group_carrier(general_linear_group(adele_ring k)) then
            x1((ring_matrix_mul (adele_ring k) (gx) (g1))) else Cx(&0)))
            ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2)) * cnj(cbd_whittaker k
            ((\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2. if gx IN
            group_carrier(general_linear_group(adele_ring k)) then
            x2((ring_matrix_mul (adele_ring k) (gx) (g2))) else Cx(&0)))
            ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2))) * Cx(idele_norm k t rpow
            ((x) - &2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
  ASM_SIMP_TAC[RSP_SPART_CARRIER; IN_ELIM_THM] THEN
  X_GEN_TAC `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `(ring_mat2 (t) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)`; `g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2`]
    RS_WHITTAKER_TRANSLATE) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `(ring_mat2 (t) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)`; `g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2`]
    RS_WHITTAKER_TRANSLATE) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL_1] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let RSP_DIAG_TRANSLATE = prove
 (`!(k:A ring) mi x1 (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
     (num->A->bool)->bool))^2^2) x.
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\ g1 IN
            group_carrier(general_linear_group(adele_ring k))
        ==> (measure_real_integrable (s_part_measure k {} mi) (\t.
            norm(cbd_whittaker k (x1) ((ring_matrix_mul (adele_ring k)
            ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2)) (g1)))) pow 2 * idele_norm k
            t rpow ((x) - &2)) <=> measure_real_integrable (s_part_measure k {}
            mi) (\t. norm(cbd_whittaker k
            ((\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2. if gx IN
            group_carrier(general_linear_group(adele_ring k)) then
            x1((ring_matrix_mul (adele_ring k) (gx) (g1))) else Cx(&0)))
            ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
            (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
            A->bool)#(num->A->bool)->bool))^2^2))) pow 2 * idele_norm k t rpow
            ((x) - &2)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(SMT[MEASURE_REAL_INTEGRAL_EQ_ON]
   `!m (f:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->real) f'.
        (!x. x IN measure_carrier m ==> f x = f' x)
        ==> (measure_real_integrable m f <=> measure_real_integrable m f')`)
            THEN
  ASM_SIMP_TAC[RSP_SPART_CARRIER; IN_ELIM_THM] THEN
  X_GEN_TAC `t:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool)` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
      `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `(ring_mat2 (t) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)`; `g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
      (num->A->bool)->bool))^2^2`]
    RS_WHITTAKER_TRANSLATE) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL_1] THEN DISCH_THEN
      SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* RS_ZETA_EULER. The position: sb = the bad sets, the primes of the         *)
(* different and the primes with non unitary parameters; base points g1, g2  *)
(* (RSP_BASE_POINT); f_i = the right translate of x_i by g_i (RS_TRANSLATE); *)
(* ideles d0 (positive valuation on sb), d0 wa (its congruence subgroup in   *)
(* the level of f2), d0 wa wb (the cut-off idele: y1 = the cut-off of f1),   *)
(* d0 wa wb wc (the idele of the tensor: its congruence subgroup in the      *)
(* common level Ub); y2 = f2; mi, dom from the tree; c = 1. The              *)
(* orthogonality clause is RSP_ORTH_COMBINATION; the identity is RS_ZETA_    *)
(* ANALYTIC_BLOCK with the Whittaker functions of the translates rewritten   *)
(* (RS_WHITTAKER_TRANSLATE). c1 is a constant function.                      *)
(* ------------------------------------------------------------------------- *)

let RS_ZETA_EULER = prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2 N1 a1 b1 ac1 N2 a2 b2 ac2 x1
     x2.
   number_field k /\ real_infinite_places k = {} /\ is_slab_fundamental_domain
       k alpha beta s0 /\
   hecke_character k xc1 /\ has_modulus k xc1 (&1) /\
   hecke_character k xc2 /\ has_modulus k xc2 (&1) /\
   cbd_level k s1 U1 /\ cbd_level k s2 U2 /\
   cbd_table_spherical k (cbd_ktypes k) ((N1,a1,b1),cbd_weight_type k (&0),ac1)
       /\
   cbd_table_spherical k (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k (&0),ac2)
       /\
   (?t. FINITE t /\ !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
       /\ ~(P IN t) ==> ?al be. norm al = &1 /\ norm be = &1 /\ a1 P = al + be
       /\ b1 P = al * be) /\ (?t. FINITE t /\ !P. prime_ideal (ring_of_integers
       k) P /\ ~(P = {ring_0 k}) /\ ~(P IN t) ==> ?al be. norm al = &1 /\ norm
       be = &1 /\ a2 P = al + be /\ b2 P = al * be) /\
   x1 IN cbd_class_space k s0 xc1 U1 s1 (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
   x2 IN cbd_class_space k s0 xc2 U2 s2 (cbd_ktypes k)
       ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\
   ~(x1 = (\gx. Cx(&0))) /\ ~(x2 = (\gx. Cx(&0)))
   ==> ?mi dom c d sb Ub y1 y2
       (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2) (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2) c1 c0.
         haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
             mi dom /\ &0 < c /\ ring_unit (finite_adele_ring(ring_of_integers
             k)) d /\ &0 < c0 /\
         cbd_level k sb Ub /\
         y1 IN cbd_class_space k s0 xc1 Ub sb (cbd_ktypes k)
             ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
         y2 IN cbd_class_space k s0 xc2 Ub sb (cbd_ktypes k)
             ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\
         g1 IN finite_adelic_gl_subgroup k /\ g2 IN finite_adelic_gl_subgroup k
             /\
         (?t. ring_unit (adele_ring k) t /\ SND t =
             (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker
             k (x1) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (t)
             (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
             k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2)) (g1))) = Cx(&0))) /\
         (?t. ring_unit (adele_ring k) t /\ SND t =
             (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker
             k (x2) ((ring_matrix_mul (adele_ring k) ((ring_mat2 (t)
             (ring_0(adele_ring k)) (ring_0(adele_ring k)) (ring_1(adele_ring
             k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2)) (g2))) = Cx(&0))) /\
         ((!u. ring_unit (adele_ring k) u ==> xc1 u = xc2 u) /\
             (!(g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
             A->bool)->bool))^2^2) (g2:(((A->complex)->complex)#((A->bool)->
             (num->A->bool)#(num->A->bool)->bool))^2^2). g1 IN
             finite_adelic_gl_subgroup k /\ g2 IN finite_adelic_gl_subgroup k
             /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s1 UNION s2) ==> local_at k P g1 IN local_integral_set k P
             /\ local_at k P g2 IN local_integral_set k P) ==> measure_integral
             (restrict_measure (@m. haar_measure
             (general_linear_group(adele_ring k)) (general_linear_topology
             (adele_ring k) (adele_topology k)) m) s0) (\gx. x1(ring_matrix_mul
             (adele_ring k) gx g1) * cnj(x2(ring_matrix_mul (adele_ring k) gx
             g2)) * Cx(idele_norm k (ring_matrix_det (adele_ring k) gx) rpow
             (-- &1))) = Cx(&0))
          ==> spectrum_pairing k s0 (&1) (y1) (y2) = Cx(&0)) /\
         !x. &1 < x /\ x <= &2
             ==> c0 <= c1 x /\
                 measure_real_integrable (s_part_measure k {} mi) (\t.
                     norm(cbd_whittaker k (x1) ((ring_matrix_mul (adele_ring k)
                     ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
                     k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) (g1))))
                     pow 2 * idele_norm k t rpow ((x) - &2)) /\
                     measure_real_integrable (s_part_measure k {} mi) (\t.
                     norm(cbd_whittaker k (x2) ((ring_matrix_mul (adele_ring k)
                     ((ring_mat2 (t) (ring_0(adele_ring k)) (ring_0(adele_ring
                     k)) (ring_1(adele_ring k)):(((A->complex)->complex)#((A->
                     bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)) (g2))))
                     pow 2 * idele_norm k t rpow ((x) - &2)) /\
                 ?z. ((\P. cbd_rs_factor (a1 P) (b1 P) (a2 P) (b2 P)
                     (Cx(&(ideal_norm (ring_of_integers k) P) rpow (--(x)))))
                     family_products z) {P | prime_ideal (ring_of_integers k) P
                     /\ ~(P = {ring_0 k}) /\ ~(P IN sb)} /\
                     spectrum_pairing k s0 (&1) (\gx. y1 gx * cbd_rs_eis k mi
                         dom (cbd_rs_tensor k c d
                         (ring_0(finite_adele_ring(ring_of_integers k)))
                         (ring_1(finite_adele_ring(ring_of_integers k))))
                         ((\u:((A->complex)->complex)#((A->bool)->(num->A->
                         bool)#(num->A->bool)->bool). xc1 u * cnj(xc2 u) *
                         Cx(idele_norm k u rpow (-- &2)))) (x) gx) (y2) =
                     Cx(c1 x) * measure_integral (s_part_measure k {} mi) (\t.
                         cbd_whittaker k (x1) ((ring_matrix_mul (adele_ring k)
                         ((ring_mat2 (t) (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring
                         k)):(((A->complex)->complex)#((A->bool)->(num->A->
                         bool)#(num->A->bool)->bool))^2^2)) (g1))) *
                         cnj(cbd_whittaker k (x2) ((ring_matrix_mul (adele_ring
                         k) ((ring_mat2 (t) (ring_0(adele_ring k))
                         (ring_0(adele_ring k)) (ring_1(adele_ring
                         k)):(((A->complex)->complex)#((A->bool)->(num->A->
                         bool)#(num->A->bool)->bool))^2^2)) (g2)))) *
                         Cx(idele_norm k t rpow ((x) - &2))) * measure_integral
                         (s_part_measure k {} mi) (\u. xc1 u * cnj(xc2 u) *
                         Cx(exp(--(c) * sum (complex_embeddings k) (\e.
                         norm(FST(u) e) pow 2)) * idele_norm k u rpow (&2 * (x)
                         - &2))) * z`,
  REPEAT GEN_TAC THEN RSP_ASSUME_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ex1:(A->bool)->bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ex2:(A->bool)->bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `s1:(A->bool)->bool`;
      `U1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`]
    RSZT_LEVEL_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `s2:(A->bool)->bool`;
      `U2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`]
    RSZT_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`; `s2:(A->bool)->bool`;
    `ex1:(A->bool)->bool`; `ex2:(A->bool)->bool`] RSP_SB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sb:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  (* the forms at the bad set sb *)
  SUBGOAL_THEN
   `cbd_level k sb (U1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2->bool) /\ cbd_level k sb
       (U2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RS_LEVEL_ENLARGE THENL
     [EXISTS_TAC `s1:(A->bool)->bool`; EXISTS_TAC `s2:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s1:(A->bool)->bool`; `sb:(A->bool)->bool`;
    `cbd_ktypes (k:A ring)`;
        `((N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->
        complex),cbd_weight_type (k:A ring)
        (&0):(A->real)->complex^2^2->complex,ac1:(((A->complex)->complex)^2^2->
        complex)->complex)`; `x1:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->complex`]
   RS_MEMBER_ENLARGE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc2:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s2:(A->bool)->bool`; `sb:(A->bool)->bool`;
    `cbd_ktypes (k:A ring)`;
        `((N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->
        complex),cbd_weight_type (k:A ring)
        (&0):(A->real)->complex^2^2->complex,ac2:(((A->complex)->complex)^2^2->
        complex)->complex)`; `x2:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->complex`]
   RS_MEMBER_ENLARGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  (* base points *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `sb:(A->bool)->bool`; `N1:A->bool`;
       `a1:(A->bool)->complex`; `b1:(A->bool)->complex`; `cbd_weight_type (k:A
       ring) (&0)`; `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
    `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`] RSP_BASE_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` (X_CHOOSE_THEN
      `tp:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc2:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `sb:(A->bool)->bool`; `N2:A->bool`;
       `a2:(A->bool)->complex`; `b2:(A->bool)->complex`; `cbd_weight_type (k:A
       ring) (&0)`; `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`] RSP_BASE_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` (X_CHOOSE_THEN
      `tq:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)`
    STRIP_ASSUME_TAC)) THEN
  (* the translates *)
  SUBGOAL_THEN
   `(!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P IN
       sb) ==> local_at k P (g1:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2) IN local_integral_set k P) /\
    (!P. (prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\ ~(P IN
        sb) ==> local_at k P (g2:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2) IN local_integral_set k P)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RSP_ID_LOCAL_INTEGRAL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `sb:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
       `((N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->
       complex),cbd_weight_type (k:A ring)
       (&0):(A->real)->complex^2^2->complex,ac1:(((A->complex)->complex)^2^2->
       complex)->complex)`;
    `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `g1:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2`] RS_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `V1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc2:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `U2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `sb:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
       `((N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->
       complex),cbd_weight_type (k:A ring)
       (&0):(A->real)->complex^2^2->complex,ac2:(((A->complex)->complex)^2^2->
       complex)->complex)`;
    `x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `g2:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2`] RS_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `V2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool` STRIP_ASSUME_TAC) THEN
  (* the ideles and the cut-off *)
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`] RSP_LEVEL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `V2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`; `d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    RS_LEVEL_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
      `wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  RSP_SUBST_VAR_TAC "d2" THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
      `wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSP_POS_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`; `&1:real`;
       `V1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `sb:(A->bool)->bool`;
       `((N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->
       complex),cbd_weight_type (k:A ring)
       (&0):(A->real)->complex^2^2->complex,ac1:(((A->complex)->complex)^2^2->
       complex)->complex)`;
    `(\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. if gx IN group_carrier(general_linear_group(adele_ring k))
        then x1((ring_matrix_mul (adele_ring k) (gx)
        (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) else Cx(&0))`; `(ring_mul
        (finite_adele_ring(ring_of_integers k))
        (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
        (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
        RS_WHITTAKER_CUTOFF_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `Vq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool` (X_CHOOSE_THEN
    `y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex` (X_CHOOSE_THEN
        `d3:(A->bool)->(num->A->bool)#(num->A->bool)->bool` (X_CHOOSE_THEN
        `n:num`
     (X_CHOOSE_THEN `cf:num->complex` (X_CHOOSE_THEN
         `h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2`
       (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)))))))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
      `wb:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  RSP_SUBST_VAR_TAC "d3" THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "y1")) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `(ring_mul
      (finite_adele_ring(ring_of_integers k))
      (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
      `wb:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSP_POS_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
      A->bool)->bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN
      adelic_level_zero k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\
      i <= 2 /\ 1 <= j /\ j <= 2 ==> ?z. z IN
      integral_finite_adeles(ring_of_integers k) /\ SND(y$i$j) = ring_add
      (finite_adele_ring(ring_of_integers k)) (if i = j then
      (ring_1(finite_adele_ring(ring_of_integers k))) else
      (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
      (finite_adele_ring(ring_of_integers k)) ((ring_mul
      (finite_adele_ring(ring_of_integers k)) ((ring_mul
      (finite_adele_ring(ring_of_integers k))
      (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
      (wb:(A->bool)->(num->A->bool)#(num->A->bool)->bool))) z)} SUBSET
      (V2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC
       `{y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2 | y IN finite_adelic_gl_subgroup k /\ y IN adelic_level_zero
       k (ring_carrier(ring_of_integers k)) /\ !i j. 1 <= i /\ i <= 2 /\ 1 <= j
       /\ j <= 2 ==> ?z. z IN integral_finite_adeles(ring_of_integers k) /\
       SND(y$i$j) = ring_add (finite_adele_ring(ring_of_integers k)) (if i = j
       then (ring_1(finite_adele_ring(ring_of_integers k))) else
       (ring_0(finite_adele_ring(ring_of_integers k)))) (ring_mul
       (finite_adele_ring(ring_of_integers k)) ((ring_mul
       (finite_adele_ring(ring_of_integers k))
       (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
       (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool))) z)}` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSP_KD_MONO THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* the common level and the idele of the tensor *)
  SUBGOAL_THEN
   `cbd_level k sb ((Vq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
       (num->A->bool)->bool))^2^2->bool) INTER V2) /\
    (Vq INTER V2) SUBSET (Vq:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->bool) /\
    (Vq INTER V2) SUBSET (V2:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->bool) /\
    (Vq INTER V2) SUBSET (V1:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INTER_SUBSET] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RSS_LEVEL_INTER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC
          `Vq:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->bool = Vq INTER V2` THEN
  SUBGOAL_THEN
   `y1 IN cbd_class_space k s0 xc1 Ub sb (cbd_ktypes k)
       ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
    (\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. if gx IN group_carrier(general_linear_group(adele_ring k))
        then x2((ring_matrix_mul (adele_ring k) (gx)
        (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) else Cx(&0)) IN cbd_class_space k s0 xc2 Ub sb
        (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k (&0),ac2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`;
           `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool`;
           `xc1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)->complex`; `Vq:(((A->complex)->complex)#((A->bool)->
           (num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `sb:(A->bool)->bool`; `Ub:(((A->complex)->complex)#((A->bool)->
           (num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `sb:(A->bool)->bool`;
        `cbd_ktypes (k:A ring)`;
            `((N1:A->bool,a1:(A->bool)->complex,b1:(A->bool)->
            complex),cbd_weight_type (k:A ring)
            (&0):(A->real)->complex^2^2->complex,ac1:(((A->complex)->
            complex)^2^2->complex)->complex)`] GPS_SHRINK);
      MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`;
           `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool`;
           `xc2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)->complex`; `V2:(((A->complex)->complex)#((A->bool)->
           (num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `sb:(A->bool)->bool`; `Ub:(((A->complex)->complex)#((A->bool)->
           (num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `sb:(A->bool)->bool`;
        `cbd_ktypes (k:A ring)`;
            `((N2:A->bool,a2:(A->bool)->complex,b2:(A->bool)->
            complex),cbd_weight_type (k:A ring)
            (&0):(A->real)->complex^2^2->complex,ac2:(((A->complex)->
            complex)^2^2->complex)->complex)`] GPS_SHRINK)] THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`;
      `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`; `(ring_mul (finite_adele_ring(ring_of_integers k))
      ((ring_mul (finite_adele_ring(ring_of_integers k))
      (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
      (wb:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
    RS_LEVEL_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
   (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
      `wc:(A->bool)->(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  RSP_SUBST_VAR_TAC "d" THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `(ring_mul
      (finite_adele_ring(ring_of_integers k)) ((ring_mul
      (finite_adele_ring(ring_of_integers k))
      (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
      (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
      (wb:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
      `wc:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] RSP_POS_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the parameters outside sb *)
  SUBGOAL_THEN
   `!P. (prime_ideal (ring_of_integers k) (P:A->bool) /\ ~((P:A->bool) =
       {ring_0 k})) /\ ~(P IN sb)
        ==> b1 P = Cx(&(ideal_norm (ring_of_integers k) P)) *
            xc1(uniformizer_idele k P) /\
            b2 P = Cx(&(ideal_norm (ring_of_integers k) P)) *
                xc2(uniformizer_idele k P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`;
           `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool`;
           `xc1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)->complex`; `U1:(((A->complex)->complex)#((A->bool)->
           (num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `sb:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
        `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
            `cbd_weight_type (k:A ring) (&0)`;
            `ac1:(((A->complex)->complex)^2^2->complex)->complex`;
            `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`; `P:A->bool`]
       RS_CENTRAL_PARAMETER);
      MP_TAC(ISPECL
       [`k:A ring`; `alpha:real`; `beta:real`;
           `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool`;
           `xc2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool)->complex`; `U2:(((A->complex)->complex)#((A->bool)->
           (num->A->bool)#(num->A->bool)->bool))^2^2->bool`;
           `sb:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
        `N2:A->bool`; `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
            `cbd_weight_type (k:A ring) (&0)`;
            `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
            `x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`; `P:A->bool`]
       RS_CENTRAL_PARAMETER)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. (prime_ideal (ring_of_integers k) (P:A->bool) /\ ~((P:A->bool) =
       {ring_0 k})) /\ ~(P IN sb)
        ==> (?al be. norm al = &1 /\ norm be = &1 /\ a1 P = al + be /\ b1 P =
            al * be) /\ (?al be. norm al = &1 /\ norm be = &1 /\ a2 P = al + be
            /\ b2 P = al * be)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((P:A->bool) IN ex1) /\ ~(P IN ex2)` STRIP_ASSUME_TAC
    THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the measures *)
  MP_TAC(SPEC `k:A ring` EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mi:(((A->complex)->complex)#((A->bool)->(num->A->
      bool)#(num->A->bool)->bool))measure_space`) THEN
  MP_TAC(ISPECL [`k:A ring`;
      `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))measure_space`]
    EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `dom:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool)->bool` STRIP_ASSUME_TAC) THEN
  (* the nonvanishing, for x_i at g_i and for the translates at 1 *)
  SUBGOAL_THEN
   `(?t. ring_unit (adele_ring k) t /\ SND t =
       (ring_1(finite_adele_ring(ring_of_integers k))) /\
         ~(cbd_whittaker k (x1) ((ring_matrix_mul (adele_ring k) ((ring_mat2
             (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
             (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
             A->bool)#(num->A->bool)->bool))^2^2)) (g1))) = Cx(&0))) /\
    (?t. ring_unit (adele_ring k) t /\ SND t =
        (ring_1(finite_adele_ring(ring_of_integers k))) /\
         ~(cbd_whittaker k (x2) ((ring_matrix_mul (adele_ring k) ((ring_mat2
             (t) (ring_0(adele_ring k)) (ring_0(adele_ring k))
             (ring_1(adele_ring k)):(((A->complex)->complex)#((A->bool)->(num->
             A->bool)#(num->A->bool)->bool))^2^2)) (g2))) = Cx(&0)))`
  (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [CONJ_TAC THENL [EXISTS_TAC
       `tp:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`; EXISTS_TAC `tq:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(?t. ring_unit (adele_ring k) t /\ SND t =
      (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker k
      ((\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2. if gx IN group_carrier(general_linear_group(adele_ring
      k)) then x1((ring_matrix_mul (adele_ring k) (gx)
      (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))) else Cx(&0))) ((ring_mat2 (t) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) = Cx(&0))) /\ (?t. ring_unit (adele_ring k) t /\ SND t =
      (ring_1(finite_adele_ring(ring_of_integers k))) /\ ~(cbd_whittaker k
      ((\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2. if gx IN group_carrier(general_linear_group(adele_ring
      k)) then x2((ring_matrix_mul (adele_ring k) (gx)
      (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2))) else Cx(&0))) ((ring_mat2 (t) (ring_0(adele_ring k))
      (ring_0(adele_ring k)) (ring_1(adele_ring
      k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)) = Cx(&0)))`
  (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [CONJ_TAC THENL [EXISTS_TAC
       `tp:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)`; EXISTS_TAC `tq:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)`] THEN
    ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`k:A ring`;
         `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex`; `(ring_mat2 (tp) (ring_0(adele_ring k))
         (ring_0(adele_ring k)) (ring_1(adele_ring
         k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2)`; `g1:(((A->complex)->complex)#((A->bool)->(num->
         A->bool)#(num->A->bool)->bool))^2^2`]
        RS_WHITTAKER_TRANSLATE);
      MP_TAC(ISPECL [`k:A ring`;
          `x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`; `(ring_mat2 (tq) (ring_0(adele_ring k))
          (ring_0(adele_ring k)) (ring_1(adele_ring
          k)):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)`; `g2:(((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))^2^2`]
        RS_WHITTAKER_TRANSLATE)] THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_DIAGONAL_1;
      STFT_FINITE_SUBSET_GL] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the analytic block *)
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`;
       `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `xc1:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->complex`;
       `xc2:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool)->complex`; `sb:(A->bool)->bool`;
       `Ub:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `V1:(((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool))^2^2->bool`;
    `V2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `N1:A->bool`; `a1:(A->bool)->complex`;
        `b1:(A->bool)->complex`;
        `ac1:(((A->complex)->complex)^2^2->complex)->complex`; `N2:A->bool`;
        `a2:(A->bool)->complex`; `b2:(A->bool)->complex`;
        `ac2:(((A->complex)->complex)^2^2->complex)->complex`;
    `(\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. if gx IN group_carrier(general_linear_group(adele_ring k))
        then x1((ring_matrix_mul (adele_ring k) (gx)
        (g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) else Cx(&0))`;
        `(\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2. if gx IN
        group_carrier(general_linear_group(adele_ring k)) then
        x2((ring_matrix_mul (adele_ring k) (gx)
        (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) else Cx(&0))`;
        `y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`; `(ring_mul
        (finite_adele_ring(ring_of_integers k)) ((ring_mul
        (finite_adele_ring(ring_of_integers k))
        (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
        (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
        (wb:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `(ring_mul (finite_adele_ring(ring_of_integers k)) ((ring_mul
        (finite_adele_ring(ring_of_integers k)) ((ring_mul
        (finite_adele_ring(ring_of_integers k))
        (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
        (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
        (wb:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
        (wc:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))measure_space`; `dom:((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool)->bool`; `&1:real`]
   RS_ZETA_ANALYTIC_BLOCK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_LT_01]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "blk"))) THEN
  MAP_EVERY EXISTS_TAC
   [`mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))measure_space`; `dom:((A->complex)->complex)#((A->bool)->(num->A->
       bool)#(num->A->bool)->bool)->bool`; `&1:real`; `(ring_mul
       (finite_adele_ring(ring_of_integers k)) ((ring_mul
       (finite_adele_ring(ring_of_integers k)) ((ring_mul
       (finite_adele_ring(ring_of_integers k))
       (d0:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
       (wa:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
       (wb:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))
       (wc:(A->bool)->(num->A->bool)#(num->A->bool)->bool))`;
    `sb:(A->bool)->bool`; `Ub:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2->bool`;
        `y1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`;
    `(\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2. if gx IN group_carrier(general_linear_group(adele_ring k))
        then x2((ring_matrix_mul (adele_ring k) (gx)
        (g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2))) else Cx(&0))`;
        `g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2`; `g2:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2`; `\x:real. (c1:real)`;
    `c1:real`] THEN
  ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL] THEN CONJ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `!i. i < n ==>
        (h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2) i IN finite_adelic_gl_subgroup k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rhs(concl th)) &&
      fst(dest_var(rhs(concl th))) = "y1")) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`;
         `s0:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
         `xc1:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool)->complex`; `xc2:((A->complex)->complex)#((A->bool)->
         (num->A->bool)#(num->A->bool)->bool)->complex`;
         `U1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`; `s1:(A->bool)->bool`;
      `U2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2->bool`; `s2:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
      `N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
          `cbd_weight_type (k:A ring) (&0)`;
          `ac1:(((A->complex)->complex)^2^2->complex)->complex`; `N2:A->bool`;
          `a2:(A->bool)->complex`; `b2:(A->bool)->complex`; `cbd_weight_type
          (k:A ring) (&0)`; `ac2:(((A->complex)->complex)^2^2->complex)->
          complex`;
      `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
          bool))^2^2->complex`; `x2:(((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))^2^2->complex`; `n:num`;
          `cf:num->complex`;
      `h:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2`; `g1:(((A->complex)->complex)#((A->bool)->(num->
          A->bool)#(num->A->bool)->bool))^2^2`;
          `g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2`] RSP_ORTH_COMBINATION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  USE_THEN "blk" (MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))measure_space`;
       `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`;
    `x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `g1:(((A->complex)->complex)#((A->bool)->(num->
        A->bool)#(num->A->bool)->bool))^2^2`;
        `g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2`; `x:real`]
   RSP_TINT_TRANSLATE) THEN
  ASM_SIMP_TAC[STFT_FINITE_SUBSET_GL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))measure_space`;
       `x1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`;
    `g1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2`; `x:real`] RSP_DIAG_TRANSLATE) THEN
  ASM_SIMP_TAC[STFT_FINITE_SUBSET_GL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
       A->bool)->bool))measure_space`;
       `x2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`;
    `g2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2`; `x:real`] RSP_DIAG_TRANSLATE) THEN
  ASM_SIMP_TAC[STFT_FINITE_SUBSET_GL] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[]);;

the_interface := cbd_rs_factorization_saved_interface;;
type_invention_error := cbd_rs_factorization_saved_tie;;
