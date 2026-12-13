(* ========================================================================= *)
(* The degree 0 divisor classes of the modular curve X_1(M) over the complex *)
(* numbers as a real torus.                                                  *)
(*                                                                           *)
(* The function field of X_1(M) over the complex numbers satisfies the       *)
(* hypotheses of the period theorems (X1_COMPLEX_FUNCTION_FIELD_CURVE): it   *)
(* is a field extension of the complex numbers by the constants, finite over *)
(* a rational function field, a curve, with a canonical divisor. So it has   *)
(* complex charts (CURVE_COMPLEX_CHARTS_EXIST) and a place, and for every    *)
(* basis b of n regular differentials there are a lattice basis lb of 2 n    *)
(* vectors and a map ee from the real 2 n-vectors ONTO the classes with the  *)
(* properties of CURVE_PIC0_REAL_TORUS: X1_COMPLEX_PIC0_REAL_TORUS. The map  *)
(* ee of CURVE_PIC0_REAL_TORUS is onto for every complex curve:              *)
(* CURVE_PIC0_REAL_TORUS_ONTO.                                               *)
(* ========================================================================= *)

let mg_lat_xone_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_abel.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
needs "100/sqrt.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
prioritize_num();; prioritize_int();;
prioritize_complex();; prioritize_real();;
needs "100/fourier.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_theta.ml";;
needs "FLT/mf_thetaeta.ml";;
needs "FLT/mf_sixsq.ml";;
needs "FLT/mf_newform_level.ml";;
needs "FLT/mf_periods.ml";;
needs "FLT/mf_perinj.ml";;
needs "FLT/mf_g0gens.ml";;
needs "FLT/mf_heckering.ml";;
needs "FLT/mf_heckecomm.ml";;
needs "FLT/mf_heckemodp.ml";;
needs "FLT/mf_heckealgebra.ml";;
needs "FLT/mf_heckealgred.ml";;
needs "FLT/mf_heckealgeigen.ml";;
needs "FLT/mf_parhoms.ml";;
needs "FLT/mf_gamma0genus.ml";;
needs "FLT/mf_arith.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_primitiveform.ml";;
needs "FLT/jonehyp.ml";;
needs "FLT/modcurve_diffqexp.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/curvepullbackdiff.ml";;
needs "FLT/curvedifftrace.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_ellcurve.ml";;
needs "FLT/mf_ecgroup.ml";;
needs "FLT/mf_ecclass.ml";;
needs "FLT/mf_fricke.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/restrictscalars.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_g1_defs.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/curvebcdegree.ml";;
needs "FLT/curvedifflifts.ml";;
needs "FLT/curvebcliesover.ml";;
needs "FLT/heckelocal.ml";;
needs "FLT/heckereduced.ml";;
needs "FLT/tensorreduced.ml";;
needs "FLT/curvefinitefield.ml";;
needs "FLT/curveconstfieldext.ml";;
needs "FLT/curvepic0diff.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_gammah.ml";;
needs "FLT/mf_g0ptrace.ml";;
needs "FLT/jonefinite_alg.ml";;
needs "FLT/jonefinite.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
needs "FLT/jonetorsion.ml";;
needs "FLT/modcurve_x1bar.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/modcurve_cusps.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_lat_real.ml";;
type_invention_error := true;;

let mg_lat_xone_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

new_type_abbrev("mgxl_lc",`:((1->num)->complex)#((1->num)->complex)->bool`);;

(* ------------------------------------------------------------------------- *)
(* The map ee of a complex curve is onto: the Abel-Jacobi image of a divisor *)
(* of degree 0 is a real combination of the lattice basis.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_PIC0_REAL_TORUS_ONTO = prove
 (`!(l:B ring) (h:complex->B) tp src cmap cinv (n:num)
    (b:num->(B->B)->bool) (p0:B->bool) (lb:num->num->complex)
    (ee:(num->real)->(B->bool)frag->bool).
        field l /\
        (!u:num->complex.
            ?r:num->real.
                !i. i < n
                    ==> u i = vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) /\
        (!u. u IN curve_period_lattice l h (tp,src,cmap,cinv) n b <=>
             ?m:num->int.
                 u = RESTRICTION {i | i < n}
                      (\i. vsum {k | k < 2 * n}
                            (\k. Cx(real_of_int(m k)) * lb k i))) /\
        (!r d. d IN group_carrier
                     (free_abelian_group
                       {w | curve_place (complex_ring,l) h w}) /\
               curve_divisor_degree (complex_ring,l) h d = &0
               ==> (right_coset
                     (free_abelian_group
                       {w | curve_place (complex_ring,l) h w})
                     (curve_principal_divisors (complex_ring,l) h INTER
                      {d | curve_divisor_degree (complex_ring,l) h d = &0})
                     d = ee r <=>
                    RESTRICTION {i | i < n}
                     (\i. curve_abel_jacobi_div l h (tp,src,cmap,cinv)
                           n b p0 d i -
                          vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i)) IN
                    curve_period_lattice l h (tp,src,cmap,cinv) n b))
        ==> !z. z IN group_carrier (curve_pic0 (complex_ring,l) h)
                ==> ?r. z = ee r`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
  let fl,t1 = CONJ_PAIR th in
  let sp,t2 = CONJ_PAIR t1 in
  let l3,e5 = CONJ_PAIR t2 in
  REWRITE_TAC[MATCH_MP CURVE_PIC0 fl; IN_ELIM_THM] THEN
  X_GEN_TAC `z:(B->bool)frag->bool` THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` (fun both ->
  let dth,eq = CONJ_PAIR both in
  X_CHOOSE_TAC `r:num->real`
   (SPEC `curve_abel_jacobi_div (l:B ring) (h:complex->B)
           (tp:(B->bool)topology,src:(B->bool)->(B->bool)->bool,
            cmap:(B->bool)->(B->bool)->complex,
            cinv:(B->bool)->complex->(B->bool))
           n (b:num->(B->B)->bool) (p0:B->bool) (d:(B->bool)frag)` sp) THEN
  EXISTS_TAC `r:num->real` THEN SUBST1_TAC eq THEN
  REWRITE_TAC[MATCH_MP (SPEC `r:num->real` e5) dth] THEN
  REWRITE_TAC[l3] THEN EXISTS_TAC `\k:num. &0:int` THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_SUB_REFL] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]))));;

(* ------------------------------------------------------------------------- *)
(* The function field of X_1(M) over the complex numbers: the hypotheses of  *)
(* the theorems on complex curves.                                           *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_FUNCTION_FIELD_CURVE = prove
 (`!M. ~(M = 0)
       ==> field_extension
            (complex_ring,x1_function_field_bar complex_ring Cx M)
            (laurent_const complex_ring) /\
           (?x. transcendental_over
                 (complex_ring,x1_function_field_bar complex_ring Cx M)
                 (laurent_const complex_ring) x /\
                finite_extension
                 (subfield_generated
                   (x1_function_field_bar complex_ring Cx M)
                   (x INSERT IMAGE (laurent_const complex_ring)
                                   (ring_carrier complex_ring)),
                  x1_function_field_bar complex_ring Cx M) I) /\
           curve_over (complex_ring,x1_function_field_bar complex_ring Cx M)
            (laurent_const complex_ring) /\
           curve_has_canonical_divisor
            (complex_ring,x1_function_field_bar complex_ring Cx M)
            (laurent_const complex_ring)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field complex_ring /\ ring_homomorphism(rational_field,complex_ring) Cx`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_JQ_SETTING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    IS_CURVE_OVER_X1_FUNCTION_FIELD_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `Cx`; `M:num`]
    X1_FUNCTION_FIELD_BAR_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:mgxl_lc` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `x:mgxl_lc` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CURVE_HAS_CANONICAL_DIVISOR_TRANSCENDENTAL THEN
    EXISTS_TAC `x:mgxl_lc` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP PERFECT_FIELD_CHAR_0 RING_CHAR_COMPLEX_RING;
                FIELD_COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* The classes of degree 0 of X_1(M) over the complex numbers: charts, a     *)
(* place, and for a basis b of n regular differentials the lattice basis lb  *)
(* and the map ee from the real 2 n-vectors onto the classes.                *)
(* ------------------------------------------------------------------------- *)

let X1_COMPLEX_PIC0_REAL_TORUS = prove
 (`!M n b.
        ~(M = 0) /\
        (!i j. i < n /\ j < n /\ b i = b j ==> i = j) /\
        module_basis complex_ring
         (submodule_generated complex_ring
           (FST(kahler_module
                 (complex_ring,x1_function_field_bar complex_ring Cx M)
                 (laurent_const complex_ring)),
            \c y. SND(kahler_module
                       (complex_ring,x1_function_field_bar complex_ring Cx M)
                       (laurent_const complex_ring))
                    (laurent_const complex_ring c) y)
           (curve_regular_differentials
             (complex_ring,x1_function_field_bar complex_ring Cx M)
             (laurent_const complex_ring)))
         (IMAGE b {i | i < n})
        ==> ?tp src cmap cinv p0 lb ee.
              curve_complex_charts
               (x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) (tp,src,cmap,cinv) /\
              complex_manifold (tp,src,cmap,cinv) /\
              compact_space tp /\ hausdorff_space tp /\ connected_space tp /\
              curve_charts_meromorphic
               (x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) (tp,src,cmap,cinv) /\
              curve_place
               (complex_ring,x1_function_field_bar complex_ring Cx M)
               (laurent_const complex_ring) p0 /\
              (!u:num->complex.
                  ?r:num->real.
                      !i. i < n
                          ==> u i = vsum {k | k < 2 * n}
                                     (\k. Cx(r k) * lb k i)) /\
              (!r:num->real.
                  (!i. i < n
                       ==> vsum {k | k < 2 * n} (\k. Cx(r k) * lb k i) =
                           Cx(&0))
                  ==> !k. k < 2 * n ==> r k = &0) /\
              (!u. u IN curve_period_lattice
                         (x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring)
                         (tp,src,cmap,cinv) n b <=>
                   ?m:num->int.
                       u = RESTRICTION {i | i < n}
                            (\i. vsum {k | k < 2 * n}
                                  (\k. Cx(real_of_int(m k)) * lb k i))) /\
              (!r. ee r IN
                   group_carrier
                    (curve_pic0
                      (complex_ring,x1_function_field_bar complex_ring Cx M)
                      (laurent_const complex_ring))) /\
              (!r r'. ee (\k. r k + r' k) =
                      group_mul
                       (curve_pic0
                         (complex_ring,
                          x1_function_field_bar complex_ring Cx M)
                         (laurent_const complex_ring))
                       (ee r) (ee r')) /\
              (!r. ee r =
                   group_id
                    (curve_pic0
                      (complex_ring,x1_function_field_bar complex_ring Cx M)
                      (laurent_const complex_ring)) <=>
                   !k. k IN {k | k < 2 * n} ==> integer (r k)) /\
              (!r d. d IN group_carrier
                           (free_abelian_group
                             {w | curve_place
                                   (complex_ring,
                                    x1_function_field_bar complex_ring Cx M)
                                   (laurent_const complex_ring) w}) /\
                     curve_divisor_degree
                      (complex_ring,x1_function_field_bar complex_ring Cx M)
                      (laurent_const complex_ring) d = &0
                     ==> (right_coset
                           (free_abelian_group
                             {w | curve_place
                                   (complex_ring,
                                    x1_function_field_bar complex_ring Cx M)
                                   (laurent_const complex_ring) w})
                           (curve_principal_divisors
                             (complex_ring,
                              x1_function_field_bar complex_ring Cx M)
                             (laurent_const complex_ring) INTER
                            {d | curve_divisor_degree
                                  (complex_ring,
                                   x1_function_field_bar complex_ring Cx M)
                                  (laurent_const complex_ring) d = &0})
                           d = ee r <=>
                          RESTRICTION {i | i < n}
                           (\i. curve_abel_jacobi_div
                                 (x1_function_field_bar complex_ring Cx M)
                                 (laurent_const complex_ring)
                                 (tp,src,cmap,cinv) n b p0 d i -
                                vsum {k | k < 2 * n}
                                 (\k. Cx(r k) * lb k i)) IN
                          curve_period_lattice
                           (x1_function_field_bar complex_ring Cx M)
                           (laurent_const complex_ring)
                           (tp,src,cmap,cinv) n b)) /\
              (!z. z IN group_carrier
                         (curve_pic0
                           (complex_ring,
                            x1_function_field_bar complex_ring Cx M)
                           (laurent_const complex_ring))
                   ==> ?r. z = ee r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_regular_differentials] THEN
  DISCH_THEN(fun th ->
  let mnz,t0 = CONJ_PAIR th in
  let inj,bas = CONJ_PAIR t0 in
  let st = MATCH_MP X1_COMPLEX_FUNCTION_FIELD_CURVE mnz in
  let fe,t1 = CONJ_PAIR st in
  let ex,t2 = CONJ_PAIR t1 in
  let co,can = CONJ_PAIR t2 in
  let fl = CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [field_extension] fe)) in
  X_CHOOSE_THEN `x:mgxl_lc` (fun xth ->
  let tr,fin = CONJ_PAIR xth in
  X_CHOOSE_THEN `p0:mgxl_lc->bool` (fun pth ->
  MP_TAC(MATCH_MP CURVE_COMPLEX_CHARTS_EXIST
   (end_itlist CONJ [fe; tr; fin; co])) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`tp:(mgxl_lc->bool)topology`;
    `src:(mgxl_lc->bool)->(mgxl_lc->bool)->bool`;
    `cmap:(mgxl_lc->bool)->(mgxl_lc->bool)->complex`;
    `cinv:(mgxl_lc->bool)->complex->(mgxl_lc->bool)`] THEN
  DISCH_THEN(fun cth ->
  MP_TAC(MATCH_MP CURVE_PIC0_REAL_TORUS
   (end_itlist CONJ
     ([fe; tr; fin; co; can] @ CONJUNCTS cth @ [inj; bas; pth]))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`lb:num->num->complex`;
    `ee:(num->real)->(mgxl_lc->bool)frag->bool`] THEN
  DISCH_THEN(fun tor ->
  let cs = CONJUNCTS tor in
  MAP_EVERY EXISTS_TAC
   [`tp:(mgxl_lc->bool)topology`;
    `src:(mgxl_lc->bool)->(mgxl_lc->bool)->bool`;
    `cmap:(mgxl_lc->bool)->(mgxl_lc->bool)->complex`;
    `cinv:(mgxl_lc->bool)->complex->(mgxl_lc->bool)`;
    `p0:mgxl_lc->bool`; `lb:num->num->complex`;
    `ee:(num->real)->(mgxl_lc->bool)frag->bool`] THEN
  REPEAT CONJ_TAC THENL
   (map ACCEPT_TAC (CONJUNCTS cth @ [pth] @ cs) @
    [ACCEPT_TAC(MATCH_MP CURVE_PIC0_REAL_TORUS_ONTO
      (end_itlist CONJ [fl; el 0 cs; el 2 cs; el 6 cs]))]))))
  (MATCH_MP CURVE_PLACE_EXISTS_FUNCTION_FIELD
    (end_itlist CONJ [fe; tr; fin]))) ex));;

remove_type_abbrev "mgxl_lc";;
the_interface := mg_lat_xone_saved_interface;;
type_invention_error := mg_lat_xone_saved_tie;;
