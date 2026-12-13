(* ========================================================================= *)
(* The curve with transcendental j over K(j), K algebraically closed and M   *)
(* invertible in K: monodromy at the cusp on the points of order M.          *)
(*                                                                           *)
(* Let E be a Weierstrass curve over kf = K(j(E)) with j(E) transcendental   *)
(* over K, and om an algebraic closure of kf. Then E(om) has a basis P1, P2  *)
(* of its M-torsion and an automorphism sg of om over kf with sg P1 =        *)
(* eps P1 and sg P2 = eps (P1 + P2), eps = 1 or -1.                          *)
(*                                                                           *)
(* The proof: kf embeds into the Laurent series field F = K((q)) with j(E)   *)
(* going to the j-invariant of the Tate curve in q^M; the substitution q ->  *)
(* zt q, zt a primitive M-th root of unity, is an automorphism of F over kf  *)
(* that fixes one point of a basis of the M-torsion of the Tate curve and    *)
(* adds it to the other. It extends to an algebraic closure of F, in which   *)
(* E and the Tate curve are isomorphic by a change of variables (equal j);   *)
(* the change of variables commutes with the automorphism up to one sign,    *)
(* because a curve with c4 and c6 nonzero has the automorphisms 1 and -1     *)
(* only. The algebraic closure of kf inside that field is om.                *)
(*                                                                           *)
(* The needs lines read every file under the numeral priorities of its own   *)
(* fresh load. Numeral priorities of this file: complex, real, num, int from *)
(* the top, pinned after the needs lines; the interface is restored at the   *)
(* end.                                                                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_tate_torsion.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "Algebra/hopf.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqcoeff.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_frobplaces.ml";;
type_invention_error := false;;
needs "FLT/modcurve_qexpfrobplace.ml";;
type_invention_error := false;;
needs "FLT/modcurve_qexparithfrob.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecsupersingj.ml";;
type_invention_error := false;;
needs "FLT/mf_parhoms.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0genus.ml";;
type_invention_error := false;;
needs "FLT/mf_arith.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mf_levelaut.ml";;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0counts.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_laurentindep.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/fibreproducts.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/exterior.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/twochart.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_levelhgauss.ml";;
type_invention_error := false;;
needs "FLT/mf_fldefs.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_charlplace.ml";;
type_invention_error := false;;
needs "FLT/ecssjperfect.ml";;
type_invention_error := false;;
needs "Library/agm.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
prioritize_complex();; prioritize_real();;
prioritize_num();; prioritize_int();;
type_invention_error := false;;
needs "FLT/mg_mod_transvection.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/curvegaloiscover.ml";;
type_invention_error := false;;
needs "FLT/curvegaloisembed.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/ecfrobzmul.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "100/perfect.ml";;
type_invention_error := false;;
needs "100/sqrt.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "100/fourier.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/hermite_class.ml";;
type_invention_error := false;;
needs "FLT/cyclotomic_class.ml";;
type_invention_error := false;;
needs "FLT/cyclotomic_kummer.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_charpred.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_cusps.ml";;
type_invention_error := false;;
needs "FLT/mf_gamma0funfield.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jfibres.ml";;
type_invention_error := false;;
needs "FLT/modcurve_x0degree.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckebar.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_heckediv.ml";;
type_invention_error := false;;
needs "FLT/jonehecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_galdescent.ml";;
type_invention_error := false;;
needs "FLT/modcurve_coeffaut.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_theta.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_thetaeta.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_sixsq.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/mf_periods.ml";;
type_invention_error := false;;
needs "FLT/mf_perinj.ml";;
type_invention_error := false;;
needs "FLT/mf_g0gens.ml";;
type_invention_error := false;;
needs "FLT/mf_heckering.ml";;
type_invention_error := false;;
needs "FLT/mf_heckecomm.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eisannihil.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
type_invention_error := false;;
needs "FLT/heckedata.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangediv.ml";;
type_invention_error := false;;
needs "FLT/modcurve_laurentfamily.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangeauto.ml";;
type_invention_error := false;;
needs "FLT/jonediamondcomm.ml";;
type_invention_error := false;;
needs "FLT/curveconstext.ml";;
type_invention_error := false;;
needs "FLT/curveconstaut.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_basechangegal.ml";;
type_invention_error := false;;
needs "FLT/modcurve_mazurff.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckefinite.ml";;
type_invention_error := false;;
needs "FLT/modcurve_heckeprime.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqnsep.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenprime_state.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenconj.ml";;
type_invention_error := false;;
needs "FLT/finflat.ml";;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/hopfpointcount.ml";;
type_invention_error := false;;
type_invention_error := false;;
prioritize_int();; prioritize_complex();;
prioritize_real();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_phikronecker.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_relrank.ml";;
type_invention_error := false;;
needs "FLT/modcurve_degreebc.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_fieldgen.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_unitseries.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_eqfull.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/polyrange.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_phigendesc.ml";;
type_invention_error := false;;
needs "FLT/modcurve_phigenslot.ml";;
type_invention_error := false;;
needs "FLT/modcurve_jqprimeadjoin.ml";;
type_invention_error := false;;
needs "FLT/modcurve_sharpmonic.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_slotplace.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
type_invention_error := false;;
type_invention_error := false;;
needs "FLT/modcurve_lambdasplit.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_tatej.ml";;

let mg_mod_generic_saved_interface = !the_interface;;
let mg_mod_generic_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two homomorphisms into an abelian group that agree up to sign at every    *)
(* point agree up to one sign.                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISMS_EQ_OR_INV = prove
 (`!G H (f:A->B) g.
        abelian_group H /\
        group_homomorphism (G,H) f /\ group_homomorphism (G,H) g /\
        (!x. x IN group_carrier G ==> f x = g x \/ f x = group_inv H (g x))
        ==> (!x. x IN group_carrier G ==> f x = g x) \/
            (!x. x IN group_carrier G ==> f x = group_inv H (g x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab")
   (CONJUNCTS_THEN2 (LABEL_TAC "hf")
     (CONJUNCTS_THEN2 (LABEL_TAC "hg") (LABEL_TAC "pt")))) THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(g:A->B) a IN group_carrier H /\ g b IN group_carrier H /\
    group_mul G a b IN group_carrier G /\
    f (group_mul G a b) = group_mul H ((f:A->B) a) (f b) /\
    g (group_mul G a b) = group_mul H (g a) (g b)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "hf" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    USE_THEN "hg" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B) a = group_inv H (g a) /\ f b = (g:A->B) b`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "pt" (MP_TAC o SPEC `group_mul G (a:A) b`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_inv H ((g:A->B) a) IN group_carrier H /\
    group_inv H (g b) IN group_carrier H`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL_RCANCEL] THEN
  SUBGOAL_THEN
   `group_mul H (group_inv H ((g:A->B) b)) (group_inv H (g a)) =
    group_mul H (group_inv H (g a)) (group_inv H (g b))`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LCANCEL] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* b2 and b4 under a change of variables; the image of a change of           *)
(* variables and of the j-invariant under a homomorphism of fields; c4 and   *)
(* c6 are nonzero when j is not 0 or 1728.                                   *)
(* ------------------------------------------------------------------------- *)

let EC_COV_B2_B4 = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ec_b2(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ring_div f
             (ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                         (ring_mul f (ring_of_num f 12) r))
             (ring_pow f u 2) /\
            ec_b4(ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            ring_div f
             (ring_add f (ec_b4(f,a1,a2,a3,a4,a6))
               (ring_add f (ring_mul f r (ec_b2(f,a1,a2,a3,a4,a6)))
                           (ring_mul f (ring_of_num f 6) (ring_pow f r 2))))
             (ring_pow f u 4)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ec_cov] THEN
  REWRITE_TAC[ec_b2; ec_b4] THEN
  REPEAT CONJ_TAC THEN COV_RING_TAC);;

let EC_COV_HOMOMORPHIC_IMAGE = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\ ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> ec_cov(k',h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
            (k',h b1,h b2,h b3,h b4,h b6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    not(is_var(lhs(concl th)))))) THEN
  CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
    (ASSUME `field(k:A ring)`)
    (ASSUME `ring_homomorphism(k,k') (h:A->B)`))) THEN
  REWRITE_TAC[]);;

let EC_JINV_HOMOMORPHIC_IMAGE = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6.
        field k /\ ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k)
        ==> ec_jinv(k',h a1,h a2,h a3,h a4,h a6) =
            h(ec_jinv(k,a1,a2,a3,a4,a6))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_c4(k:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) IN ring_carrier k /\
    ec_disc(k,a1,a2,a3,a4,a6) IN ring_carrier k /\
    (h:A->B)(ec_c4(k,a1,a2,a3,a4,a6)) =
    ec_c4(k':B ring,h a1,h a2,h a3,h a4,h a6)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC; RING_CARRIER_TAC;
      FIRST_ASSUM(fun th -> RING_HOMOMORPHISM_IMAGE_TAC th [])];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (ec_disc(k:A ring,a1:A,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ASM_SIMP_TAC[ec_jinv; ring_div; EC_DISC_MAP] THEN
  ASM_SIMP_TAC[ISPECL [`k:A ring`; `k':B ring`] RING_HOMOMORPHISM_MUL_INV;
               ISPECL [`k:A ring`; `k':B ring`] RING_HOMOMORPHISM_POW;
               RING_POW]);;

let EC_C4_C6_NONZERO_OF_JINV = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_jinv(f,a1,a2,a3,a4,a6) = ring_of_num f 1728)
        ==> ~(ec_c4(f,a1,a2,a3,a4,a6) = ring_0 f) /\
            ~(ec_c6(f,a1,a2,a3,a4,a6) = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_C_RELATION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_c6(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_disc(f:A ring,a1:A,a2,a3,a4,a6) IN ring_carrier f`
  MP_TAC THENL
   [REWRITE_TAC[ec_c4; ec_c6; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
  REWRITE_TAC[ec_jinv] THEN
  SPEC_TAC(`ec_disc(f:A ring,a1:A,a2,a3,a4,a6)`,`d:A`) THEN
  SPEC_TAC(`ec_c6(f:A ring,a1:A,a2,a3,a4,a6)`,`c6:A`) THEN
  SPEC_TAC(`ec_c4(f:A ring,a1:A,a2,a3,a4,a6)`,`c4:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
   [UNDISCH_TAC
     `~(ring_div f (ring_pow f (ring_0 f) 3) (d:A) = ring_0 f)` THEN
    ASM_SIMP_TAC[ring_div; RING_POW_ZERO; ARITH_EQ; RING_MUL_LZERO;
                 RING_INV];
    UNDISCH_TAC
     `~(ring_div f (ring_pow f c4 3) (d:A) = ring_of_num f 1728)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_POW_ZERO; ARITH_EQ; RING_SUB_RZERO; RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_OF_NUM; RING_INV;
                 FIELD_MUL_RINV; RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Two changes of variables that carry a curve with c4 and c6 nonzero to     *)
(* the same curve have the same u^2 and the same r (in every                 *)
(* characteristic), so they act in the same way on x-coordinates.            *)
(* ------------------------------------------------------------------------- *)

let MGGN_FIELD_CANCEL = prove
 (`!f:A ring.
     field f
     ==> (!c x y. c IN ring_carrier f /\ x IN ring_carrier f /\
                  y IN ring_carrier f /\ ~(c = ring_0 f) /\
                  ~(x = ring_0 f) /\ ~(y = ring_0 f) /\
                  ring_div f c x = ring_div f c y
                  ==> x = y) /\
         (!p q x. p IN ring_carrier f /\ q IN ring_carrier f /\
                  x IN ring_carrier f /\ ~(x = ring_0 f) /\
                  ring_div f p x = ring_div f q x
                  ==> p = q) /\
         (!x y. x IN ring_carrier f /\ y IN ring_carrier f /\
                ~(x = ring_0 f) /\
                ring_pow f y 4 = ring_pow f x 4 /\
                ring_pow f y 6 = ring_pow f x 6
                ==> ring_pow f y 2 = ring_pow f x 2) /\
         (!r r' b2 b4.
                r IN ring_carrier f /\ r' IN ring_carrier f /\
                b2 IN ring_carrier f /\ b4 IN ring_carrier f /\
                ring_mul f (ring_of_num f 12) r' =
                ring_mul f (ring_of_num f 12) r /\
                ring_add f (ring_mul f r' b2)
                           (ring_mul f (ring_of_num f 6) (ring_pow f r' 2)) =
                ring_add f (ring_mul f r b2)
                           (ring_mul f (ring_of_num f 6) (ring_pow f r 2)) /\
                ~(ring_sub f (ring_pow f b2 2)
                             (ring_mul f (ring_of_num f 24) b4) = ring_0 f)
                ==> r' = r)`,
  let keep_carrier =
    POP_ASSUM_LIST(fun ths -> MAP_EVERY ASSUME_TAC
     (filter (can (term_match [] `(x:A) IN ring_carrier f`) o concl) ths)) in
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[ring_div] THEN STRIP_TAC THEN FIELD_TAC;
    REWRITE_TAC[ring_div] THEN STRIP_TAC THEN FIELD_TAC;
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ring_pow f (x:A) 4`;
      `ring_sub f (ring_pow f y 2) (ring_pow f (x:A) 2)`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_SUB;
                 FIELD_POW_EQ_0; RING_SUB_EQ_0; ARITH_EQ] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `ring_sub f
       (ring_mul f (ring_sub f (ring_pow f x 4) (ring_pow f y 4))
                   (ring_pow f y 2))
       (ring_sub f (ring_pow f x 6) (ring_pow f (y:A) 6))` THEN
    CONJ_TAC THENL
     [keep_carrier THEN RING_TAC;
      ASM_SIMP_TAC[RING_SUB_REFL; RING_POW; RING_MUL_LZERO; RING_0]];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`f:A ring`; `ring_sub f r' (r:A)`;
      `ring_sub f (ring_pow f b2 2)
                  (ring_mul f (ring_of_num f 24) (b4:A))`]
     INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_SUB; RING_MUL;
                 RING_OF_NUM; RING_SUB_EQ_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `ring_add f
       (ring_mul f
         (ring_sub f b2
           (ring_mul f (ring_of_num f 6) (ring_add f r r')))
         (ring_sub f
           (ring_add f (ring_mul f r' b2)
              (ring_mul f (ring_of_num f 6) (ring_pow f r' 2)))
           (ring_add f (ring_mul f r b2)
              (ring_mul f (ring_of_num f 6) (ring_pow f r 2)))))
       (ring_mul f
         (ring_sub f
           (ring_mul f (ring_of_num f 3) (ring_pow f (ring_add f r r') 2))
           (ring_mul f (ring_of_num f 2) b4))
         (ring_sub f (ring_mul f (ring_of_num f 12) r')
                     (ring_mul f (ring_of_num f 12) (r:A))))` THEN
    CONJ_TAC THENL
     [keep_carrier THEN RING_TAC;
      ASM_REWRITE_TAC[] THEN keep_carrier THEN RING_TAC]]);;

let EC_COV_EQ_IMP_U_SQ_R = prove
 (`!f a1 a2 a3 a4 a6 u r s t u' r' s' t':A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_covs f /\ (u',r',s',t') IN ec_covs f /\
        ~(ec_c4(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ~(ec_c6(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_cov(f,a1,a2,a3,a4,a6) (u',r',s',t') =
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t)
        ==> ring_pow f u' 2 = ring_pow f u 2 /\ r' = r`,
  let fc i = el i (CONJUNCTS(UNDISCH(SPEC `f:A ring` MGGN_FIELD_CANCEL))) in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_c4(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_c6(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b2(f,a1,a2,a3,a4,a6) IN ring_carrier f /\
    ec_b4(f:A ring,a1:A,a2,a3,a4,a6) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ec_c4; ec_c6; ec_b2; ec_b4; ec_b6] THEN
    REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
    MP_TAC(AP_TERM `ec_b4:A ring#A#A#A#A#A->A` th) THEN
    MP_TAC(AP_TERM `ec_b2:A ring#A#A#A#A#A->A` th) THEN
    MP_TAC(AP_TERM `ec_c6:A ring#A#A#A#A#A->A` th) THEN
    MP_TAC(AP_TERM `ec_c4:A ring#A#A#A#A#A->A` th)) o
    check (is_eq o concl)) THEN
  ASM_SIMP_TAC[EC_COV_INVARIANTS; EC_COV_B2_B4] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow f u' 4 = ring_pow f (u:A) 4 /\
    ring_pow f u' 6 = ring_pow f u 6`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(fc 0) THENL
     [EXISTS_TAC `ec_c4(f:A ring,a1:A,a2,a3,a4,a6)`;
      EXISTS_TAC `ec_c6(f:A ring,a1:A,a2,a3,a4,a6)`] THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow f u' 2 = ring_pow f (u:A) 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(fc 2) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(fc 3) THEN
  MAP_EVERY EXISTS_TAC
   [`ec_b2(f:A ring,a1:A,a2,a3,a4,a6)`;
    `ec_b4(f:A ring,a1:A,a2,a3,a4,a6)`] THEN
  ASM_REWRITE_TAC[GSYM ec_c4] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_add f (ec_b2(f,a1,a2,a3,a4,a6))
                 (ring_mul f (ring_of_num f 12) r') =
      ring_add f (ec_b2(f:A ring,a1:A,a2,a3,a4,a6))
                 (ring_mul f (ring_of_num f 12) r)`
    MP_TAC THENL
     [MATCH_MP_TAC(fc 1) THEN EXISTS_TAC `ring_pow f (u:A) 2` THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; ARITH_EQ] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_ADD_LCANCEL THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC];
    SUBGOAL_THEN
     `ring_add f (ec_b4(f,a1,a2,a3,a4,a6))
       (ring_add f (ring_mul f r' (ec_b2(f,a1,a2,a3,a4,a6)))
                   (ring_mul f (ring_of_num f 6) (ring_pow f r' 2))) =
      ring_add f (ec_b4(f:A ring,a1:A,a2,a3,a4,a6))
       (ring_add f (ring_mul f r (ec_b2(f,a1,a2,a3,a4,a6)))
                   (ring_mul f (ring_of_num f 6) (ring_pow f r 2)))`
    MP_TAC THENL
     [MATCH_MP_TAC(fc 1) THEN EXISTS_TAC `ring_pow f (u:A) 4` THEN
      ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; ARITH_EQ] THEN
      CONJ_TAC THEN RING_CARRIER_TAC;
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_ADD_LCANCEL THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism ta of a field ob that fixes the image of kf under an      *)
(* embedding ka of an algebraic closure om of kf restricts to om: it is      *)
(* ka sg = ta ka for an element sg of the Galois group of om over kf.        *)
(* ------------------------------------------------------------------------- *)

let MGGN_GALOIS_LIFT = prove
 (`!(kf:B ring) (om:C ring) (ob:D ring) (i2:B->C) (ka:C->D) (ta:D->D).
        algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
        field ob /\ ring_homomorphism (om,ob) ka /\
        ring_homomorphism (ob,ob) ta /\
        (!z. z IN ring_carrier kf ==> ta (ka (i2 z)) = ka (i2 z))
        ==> ?sg. sg IN group_carrier(galois_group (kf,om) i2) /\
                 !x. x IN ring_carrier om ==> ka (sg x) = ta (ka x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (om:C ring) /\ field (kf:B ring) /\
    ring_homomorphism (kf,om) (i2:B->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (om:C ring,ob:D ring) ka /\
    ring_monomorphism (ob,ob) (ta:D->D)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`i2:B->C`; `ka:C->D`; `kf:B ring`; `om:C ring`; `ob:D ring`]
   GALOIS_GROUP_BIJ_RING_HOMOMORPHISM_EXTENSIONS_GEN) THEN
  ASM_REWRITE_TAC[BIJ; SURJ; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o
    SPEC `RESTRICTION (ring_carrier om) ((ta:D->D) o (ka:C->D))` o
    CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
      ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION; o_THM] THEN
      SIMP_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      MATCH_MP_TAC ALGEBRAIC_OVER_ALGEBRAICALLY_CLOSED THEN
      EXISTS_TAC `ob:D ring` THEN ASM_REWRITE_TAC[field_extension] THEN
      MP_TAC(ISPECL
       [`i2:B->C`; `ka:C->D`; `kf:B ring`; `om:C ring`; `ob:D ring`;
        `(ta:D->D) ((ka:C->D) x)`] ALGEBRAIC_OVER_ALGEBRAIC_EXTENSION) THEN
      ASM_REWRITE_TAC[field_extension] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`kf:B ring`; `ob:D ring`; `(ta:D->D) ((ka:C->D) x)`;
        `(ta:D->D) o (ka:C->D) o (i2:B->C)`; `(ka:C->D) o (i2:B->C)`]
       ALGEBRAIC_OVER_EQ_EQ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL
       [`(ka:C->D) o (i2:B->C)`; `ta:D->D`; `kf:B ring`; `ob:D ring`;
        `ob:D ring`; `(ka:C->D) x`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE;
                      RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL
       [`i2:B->C`; `ka:C->D`; `kf:B ring`; `om:C ring`; `ob:D ring`; `x:C`]
       ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SMT_TAC[algebraic_extension]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `sg:C->C` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:C`) THEN
  ASM_REWRITE_TAC[RESTRICTION; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Along an embedding ka of algebraically closed fields the points killed by *)
(* M of a curve (M invertible) correspond: both sets have M^2 elements.      *)
(* ------------------------------------------------------------------------- *)

let MGGN_TORSION_LIFT = prove
 (`!(om:C ring) (ob:D ring) (ka:C->D) p1 p2 p3 p4 p6 M.
        algebraically_closed_field om /\ algebraically_closed_field ob /\
        ring_homomorphism (om,ob) ka /\
        p1 IN ring_carrier om /\ p2 IN ring_carrier om /\
        p3 IN ring_carrier om /\ p4 IN ring_carrier om /\
        p6 IN ring_carrier om /\
        ~(ec_disc (om,p1,p2,p3,p4,p6) = ring_0 om) /\
        ~(ring_of_num om M = ring_0 om)
        ==> !Q. Q IN ec_points (ob,ka p1,ka p2,ka p3,ka p4,ka p6) /\
                group_pow (ec_group (ob,ka p1,ka p2,ka p3,ka p4,ka p6))
                          Q M = NONE
                ==> ?P. P IN ec_points (om,p1,p2,p3,p4,p6) /\
                        group_pow (ec_group (om,p1,p2,p3,p4,p6)) P M =
                        NONE /\
                        ec_map ka P = Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (om:C ring) /\ field (ob:D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (om:C ring,ob:D ring) ka` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ka:C->D) p1 IN ring_carrier ob /\ ka p2 IN ring_carrier ob /\
    ka p3 IN ring_carrier ob /\ ka p4 IN ring_carrier ob /\
    ka p6 IN ring_carrier ob`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc (ob,(ka:C->D) p1,ka p2,ka p3,ka p4,ka p6) = ring_0 ob) /\
    ~(ring_of_num ob M = ring_0 ob)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_DISC_MONOMORPHISM] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_points (om,p1:C,p2,p3,p4,p6) = ec_curve (om,p1,p2,p3,p4,p6) /\
    ec_points (ob,(ka:C->D) p1,ka p2,ka p3,ka p4,ka p6) =
    ec_curve (ob,ka p1,ka p2,ka p3,ka p4,ka p6) /\
    group_carrier (ec_group (om,p1,p2,p3,p4,p6)) =
    ec_curve (om,p1,p2,p3,p4,p6) /\
    group_id (ec_group (om,p1,p2,p3,p4,p6)) = NONE`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_GROUP; EC_GROUP_CURVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (om,p1,p2,p3,p4,p6),
      ec_group (ob,(ka:C->D) p1,ka p2,ka p3,ka p4,ka p6)) (ec_map ka)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_MAP_GROUP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`om:C ring`; `p1:C`; `p2:C`; `p3:C`; `p4:C`; `p6:C`; `M:num`]
   EC_TORSION_CARD) THEN
  MP_TAC(ISPECL
   [`ob:D ring`; `(ka:C->D) p1`; `(ka:C->D) p2`; `(ka:C->D) p3`;
    `(ka:C->D) p4`; `(ka:C->D) p6`; `M:num`] EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  ABBREV_TAC
   `sb = {p | ec_curve (ob,(ka:C->D) p1,ka p2,ka p3,ka p4,ka p6) p /\
              group_pow (ec_group (ob,ka p1,ka p2,ka p3,ka p4,ka p6)) p M =
              NONE}` THEN
  ABBREV_TAC
   `sa = {p | ec_curve (om,p1:C,p2,p3,p4,p6) p /\
              group_pow (ec_group (om,p1,p2,p3,p4,p6)) p M = NONE}` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (ec_map (ka:C->D)) sa = sb` (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["sa"; "sb"] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `p:(C#C)option` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC EC_CURVE_MAP THEN EXISTS_TAC `om:C ring` THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM(fun th ->
          MP_TAC(SPECL [`p:(C#C)option`; `M:num`]
            (MATCH_MP GROUP_HOMOMORPHISM_POW th))) THEN
        ASM_REWRITE_TAC[IN] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[ec_map]];
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `CARD(sa:(C#C)option->bool)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "sa" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
                  option_DISTINCT; option_INJ; PAIR_EQ] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_monomorphism]) THEN
      ASM_SMT_TAC[option_DISTINCT]];
    ALL_TAC] THEN
  X_GEN_TAC `Q:(D#D)option` THEN ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Q:(D#D)option) IN sb` MP_TAC THENL
   [EXPAND_TAC "sb" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `P:(C#C)option` THEN EXPAND_TAC "sa" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A change of variables between two curves W and V whose coefficients are   *)
(* fixed by a field homomorphism ta, c4 and c6 of W nonzero, commutes with   *)
(* the action of ta on the points up to one sign.                            *)
(* ------------------------------------------------------------------------- *)

let MGGN_COV_GALOIS_SIGN = prove
 (`!(f:A ring) (ta:A->A) w1 w2 w3 w4 w6 v1 v2 v3 v4 v6 u r s t.
        field f /\ ring_homomorphism (f,f) ta /\
        w1 IN ring_carrier f /\ w2 IN ring_carrier f /\ w3 IN ring_carrier f /\
        w4 IN ring_carrier f /\ w6 IN ring_carrier f /\
        ta w1 = w1 /\ ta w2 = w2 /\ ta w3 = w3 /\ ta w4 = w4 /\ ta w6 = w6 /\
        ta v1 = v1 /\ ta v2 = v2 /\ ta v3 = v3 /\ ta v4 = v4 /\ ta v6 = v6 /\
        ~(ec_disc (f,w1,w2,w3,w4,w6) = ring_0 f) /\
        ~(ec_disc (f,v1,v2,v3,v4,v6) = ring_0 f) /\
        ~(ec_c4 (f,w1,w2,w3,w4,w6) = ring_0 f) /\
        ~(ec_c6 (f,w1,w2,w3,w4,w6) = ring_0 f) /\
        (u,r,s,t) IN ec_covs f /\
        ec_cov (f,w1,w2,w3,w4,w6) (u,r,s,t) = (f,v1,v2,v3,v4,v6)
        ==> ?eps. (eps = &1 \/ eps = -- &1) /\
                  !Q. Q IN ec_points (f,w1,w2,w3,w4,w6)
                      ==> ec_map ta (ec_cov_point f (u,r,s,t) Q) =
                          group_zpow (ec_group (f,v1,v2,v3,v4,v6))
                           (ec_cov_point f (u,r,s,t) (ec_map ta Q)) eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  SUBGOAL_THEN `ring_monomorphism (f:A ring,f) (ta:A->A)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `v1 IN ring_carrier f /\ v2 IN ring_carrier f /\ v3 IN ring_carrier f /\
    v4 IN ring_carrier f /\ (v6:A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`f:A ring`; `w1:A`; `w2:A`; `w3:A`; `w4:A`; `w6:A`;
      `f:A ring`; `v1:A`; `v2:A`; `v3:A`; `v4:A`; `v6:A`]
     EC_ISOMORPHIC_COEFFS) THEN
    ASM_REWRITE_TAC[ec_isomorphic] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `f:A ring`; `ta:A->A`; `w1:A`; `w2:A`; `w3:A`; `w4:A`;
    `w6:A`; `u:A`; `r:A`; `s:A`; `t:A`; `v1:A`; `v2:A`; `v3:A`; `v4:A`;
    `v6:A`] EC_COV_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `w1:A`; `w2:A`; `w3:A`; `w4:A`; `w6:A`;
    `u:A`; `r:A`; `s:A`; `t:A`;
    `(ta:A->A) u`; `(ta:A->A) r`; `(ta:A->A) s`; `(ta:A->A) t`]
   EC_COV_EQ_IMP_U_SQ_R) THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `group_carrier (ec_group (f,w1,w2,w3,w4,w6)) =
    ec_curve (f:A ring,w1:A,w2,w3,w4,w6) /\
    group_carrier (ec_group (f,v1,v2,v3,v4,v6)) =
    ec_curve (f,v1,v2,v3,v4,v6) /\
    ec_points (f,w1,w2,w3,w4,w6) = ec_curve (f,w1,w2,w3,w4,w6)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_GROUP; EC_GROUP_CURVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ec_group (f,w1,w2,w3,w4,w6),ec_group (f,v1,v2,v3,v4,v6))
     (ec_cov_point f (u:A,r,s,t)) /\
    group_homomorphism
     (ec_group (f,w1,w2,w3,w4,w6),ec_group (f,w1,w2,w3,w4,w6))
     (ec_map (ta:A->A)) /\
    group_homomorphism
     (ec_group (f,v1,v2,v3,v4,v6),ec_group (f,v1,v2,v3,v4,v6))
     (ec_map ta)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(ISPECL
       [`f:A ring`; `w1:A`; `w2:A`; `w3:A`; `w4:A`; `w6:A`;
        `u:A`; `r:A`; `s:A`; `t:A`] EC_COV_GROUP_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`f:A ring`; `f:A ring`; `ta:A->A`; `w1:A`; `w2:A`; `w3:A`; `w4:A`;
        `w6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`f:A ring`; `f:A ring`; `ta:A->A`; `v1:A`; `v2:A`; `v3:A`; `v4:A`;
        `v6:A`] EC_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN group_carrier (ec_group (f,w1,w2,w3,w4,w6))
        ==> ((ec_map (ta:A->A)) o (ec_cov_point f (u:A,r,s,t))) Q =
            ((ec_cov_point f (u,r,s,t)) o (ec_map ta)) Q \/
            ((ec_map ta) o (ec_cov_point f (u,r,s,t))) Q =
            group_inv (ec_group (f,v1,v2,v3,v4,v6))
             (((ec_cov_point f (u,r,s,t)) o (ec_map ta)) Q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:(A#A)option` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN
     `ec_map (ta:A->A) (ec_cov_point f (u:A,r,s,t) Q) IN
      group_carrier (ec_group (f,v1,v2,v3,v4,v6)) /\
      ec_cov_point f (u,r,s,t) (ec_map ta Q) IN
      group_carrier (ec_group (f,v1,v2,v3,v4,v6))`
    MP_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE
       [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(Q:(A#A)option) IN group_carrier (ec_group (f,w1,w2,w3,w4,w6))` THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
    REWRITE_TAC[IN; FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map;
                ec_cov_point] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier f /\ y IN ring_carrier f`
    STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN SIMP_TAC[ec_curve]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ta:A->A) (ring_div f (ring_sub f x r) (ring_pow f u 2)) =
      ring_div f (ring_sub f (ta x) r) (ring_pow f u 2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL
       [`f:A ring`; `f:A ring`; `ta:A->A`; `ring_sub f x r:A`;
        `ring_pow f u 2:A`] RING_HOMOMORPHISM_MUL_INV) THEN
      ASM_SIMP_TAC[RING_SUB; FIELD_UNIT; RING_POW; FIELD_POW_EQ_0;
                   ARITH_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                     MATCH_MP RING_HOMOMORPHISM_POW th]);
      ALL_TAC] THEN
    STRIP_TAC THEN MATCH_MP_TAC EC_GROUP_SAME_X THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ec_group (f:A ring,w1:A,w2,w3,w4,w6)`;
    `ec_group (f:A ring,v1:A,v2,v3,v4,v6)`;
    `(ec_map (ta:A->A)) o (ec_cov_point f (u:A,r,s,t))`;
    `(ec_cov_point f (u:A,r,s,t)) o (ec_map (ta:A->A))`]
   GROUP_HOMOMORPHISMS_EQ_OR_INV) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  let fin th =
    REWRITE_TAC[] THEN X_GEN_TAC `Q:(A#A)option` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ec_cov_point f (u:A,r,s,t) (ec_map (ta:A->A) Q) IN
      group_carrier (ec_group (f,v1,v2,v3,v4,v6))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE
       [group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_SMT_TAC[];
      REMOVE_THEN "sgn" (MP_TAC o SPEC `Q:(A#A)option`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC th THEN
      FIRST_ASSUM ACCEPT_TAC] in
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "sgn")) THENL
   [EXISTS_TAC `&1:int` THEN fin GROUP_ZPOW_1;
    EXISTS_TAC `-- &1:int` THEN fin GROUP_ZPOW_MINUS1]);;

(* ------------------------------------------------------------------------- *)
(* Two homomorphisms of a field that agree on a set agree on the subfield it *)
(* generates; the map on points of an injective homomorphism is injective.   *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_MUL_ZPOW = prove
 (`!G H (f:A->B) x y a b.
        group_homomorphism (G,H) f /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> f (group_mul G (group_zpow G x a) (group_zpow G y b)) =
            group_mul H (group_zpow H (f x) a) (group_zpow H (f y) b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GROUP_ZPOW; GSYM(MATCH_MP GROUP_HOMOMORPHISM_ZPOW th)]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[GROUP_ZPOW]);;

let RING_HOMOMORPHISMS_EQ_SUBFIELD_GENERATED = prove
 (`!(k:A ring) (l:B ring) (f:A->B) g s.
        field k /\ ring_homomorphism (k,l) f /\ ring_homomorphism (k,l) g /\
        (!x. x IN ring_carrier k /\ x IN s ==> f x = g x)
        ==> !x. x IN ring_carrier(subfield_generated k s) ==> f x = g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INDUCT THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    FIRST_ASSUM ACCEPT_TAC;
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    ASM_MESON_TAC[RING_HOMOMORPHISM_1];
    ASM_MESON_TAC[RING_HOMOMORPHISM_NEG];
    ASM_SMT_TAC[RING_HOMOMORPHISM_INV; FIELD_UNIT];
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD];
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL]]);;

let EC_MAP_INJECTIVE = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 P Q.
        ring_monomorphism (k,k') h /\
        ec_curve (k,a1,a2,a3,a4,a6) P /\ ec_curve (k,a1,a2,a3,a4,a6) Q /\
        ec_map h P = ec_map h Q
        ==> P = Q`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
              option_DISTINCT; option_INJ; PAIR_EQ; ring_monomorphism] THEN
  MESON_TAC[option_DISTINCT]);;

let EC_MAP_COMPOSE_COMMUTE = prove
 (`!k (h:A->B) (g:A->A) (g':B->B) a1 a2 a3 a4 a6 P.
        (!x. x IN ring_carrier k ==> h (g x) = g' (h x)) /\
        ec_curve (k,a1,a2,a3,a4,a6) P
        ==> ec_map h (ec_map g P) = ec_map g' (ec_map h P)`,
  REPLICATE_TAC 9 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve;
              option_INJ; PAIR_EQ] THEN
  MESON_TAC[]);;

let EC_COV_POINT_MAP_EQ_NONE = prove
 (`!(f:B ring) (h:A->B) c P.
        ec_cov_point f c (ec_map h P) = NONE ==> P = NONE`,
  REWRITE_TAC[FORALL_PAIR_THM; FORALL_OPTION_THM; ec_map; ec_cov_point;
              option_DISTINCT] THEN
  MESON_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The monodromy at the cusp for 2 <= M, an algebraic closure ob of the      *)
(* Laurent series field being given.                                         *)
(* ------------------------------------------------------------------------- *)

let MGGN_CUSP_MONODROMY = prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (ob:D ring) (i1:A->B) (i2:B->C)
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ 2 <= M /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       field kf /\ ring_homomorphism (k0,kf) i1 /\
       algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
       algebraic_extension (laurent_field k0,ob) jf /\
       algebraically_closed_field ob /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       subfield_generated kf
        (ec_jinv (kf,a1,a2,a3,a4,a6) INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> ?P1 P2 sg eps.
             P1 IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             P2 IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             sg IN group_carrier(galois_group (kf,om) i2) /\
             group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                       P1 M = NONE /\
             group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                       P2 M = NONE /\
             (!a b. group_mul (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                      (group_zpow
                        (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P1 a)
                      (group_zpow
                        (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P2 b) =
                    NONE
                    ==> (&M:int) divides a /\ (&M:int) divides b) /\
             (eps = &1 \/ eps = -- &1) /\
             ec_map sg P1 =
             group_zpow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                        P1 eps /\
             ec_map sg P2 =
             group_zpow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
              (group_mul (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                         P1 P2) eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k0:A ring) /\ field (om:C ring) /\ field (ob:D ring) /\ ~(M = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (kf:B ring,om:C ring) i2 /\
    ring_homomorphism (kf,om) i2 /\
    ring_monomorphism (k0:A ring,kf) i1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension; field_extension];
      ASM_SMT_TAC[algebraic_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]];
    ALL_TAC] THEN
  (* a primitive M-th root of unity and the Laurent series field *)
  MP_TAC(ISPECL [`k0:A ring`; `M:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k0 (zt:A) M = ring_1 k0 /\ ~(zt = ring_0 k0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:A ring`; `zt:A`; `M:num`] RING_ORDER_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `M:num`) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow k0 (ring_0 k0) M = ring_1 (k0:A ring)` THEN
    ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k0:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k0:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k0:A ring`; `M:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `zt:A`] RING_HOMOMORPHISM_LAURENT_QTWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_extension (k0:A ring,laurent_field k0) (laurent_const k0) /\
    field_extension (k0,kf:B ring) i1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[field_extension] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (laurent_field (k0:A ring))
        ==> laurent_qexpand k0 M z IN ring_carrier (laurent_field k0) /\
            laurent_qtwist k0 zt (laurent_qexpand k0 M z) =
            laurent_qexpand k0 M z`
   (LABEL_TAC "qe") THENL
   [REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      MATCH_MP_TAC LAURENT_QTWIST_QEXPAND_ROOT_OF_UNITY THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the Tate curve in q^M: its points from the torsion theorem, its j *)
  MP_TAC(ISPECL [`k0:A ring`; `M:num`; `zt:A`]
    EXISTS_POINT_TATEBASE_QTWIST_EQ_ADD) THEN
  ASM_REWRITE_TAC[modular_tatebase; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`xa:((1->num)->A)#((1->num)->A)->bool`;
    `ya:((1->num)->A)#((1->num)->A)->bool`;
    `xb:((1->num)->A)#((1->num)->A)->bool`;
    `yb:((1->num)->A)#((1->num)->A)->bool`] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
     ["tA",0; "tB",1; "tMA",3; "tMB",4; "tind",5; "txa",6; "tya",7;
      "tAB",8]) THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:A ring)`; `laurent_field (k0:A ring)`;
    `laurent_qexpand (k0:A ring) M`;
    `ring_1 (laurent_field (k0:A ring))`;
    `ring_0 (laurent_field (k0:A ring))`;
    `ring_0 (laurent_field (k0:A ring))`;
    `laurent_ofint (k0:A ring) modular_tatea4`;
    `laurent_ofint (k0:A ring) modular_tatea6`]
   EC_JINV_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_1; RING_0; LAURENT_OFINT_CARRIER;
               GSYM modular_tatelaurent; MODULAR_TATELAURENT_JINV] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `k0:A ring` MODULAR_TATELAURENT_ELLIPTIC) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    DISCH_THEN(LABEL_TAC "jT")] THEN
  MP_TAC(ISPECL [`k0:A ring`; `M:num`] MODULAR_TATEBASE_ELLIPTIC) THEN
  ASM_SIMP_TAC[FIELD_UNIT; modular_tatebase] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:A ring`; `M:num`]
    LAURENT_QEXPAND_MODULAR_JQ_TRANSCENDENTAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "qe" (fun th ->
    MAP_EVERY (fun z -> MP_TAC(SPEC z th))
     [`ring_1 (laurent_field (k0:A ring))`;
      `ring_0 (laurent_field (k0:A ring))`;
      `laurent_ofint (k0:A ring) modular_tatea4`;
      `laurent_ofint (k0:A ring) modular_tatea6`;
      `modular_jq (k0:A ring)`]) THEN
  ASM_SIMP_TAC[RING_1; RING_0; LAURENT_OFINT_CARRIER; MODULAR_JQ] THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `t1 = laurent_qexpand (k0:A ring) M (ring_1 (laurent_field k0))` THEN
  ABBREV_TAC
   `t2 = laurent_qexpand (k0:A ring) M (ring_0 (laurent_field k0))` THEN
  ABBREV_TAC
   `t4 = laurent_qexpand (k0:A ring) M
          (laurent_ofint k0 modular_tatea4)` THEN
  ABBREV_TAC
   `t6 = laurent_qexpand (k0:A ring) M
          (laurent_ofint k0 modular_tatea6)` THEN
  ABBREV_TAC `jt = laurent_qexpand (k0:A ring) M (modular_jq k0)` THEN
  (* the embedding io of kf into the Laurent field; the twist fixes it *)
  MP_TAC(ISPECL
   [`k0:A ring`; `kf:B ring`; `laurent_field (k0:A ring)`; `i1:A->B`;
    `laurent_const (k0:A ring)`; `ec_jinv (kf:B ring,a1:B,a2,a3,a4,a6)`;
    `jt:((1->num)->A)#((1->num)->A)->bool`]
   CURVE_SUBFIELD_TRANSCENDENTAL_MAP) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `io:B->((1->num)->A)#((1->num)->A)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier kf
        ==> laurent_qtwist (k0:A ring) zt
             ((io:B->((1->num)->A)#((1->num)->A)->bool) z) = io z`
   (LABEL_TAC "fix") THENL
   [MP_TAC(ISPECL
     [`kf:B ring`; `laurent_field (k0:A ring)`;
      `(laurent_qtwist (k0:A ring) zt) o
       (io:B->((1->num)->A)#((1->num)->A)->bool)`;
      `io:B->((1->num)->A)#((1->num)->A)->bool`;
      `ec_jinv (kf:B ring,a1:B,a2,a3,a4,a6) INSERT
       IMAGE (i1:A->B) (ring_carrier k0)`]
     RING_HOMOMORPHISMS_EQ_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN X_GEN_TAC `z:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN2 SUBST1_TAC
     (X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))) THENL
     [ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC LAURENT_QTWIST_CONST THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(jt = ring_0 (laurent_field (k0:A ring))) /\
    ~(jt = ring_of_num (laurent_field k0) 1728)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `laurent_field (k0:A ring)`; `laurent_const (k0:A ring)`;
      `jt:((1->num)->A)#((1->num)->A)->bool`]
     TRANSCENDENTAL_OVER_NE_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 (k0:A ring)`) THEN
      ASM_SMT_TAC[RING_0; RING_HOMOMORPHISM_0];
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num (k0:A ring) 1728`) THEN
      ASM_SMT_TAC[RING_OF_NUM; RING_HOMOMORPHISM_RING_OF_NUM]];
    ALL_TAC] THEN
  (* the automorphism ta of ob over the twist; the embedding ka of om *)
  SUBGOAL_THEN
   `field_extension (laurent_field (k0:A ring),ob:D ring) jf /\
    ring_monomorphism (laurent_field k0,ob) jf /\
    ring_homomorphism (laurent_field k0,ob) jf /\
    ec_jinv (kf:B ring,a1:B,a2,a3,a4,a6) IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; field_extension; transcendental_over;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (laurent_field k0,laurent_field k0)
                     (laurent_qtwist (k0:A ring) zt)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    EXISTS_TAC `laurent_qtwist (k0:A ring) (ring_inv k0 zt)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_LAURENT_QTWIST; RING_INV; FIELD_INV_EQ_0;
                 LAURENT_QTWIST_QTWIST; FIELD_MUL_LINV; FIELD_MUL_RINV;
                 LAURENT_QTWIST_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k0:A ring)`; `ob:D ring`; `ob:D ring`;
    `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) o
     laurent_qtwist (k0:A ring) zt`]
   ALGEBRAIC_CLOSURE_UNIQUE_EXPLICIT) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_EXTENSION_TRANS THEN
    EXISTS_TAC `laurent_field (k0:A ring)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ALGEBRAIC_EXTENSION_ISOMORPHISM THEN ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `ta:D->D` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `ring_homomorphism (ob:D ring,ob) (ta:D->D)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:B ring`; `om:C ring`; `ob:D ring`; `i2:B->C`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) o
     (io:B->((1->num)->A)#((1->num)->A)->bool)`]
   ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `ka:C->D`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kaio")))] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier kf
        ==> (ta:D->D) ((ka:C->D) ((i2:B->C) z)) = ka (i2 z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(io:B->((1->num)->A)#((1->num)->A)->bool) z IN
      ring_carrier (laurent_field (k0:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:B ring`; `om:C ring`; `ob:D ring`; `i2:B->C`; `ka:C->D`; `ta:D->D`]
   MGGN_GALOIS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:C->C` STRIP_ASSUME_TAC) THEN
  (* the two curves over ob: the image of E and that of the Tate curve *)
  SUBGOAL_THEN `ring_monomorphism (om:C ring,ob:D ring) ka` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i2:B->C) a1 IN ring_carrier om /\ i2 a2 IN ring_carrier om /\
    i2 a3 IN ring_carrier om /\ i2 a4 IN ring_carrier om /\
    i2 a6 IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ka:C->D) ((i2:B->C) a1) IN ring_carrier ob /\
    ka (i2 a2) IN ring_carrier ob /\ ka (i2 a3) IN ring_carrier ob /\
    ka (i2 a4) IN ring_carrier ob /\ ka (i2 a6) IN ring_carrier ob /\
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) t1 IN ring_carrier ob /\
    jf t2 IN ring_carrier ob /\ jf t4 IN ring_carrier ob /\
    jf t6 IN ring_carrier ob`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_jinv (ob,(ka:C->D) ((i2:B->C) a1),ka (i2 a2),ka (i2 a3),ka (i2 a4),
             ka (i2 a6)) =
    (jf:(((1->num)->A)#((1->num)->A)->bool)->D) jt /\
    ec_jinv (ob,jf t1,jf t2,jf t2,jf t4,jf t6) = jf jt /\
    ~(ec_disc (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) = ring_0 om) /\
    ~(ec_disc (ob,ka (i2 a1),ka (i2 a2),ka (i2 a3),ka (i2 a4),ka (i2 a6)) =
      ring_0 ob) /\
    ~(ec_disc (ob,jf t1,jf t2,jf t2,jf t4,jf t6) = ring_0 ob)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `(c /\ d /\ e) /\ (c ==> a) /\ b ==> a /\ b /\ c /\ d /\ e`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[EC_DISC_MONOMORPHISM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL
       [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
        `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
       EC_JINV_HOMOMORPHIC_IMAGE) THEN
      MP_TAC(ISPECL
       [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
        `a6:B`] EC_JINV_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`laurent_field (k0:A ring)`; `ob:D ring`;
        `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
        `t1:((1->num)->A)#((1->num)->A)->bool`;
        `t2:((1->num)->A)#((1->num)->A)->bool`;
        `t2:((1->num)->A)#((1->num)->A)->bool`;
        `t4:((1->num)->A)#((1->num)->A)->bool`;
        `t6:((1->num)->A)#((1->num)->A)->bool`]
       EC_JINV_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "kaio" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(ta:D->D) ((ka:C->D) ((i2:B->C) a1)) = ka (i2 a1) /\
    ta (ka (i2 a2)) = ka (i2 a2) /\ ta (ka (i2 a3)) = ka (i2 a3) /\
    ta (ka (i2 a4)) = ka (i2 a4) /\ ta (ka (i2 a6)) = ka (i2 a6) /\
    ta ((jf:(((1->num)->A)#((1->num)->A)->bool)->D) t1) = jf t1 /\
    ta (jf t2) = jf t2 /\ ta (jf t4) = jf t4 /\ ta (jf t6) = jf t6`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_c4 (ob,(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t1,jf t2,jf t2,
             jf t4,jf t6) = ring_0 ob) /\
    ~(ec_c6 (ob,jf t1,jf t2,jf t2,jf t4,jf t6) = ring_0 ob)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC EC_C4_C6_NONZERO_OF_JINV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
      ASM_SMT_TAC[ring_monomorphism; RING_OF_NUM;
                    RING_HOMOMORPHISM_RING_OF_NUM]];
    ALL_TAC] THEN
  (* the change of variables from the Tate curve to E, and its sign *)
  MP_TAC(ISPECL
   [`ob:D ring`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t1`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t2`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t2`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t4`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t6`;
    `(ka:C->D) ((i2:B->C) a1)`; `(ka:C->D) ((i2:B->C) a2)`;
    `(ka:C->D) ((i2:B->C) a3)`; `(ka:C->D) ((i2:B->C) a4)`;
    `(ka:C->D) ((i2:B->C) a6)`] EC_JINV_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[ec_isomorphic; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:D`; `r:D`; `s:D`; `t:D`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ob:D ring`; `ta:D->D`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t1`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t2`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t2`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t4`;
    `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t6`;
    `(ka:C->D) ((i2:B->C) a1)`; `(ka:C->D) ((i2:B->C) a2)`;
    `(ka:C->D) ((i2:B->C) a3)`; `(ka:C->D) ((i2:B->C) a4)`;
    `(ka:C->D) ((i2:B->C) a6)`; `u:D`; `r:D`; `s:D`; `t:D`]
   MGGN_COV_GALOIS_SIGN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sign"))) THEN
  (* the group homomorphisms between the four groups of points *)
  ABBREV_TAC
   `grt = ec_group (laurent_field (k0:A ring),t1,t2,t2,t4,t6)` THEN
  ABBREV_TAC
   `grw = ec_group (ob:D ring,
          (jf:(((1->num)->A)#((1->num)->A)->bool)->D) t1,jf t2,jf t2,
          jf t4,jf t6)` THEN
  ABBREV_TAC
   `grv = ec_group (ob:D ring,(ka:C->D) ((i2:B->C) a1),ka (i2 a2),
                   ka (i2 a3),ka (i2 a4),ka (i2 a6))` THEN
  ABBREV_TAC
   `gro = ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_EC_COVS]) THEN
  SUBGOAL_THEN
   `ring_monomorphism (om:C ring,om) (sg:C->C) /\
    (!x. x IN ring_carrier kf ==> sg ((i2:B->C) x) = i2 x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_MONOMORPHISM; GALOIS_GROUP_FIXES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (grt,grw)
     (ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D)) /\
    group_homomorphism (grw,grv) (ec_cov_point ob (u:D,r,s,t)) /\
    group_homomorphism (gro,grv) (ec_map (ka:C->D)) /\
    group_homomorphism (gro,gro) (ec_map (sg:C->C))`
   (fun th ->
      let l = CONJUNCTS th in
      MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
       ["hjf",0; "hph",1; "hka",2; "hsg",3]) THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`laurent_field (k0:A ring)`; `ob:D ring`;
        `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
        `t1:((1->num)->A)#((1->num)->A)->bool`;
        `t2:((1->num)->A)#((1->num)->A)->bool`;
        `t2:((1->num)->A)#((1->num)->A)->bool`;
        `t4:((1->num)->A)#((1->num)->A)->bool`;
        `t6:((1->num)->A)#((1->num)->A)->bool`]
       EC_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(ISPECL
       [`ob:D ring`;
        `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t1`;
        `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t2`;
        `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t2`;
        `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t4`;
        `(jf:(((1->num)->A)#((1->num)->A)->bool)->D) t6`;
        `u:D`; `r:D`; `s:D`; `t:D`] EC_COV_GROUP_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
        `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
       EC_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`om:C ring`; `om:C ring`; `sg:C->C`; `(i2:B->C) a1`; `(i2:B->C) a2`;
        `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
       EC_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier grt =
    ec_points (laurent_field (k0:A ring),t1,t2,t2,t4,t6) /\
    group_carrier grw =
    ec_points (ob:D ring,
      (jf:(((1->num)->A)#((1->num)->A)->bool)->D) t1,jf t2,jf t2,
      jf t4,jf t6) /\
    group_carrier grv =
    ec_points (ob,(ka:C->D) ((i2:B->C) a1),ka (i2 a2),ka (i2 a3),
               ka (i2 a4),ka (i2 a6)) /\
    group_carrier gro = ec_points (om:C ring,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["grt"; "grw"; "grv"; "gro"] THEN
    ASM_SMT_TAC[EC_GROUP];
    ALL_TAC] THEN
  (* the points over ob: the images pa, pb of the two Tate points *)
  SUBGOAL_THEN
   `group_homomorphism (grt,grv)
     ((ec_cov_point ob (u:D,r,s,t)) o
      (ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D)))`
   (LABEL_TAC "hc") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xa:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier (laurent_field (k0:A ring)) /\
    ya IN ring_carrier (laurent_field k0) /\
    xb IN ring_carrier (laurent_field k0) /\
    yb IN ring_carrier (laurent_field k0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "tA" (MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE o
      REWRITE_RULE[IN]) THEN
    USE_THEN "tB" (MP_TAC o MATCH_MP EC_POINTS_IMP_CURVE o
      REWRITE_RULE[IN]) THEN
    SIMP_TAC[ec_curve];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SOME(xa:((1->num)->A)#((1->num)->A)->bool,
         ya:((1->num)->A)#((1->num)->A)->bool) IN group_carrier grt /\
    SOME(xb:((1->num)->A)#((1->num)->A)->bool,
         yb:((1->num)->A)#((1->num)->A)->bool) IN group_carrier grt`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier grt
        ==> ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D) x IN
            group_carrier grw /\
            ec_cov_point ob (u:D,r,s,t) (ec_map jf x) IN group_carrier grv`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ec_map (ta:D->D)
     (ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D) (SOME(xa,ya))) =
    ec_map jf (SOME(xa,ya)) /\
    ec_map ta (ec_map jf (SOME(xb,yb))) =
    group_mul grw (ec_map jf (SOME(xa,ya))) (ec_map jf (SOME(xb,yb)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[ec_map] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D)
       (SOME(laurent_qtwist (k0:A ring) zt xb,laurent_qtwist k0 zt yb))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ec_map] THEN ASM_SIMP_TAC[];
      USE_THEN "tAB" SUBST1_TAC THEN
      USE_THEN "hjf" (MATCH_MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?pa pb.
        pa IN group_carrier grv /\ pb IN group_carrier grv /\
        group_pow grv pa M = NONE /\ group_pow grv pb M = NONE /\
        (!a b. group_mul grv (group_zpow grv pa a) (group_zpow grv pb b) =
               NONE
               ==> (&M:int) divides a /\ (&M:int) divides b) /\
        ec_map (ta:D->D) pa = group_zpow grv pa eps /\
        ec_map ta pb = group_zpow grv (group_mul grv pa pb) eps`
   (X_CHOOSE_THEN `pa:(D#D)option` (X_CHOOSE_THEN `pb:(D#D)option`
     (fun th ->
        let l = CONJUNCTS th in
        MAP_EVERY (fun (n,i) -> LABEL_TAC n (el i l))
         ["pa",0; "pb",1; "pMa",2; "pMb",3; "pind",4; "pta",5; "ptb",6])))
  THENL
   [MAP_EVERY EXISTS_TAC
     [`ec_cov_point ob (u:D,r,s,t)
        (ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D) (SOME(xa,ya)))`;
      `ec_cov_point ob (u:D,r,s,t)
        (ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D)
                (SOME(xb,yb)))`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      USE_THEN "hc" (MP_TAC o
        SPECL [`SOME(xa:((1->num)->A)#((1->num)->A)->bool,
                     ya:((1->num)->A)#((1->num)->A)->bool)`; `M:num`] o
        MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[o_THM; CONJUNCT1 ec_map; CONJUNCT1 ec_cov_point] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      USE_THEN "hc" (MP_TAC o
        SPECL [`SOME(xb:((1->num)->A)#((1->num)->A)->bool,
                     yb:((1->num)->A)#((1->num)->A)->bool)`; `M:num`] o
        MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[o_THM; CONJUNCT1 ec_map; CONJUNCT1 ec_cov_point] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_TAC THEN
      USE_THEN "tind" MATCH_MP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`ob:D ring`; `jf:(((1->num)->A)#((1->num)->A)->bool)->D`;
        `(u:D,r:D,s:D,t:D)`] EC_COV_POINT_MAP_EQ_NONE) THEN
      USE_THEN "hc" (MP_TAC o
        SPECL [`SOME(xa:((1->num)->A)#((1->num)->A)->bool,
                     ya:((1->num)->A)#((1->num)->A)->bool)`;
               `SOME(xb:((1->num)->A)#((1->num)->A)->bool,
                     yb:((1->num)->A)#((1->num)->A)->bool)`;
               `a:int`; `b:int`] o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_MUL_ZPOW)) THEN
      ASM_REWRITE_TAC[o_THM];
      USE_THEN "sign" (MP_TAC o SPEC
       `ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D)
               (SOME(xa,ya))`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "sign" (MP_TAC o SPEC
       `ec_map (jf:(((1->num)->A)#((1->num)->A)->bool)->D)
               (SOME(xb,yb))`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "hph" (MATCH_MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* back to om: the points of E(om) over pa and pb *)
  MP_TAC(ISPECL
   [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
    `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`; `M:num`]
   MGGN_TORSION_LIFT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_NUM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `pb:(D#D)option` th) THEN
    MP_TAC(SPEC `pa:(D#D)option` th)) THEN
  SUBGOAL_THEN
   `(pa:(D#D)option) IN
    ec_points (ob,(ka:C->D) ((i2:B->C) a1),ka (i2 a2),ka (i2 a3),
               ka (i2 a4),ka (i2 a6)) /\
    pb IN ec_points (ob,ka (i2 a1),ka (i2 a2),ka (i2 a3),ka (i2 a4),
                     ka (i2 a6))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:(C#C)option` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `P2:(C#C)option` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(P1:(C#C)option) IN group_carrier gro /\ P2 IN group_carrier gro`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN group_carrier gro
        ==> ec_curve (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) P /\
            ec_map (sg:C->C) P IN group_carrier gro /\
            ec_map (ka:C->D) (ec_map sg P) = ec_map (ta:D->D) (ec_map ka P)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:(C#C)option` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ (a ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EC_POINTS_IMP_CURVE THEN ASM_SMT_TAC[IN];
      USE_THEN "hsg" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC EC_MAP_COMPOSE_COMMUTE THEN
      MAP_EVERY EXISTS_TAC
       [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
        `(i2:B->C) a4`; `(i2:B->C) a6`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`P1:(C#C)option`; `P2:(C#C)option`; `sg:C->C`; `eps:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN DISCH_TAC THEN
    USE_THEN "pind" MATCH_MP_TAC THEN
    USE_THEN "hka" (MP_TAC o
      SPECL [`P1:(C#C)option`; `P2:(C#C)option`; `a:int`; `b:int`] o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_HOMOMORPHISM_MUL_ZPOW)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ec_map];
    MATCH_MP_TAC(ISPECL
     [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`] EC_MAP_INJECTIVE) THEN
    USE_THEN "hka" (fun th ->
      ASM_SIMP_TAC[GROUP_ZPOW; MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]);
    MATCH_MP_TAC(ISPECL
     [`om:C ring`; `ob:D ring`; `ka:C->D`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`] EC_MAP_INJECTIVE) THEN
    USE_THEN "hka" (fun th ->
      ASM_SIMP_TAC[GROUP_ZPOW; GROUP_MUL;
                   MATCH_MP GROUP_HOMOMORPHISM_ZPOW th;
                   last(CONJUNCTS(GEN_REWRITE_RULE I
                     [group_homomorphism] th))])]);;

(* ------------------------------------------------------------------------- *)
(* The monodromy at the cusp: a basis P1, P2 of the M-torsion of E(om) and   *)
(* an automorphism of om over kf acting on it as eps (1 1; 0 1).             *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ALGEQUIV_MAP_EQ_SMUL_AND_MAP_EQ_SMUL_ADD_OF_TRANSC_J = prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       field kf /\ ring_homomorphism (k0,kf) i1 /\
       algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       subfield_generated kf
        (ec_jinv (kf,a1,a2,a3,a4,a6) INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> ?P1 P2 sg eps.
             P1 IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             P2 IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             sg IN group_carrier(galois_group (kf,om) i2) /\
             group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                       P1 M = NONE /\
             group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                       P2 M = NONE /\
             (!a b. group_mul (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                      (group_zpow
                        (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P1 a)
                      (group_zpow
                        (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P2 b) =
                    NONE
                    ==> (&M:int) divides a /\ (&M:int) divides b) /\
             (eps = &1 \/ eps = -- &1) /\
             ec_map sg P1 =
             group_zpow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                        P1 eps /\
             ec_map sg P2 =
             group_zpow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
              (group_mul (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                         P1 P2) eps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `M = 1` THENL
   [SUBGOAL_THEN
     `field (om:C ring) /\ ring_homomorphism (kf:B ring,om) i2`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                    field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
      `(i2:B->C) a4`; `(i2:B->C) a6`] EC_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kf:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2)] THEN
    MAP_EVERY EXISTS_TAC
     [`NONE:(C#C)option`; `NONE:(C#C)option`; `I:C->C`; `&1:int`] THEN
    ASM_REWRITE_TAC[INT_DIVIDES_1; ec_map] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN; ec_points];
      REWRITE_TAC[IN; ec_points];
      SMT_TAC[GROUP_ID; GALOIS_GROUP];
      ASM_SMT_TAC[GROUP_POW_ID];
      ASM_SMT_TAC[GROUP_POW_ID];
      ASM_SMT_TAC[GROUP_ZPOW_ID];
      ASM_SMT_TAC[GROUP_ZPOW_ID; GROUP_MUL_LID; GROUP_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `laurent_field (k0:A ring)` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LAURENT_FIELD; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    REWRITE_TAC[algebraic_closure; LEFT_IMP_EXISTS_THM]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`;
    `c:((((1->num)->A)#((1->num)->A)->bool)#num)ring`; `i1:A->B`; `i2:B->C`;
    `j:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)#num`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] MGGN_CUSP_MONODROMY) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_generic_saved_interface;;
type_invention_error := mg_mod_generic_saved_tie;;
