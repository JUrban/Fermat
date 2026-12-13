(* ========================================================================= *)
(* FLT/cbd_rs_arch.ml -- Langlands-Tunnell: the complex places.              *)
(*                                                                           *)
(* For the members of the class spaces of the two K-types (                  *)
(* FLT/cbd_defs.ml) this file proves                                         *)
(*   RS_MEMBER_SPHERICAL: a member of a spherical class space is right       *)
(*     invariant under the unitary groups at infinity;                       *)
(*   RS_TABLE_CASIMIR_EXISTS: a table with a member that is not 0 has        *)
(*     Casimir eigenvalues lam w at all the infinite places;                 *)
(*   RS_MEMBER_CASIMIR: a member is an eigenfunction of the Casimir operator *)
(*     at every complex place, with these eigenvalues;                       *)
(*   RS_MEMBER_CASIMIR_BAR: on a member the antiholomorphic Casimir operator *)
(*     at a complex place agrees with the holomorphic one;                   *)
(*   RS_WHITTAKER_ARCH_PROPORTIONAL: over a field without real places the    *)
(*     Whittaker functions of two members of spherical class spaces with the *)
(*     same Casimir eigenvalues, and central characters that agree on the    *)
(*     ideles with finite part 1, are proportional on GL2 of the infinite    *)
(*     adeles (through fixed elements of the finite adelic group).           *)
(*                                                                           *)
(* How. (1) The member f is f * fa / ac fa for an element fa of the          *)
(* archimedean algebra with ac fa not 0 (GPS_UNIT; for a spherical table a   *)
(* bi-invariant one: RSAB_SPHERICAL_WITNESS, the only lemma that unfolds     *)
(* cbd_table_spherical). (2) The Casimir operator of a convolution f * fa is *)
(* f * (left Casimir of fa): CBDSEL_ARCH_CONV_CASIMIR_COMPLEX and            *)
(* CRK_ARCH_CONV_CASIMIR, for any continuous f; the cut off left Casimir of  *)
(* fa is in the algebra (ANN_ARCH_CASIMIR_CUTOFF).                           *)
(* (3) MAIN NEW LEMMA, CBD_ARCH_CONV_SMOOTH_AT_COMPLEX: the convolution of a *)
(* continuous function on GL2 of the adeles with a test factor is smooth at  *)
(* every complex place, in the eight real coordinates of the complex matrix  *)
(* (the complex twin of CRK_ARCH_CONV_SMOOTH: the left flow derivatives of a *)
(* test factor stay in a class of test factors, by                           *)
(* ARCH_TEST_FACTOR_COMPLEX_PLACE_LINE_CLASS, and one differentiates under   *)
(* the Haar integral). With the invariance under SU(2) this gives            *)
(* RS_MEMBER_CASIMIR_BAR from the statement ARCH_CASIMIR_BAR_COMPLEX_EQ. (4) *)
(* The Whittaker function, translated by an element of the finite adelic     *)
(* group and cut off to GL2 of the adeles, satisfies the same convolution    *)
(* identities as the member (Fubini for the box integral and the convolution *)
(* integral), so it is smooth and an eigenfunction of the Casimir operators. *)
(* GL2 of the infinite adeles is the product of the groups GL2(C) over the   *)
(* places; the slices of the Whittaker function at a place satisfy the five  *)
(* conditions of GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE_PRODUCT: smooth,       *)
(* bounded on diag(t,1/t), t >= 1 (the member is bounded on the slabs of GL2 *)
(* of the adeles: Siegel sets and GPS_DECAY), the unipotent law with kap = 4 *)
(* pi (RS_WHITTAKER_UNIPOTENT, STANDARD_ADELIC_CHARACTER_COMPLEX_EMBEDDING), *)
(* the law under the centre and the unitary group (RS_WHITTAKER_CENTRE,      *)
(* RS_MEMBER_SPHERICAL, RS_WHITTAKER_TRANSLATE), the Casimir equation        *)
(* (CBDSEL_SLICE_CASIMIR).                                                   *)
(*                                                                           *)
(* Statements of other files that the proofs use: GPS_UNIT                   *)
(* (cbd_gps_unit.ml), GPS_DECAY (cbd_gps_class.ml), ANN_ARCH_CASIMIR_CUTOFF  *)
(* (cbd_ann_cutoff.ml), GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE_PRODUCT         *)
(* (cbd_rs_casimir.ml), ARCH_CASIMIR_BAR_COMPLEX_EQ (cbd_split_casimir.ml).  *)
(* General lemmas are taken from other files, loaded by needs lines:         *)
(* FLT/cbd_real_casimir.ml, cbd_ann_selberg.ml, cbd_stf_testfn.ml (with      *)
(* cbd_gps_kernel.ml under it), cbd_rs_whittaker.ml.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 89 of the 94 theorems of this file are kept.  *)


let cbd_rs_arch_saved_tie = !type_invention_error;;
(* The needs lines of the family in their one order.                         *)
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
(* The files with the general lemmas that are used here (see the header):    *)
(* the calculus of archimedean convolutions at a real place and at a complex *)
(* place with the files of the tree under them, the test functions of the    *)
(* trace formula (the elements of the archimedean algebra are test factors), *)
(* and FLT/cbd_rs_whittaker.ml (the Whittaker functions of the               *)
(* members).                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_real_adelic.ml";;
type_invention_error := false;;
needs "FLT/convlevelcore.ml";;
type_invention_error := false;;
needs "FLT/casimirtranslate.ml";;
type_invention_error := false;;
needs "FLT/adeliclevelarch.ml";;
type_invention_error := false;;
needs "FLT/cbd_real_casimir.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_selberg.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
(* GPS_UNIT.                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_gps_unit.ml";;
(* GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE_PRODUCT.                             *)
type_invention_error := false;;
needs "FLT/cbd_rs_casimir.ml";;
(* ARCH_CASIMIR_BAR_COMPLEX_EQ.                                              *)
type_invention_error := false;;
needs "FLT/cbd_split_casimir.ml";;
(* ANN_ARCH_CASIMIR_CUTOFF.                                                  *)
type_invention_error := false;;
needs "FLT/cbd_ann_cutoff.ml";;
(* GPS_DECAY.                                                                *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
type_invention_error := true;;

let cbd_rs_arch_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Abbreviations of two types, for this file only (removed at its end): the  *)
(* adeles and the infinite adeles of k.                                      *)

new_type_abbrev("rsab_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("rsab_ia",`:(A->complex)->complex`);;

(* The free variable of the goal with a given name.                          *)

let rsab_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("rsab_fv: no free variable " ^ name);;

(* A theorem specialized to free variables of the goal, given by their       *)
(* names, passed to a theorem tactic.                                        *)

let RSAB_INST_TAC (names:string list) (th:thm) (ttac:thm_tactic) : tactic =
  fun gl -> ttac (ISPECL (map (rsab_fv gl) names) th) gl;;

(* Witnesses for existential quantifiers by the names of free variables.     *)

let RSAB_EXISTS_TAC (names:string list) : tactic =
  fun gl -> MAP_EVERY (fun n -> EXISTS_TAC (rsab_fv gl n)) names gl;;

(* ========================================================================= *)
(* Members of spherical class spaces are right invariant under the unitary   *)
(* groups at infinity.                                                       *)
(* ========================================================================= *)

(* The identity matrix lies in the general linear group.                     *)

let RSAB_ONE_IN_GL = prove
 (`!r:Q ring.
        ring_matrix_1 r IN group_carrier(general_linear_group r:(Q^N^N)group)`,
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)); GROUP_ID]);;

(* The components of the identity of GL2 of the infinite adeles are row      *)
(* isometries.                                                               *)

let RSAB_ROW_ISOMETRY_ONE = prove
 (`!(k:A ring) e.
        e IN complex_embeddings k
        ==> complex_row_isometry
             ((lambda i j.
                 ((ring_matrix_1 (infinite_adele_ring k):rsab_ia^2^2)$i$j) e)
              :complex^2^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((lambda i j.
        ((ring_matrix_1 (infinite_adele_ring (k:A ring)):rsab_ia^2^2)$i$j)
        (e:A->complex)):complex^2^2) =
    ring_matrix_1 complex_ring`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; RING_MATRIX_1_COMPONENT] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION; COMPLEX_RING_CLAUSES];
    REWRITE_TAC[COMPLEX_ROW_ISOMETRY_1]]);;

(* THE ONE LEMMA on the definition cbd_table_spherical (an accepted factor): *)
(* a spherical table has an element of the archimedean algebra that is       *)
(* bi-invariant under the row isometries at every complex embedding and on   *)
(* which the functional of the table is not 0.                               *)

let RSAB_SPHERICAL_WITNESS = prove
 (`!(k:A ring) chis ev chi ac.
        cbd_table_spherical k chis (ev,chi,ac)
        ==> ?fa. fa IN cbd_arch_algebra k (cbd_ktypes k) /\
                 arch_bi_invariant k fa /\ ~(ac fa = Cx(&0))`,
  REWRITE_TAC[cbd_table_spherical; cbd_arch_accepted; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* What the definition of a class space says of a member at infinity: the    *)
(* K-type and the action of the archimedean algebra.                         *)

let RSAB_CLASS_ALGEBRA = prove
 (`!(k:A ring) s0 xc U s chis ev chi ac (f:rsab_ad^2^2->complex).
        f IN cbd_class_space k s0 xc U s chis (ev,chi,ac)
        ==> (!w. w IN infinite_places k
                 ==> has_arch_character_at0 k w (chi w) f) /\
            (!fa. fa IN cbd_arch_algebra k chis
                  ==> cbd_arch_conv k fa f = (\gx. ac fa * f gx))`,
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* The convolution with a factor that is left invariant under the row        *)
(* isometries is right invariant under them (left invariance of the Haar     *)
(* measure of GL2 of the infinite adeles).                                   *)

let RSAB_ARCH_CONV_ROW_ISOMETRY = prove
 (`!(k:A ring) (fa:rsab_ia^2^2->complex) (f:rsab_ad^2^2->complex) gx y.
        number_field k /\ arch_bi_invariant k fa /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        (!e. e IN complex_embeddings k
             ==> complex_row_isometry ((lambda i j. (y$i$j) e):complex^2^2))
        ==> cbd_arch_conv k fa f
              (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k y)) =
            cbd_arch_conv k fa f gx`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2_CARRIER) THEN
  SUBGOAL_THEN
   `left_invariant_measure
     (general_linear_group(infinite_adele_ring (k:A ring)):
        (rsab_ia^2^2)group) (arch_haar_gl2 k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CR_ARCH_HAAR_GL2) THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring (k:A ring)) gx
      (arch_gl_embedding k (y:rsab_ia^2^2)) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_IN THEN
    ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[cbd_arch_conv] THEN
  MP_TAC(ISPECL
   [`general_linear_group(infinite_adele_ring (k:A ring)):
       (rsab_ia^2^2)group`;
    `arch_haar_gl2 (k:A ring)`; `y:rsab_ia^2^2`;
    `\z:rsab_ia^2^2.
        (f:rsab_ad^2^2->complex)
        (ring_matrix_mul (adele_ring (k:A ring)) gx
          (arch_gl_embedding k z)) *
        (fa:rsab_ia^2^2->complex) z`] GRP_LINV_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:rsab_ia^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN ASM_SIMP_TAC[CBDSEL_EMBED_MUL] THEN
    MATCH_MP_TAC CBDSEL_GL_MUL_ASSOC THEN ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL];
    CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [arch_bi_invariant]) THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`z:rsab_ia^2^2`; `y:rsab_ia^2^2`;
      `ring_matrix_1 (infinite_adele_ring (k:A ring)):rsab_ia^2^2`]) THEN
    ASM_SIMP_TAC[RSAB_ROW_ISOMETRY_ONE; RSAB_ONE_IN_GL;
                 RING_MATRIX_MUL_RID; RING_MATRIX_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* RS_MEMBER_SPHERICAL.                                                      *)
(* ------------------------------------------------------------------------- *)

let RS_MEMBER_SPHERICAL = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f (gx:rsab_ad^2^2) y.
   number_field k /\ real_infinite_places k = {} /\
   is_slab_fundamental_domain k alpha beta s0 /\ hecke_character k xc /\
   cbd_level k s U /\ cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac)
   /\ f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac) /\ gx
   IN group_carrier(general_linear_group(adele_ring k)) /\ y IN
   group_carrier(general_linear_group(infinite_adele_ring k)) /\ (!e. e IN
   complex_embeddings k ==> complex_row_isometry ((lambda i j. (y$i$j)
   e):complex^2^2)) ==> f((ring_matrix_mul (adele_ring k) (gx)
   (arch_gl_embedding k y))) = f gx`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RSAB_SPHERICAL_WITNESS) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:rsab_ia^2^2->complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `fa:rsab_ia^2^2->complex` o CONJUNCT2 o
    MATCH_MP RSAB_CLASS_ALGEBRA) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `gx:rsab_ad^2^2` th) THEN
    MP_TAC(SPEC
     `ring_matrix_mul (adele_ring (k:A ring)) (gx:rsab_ad^2^2)
        (arch_gl_embedding k (y:rsab_ia^2^2))` th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fa:rsab_ia^2^2->complex`; `f:rsab_ad^2^2->complex`;
    `gx:rsab_ad^2^2`; `y:rsab_ia^2^2`] RSAB_ARCH_CONV_ROW_ISOMETRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~((ac:(rsab_ia^2^2->complex)->complex) fa = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* The Casimir eigenvalues of a table: a continuous function on which the    *)
(* archimedean algebra acts through a functional acf satisfies               *)
(*   acf fa * (Casimir at w of v) = acf(cut off left Casimir of fa) * v.     *)
(* ========================================================================= *)

(* The elements of the archimedean algebra are test factors: the theorem of  *)
(* FLT/cbd_stf_testfn.ml, under a name of this file.                         *)

let RSAB_ALGEBRA_TEST_FACTOR = prove
 (`!(k:A ring) chis fa.
        number_field k /\ fa IN cbd_arch_algebra k chis
        ==> is_arch_test_factor k fa`,
  MATCH_ACCEPT_TAC STF_ARCH_ALGEBRA_TEST_FACTOR);;

(* The Casimir operator at a real place is homogeneous (a copy of the lemma  *)
(* ARCH_CASIMIR_REAL_CMUL of FLT/cbd_end_real.ml, which is not loaded        *)
(* here; the complex twin is ARCH_CASIMIR_COMPLEX_CMUL).                     *)

let RSAB_ARCH_CASIMIR_REAL_CMUL = prove
 (`!(k:A ring) w (u:rsab_ad^2^2->complex) c.
        arch_casimir_real k w (\z. c * u z) =
        (\z. c * arch_casimir_real k w u z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_casimir_real] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ARCH_DERIV_AT_CMUL] THEN
  REWRITE_TAC[FUN_EQ_THM; ETA_AX] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING);;

(* The bridge at a complex place (after CBDSEL_BRIDGE_CASIMIR).              *)

let RSAB_BRIDGE_COMPLEX = prove
 (`!(k:A ring) w acf (v:rsab_ad^2^2->complex) fa.
        number_field k /\ w IN infinite_places k /\
        ~(w IN real_infinite_places k) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
              ==> cbd_arch_conv k fa v = (\gx. acf fa * v gx)) /\
        fa IN cbd_arch_algebra k (cbd_ktypes k)
        ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                 ==> acf fa * arch_casimir_complex k w v gx =
                     acf (\x. if x IN group_carrier
                                      (general_linear_group
                                        (infinite_adele_ring k))
                             then arch_left_casimir k w fa x else Cx(&0)) *
                     v gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fa:rsab_ia^2^2->complex`; `v:rsab_ad^2^2->complex`;
    `w:A->real`] CBDSEL_ARCH_CONV_CASIMIR_COMPLEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSAB_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `gx:rsab_ad^2^2`)] THEN
  ASM_SIMP_TAC[ARCH_CASIMIR_COMPLEX_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `cbd_arch_conv (k:A ring)
     (\x. if x IN group_carrier
                   (general_linear_group(infinite_adele_ring k))
          then arch_left_casimir k w fa x else Cx(&0))
     (v:rsab_ad^2^2->complex) gx` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CRK_ARCH_CONV_EQ_ON THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `fa:rsab_ia^2^2->complex`]
     ANN_ARCH_CASIMIR_CUTOFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[]]);;

(* The bridge at a real place (CRK_ARCH_CONV_CASIMIR).                       *)

let RSAB_BRIDGE_REAL = prove
 (`!(k:A ring) w acf (v:rsab_ad^2^2->complex) fa.
        number_field k /\ w IN real_infinite_places k /\
        w IN infinite_places k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
              ==> cbd_arch_conv k fa v = (\gx. acf fa * v gx)) /\
        fa IN cbd_arch_algebra k (cbd_ktypes k)
        ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                 ==> acf fa * arch_casimir_real k w v gx =
                     acf (\x. if x IN group_carrier
                                      (general_linear_group
                                        (infinite_adele_ring k))
                             then arch_left_casimir k w fa x else Cx(&0)) *
                     v gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fa:rsab_ia^2^2->complex`; `v:rsab_ad^2^2->complex`;
    `w:A->real`] CRK_ARCH_CONV_CASIMIR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RSAB_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `gx:rsab_ad^2^2` o CONJUNCT2)] THEN
  ASM_SIMP_TAC[RSAB_ARCH_CASIMIR_REAL_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `cbd_arch_conv (k:A ring)
     (\x. if x IN group_carrier
                   (general_linear_group(infinite_adele_ring k))
          then arch_left_casimir k w fa x else Cx(&0))
     (v:rsab_ad^2^2->complex) gx` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CRK_ARCH_CONV_EQ_ON THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `fa:rsab_ia^2^2->complex`]
     ANN_ARCH_CASIMIR_CUTOFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[]]);;

(* A continuous function on which the algebra acts through acf, with one     *)
(* factor fa0 on which acf is not 0, is an eigenfunction of the Casimir      *)
(* operator at every complex place.                                          *)

let RSAB_CASIMIR_EIGEN = prove
 (`!(k:A ring) w acf (v:rsab_ad^2^2->complex) fa0 lam.
        number_field k /\ w IN infinite_places k /\
        ~(w IN real_infinite_places k) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
              ==> cbd_arch_conv k fa v = (\gx. acf fa * v gx)) /\
        fa0 IN cbd_arch_algebra k (cbd_ktypes k) /\ ~(acf fa0 = Cx(&0)) /\
        acf (\x. if x IN group_carrier
                         (general_linear_group(infinite_adele_ring k))
                then arch_left_casimir k w fa0 x else Cx(&0)) =
        lam * acf fa0
        ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k))
                 ==> arch_casimir_complex k w v gx = lam * v gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `acf:(rsab_ia^2^2->complex)->complex`; `v:rsab_ad^2^2->complex`;
    `fa0:rsab_ia^2^2->complex`] RSAB_BRIDGE_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `gx:rsab_ad^2^2`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~((acf:(rsab_ia^2^2->complex)->complex) fa0 = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* A member that is not 0 has a point of GL2 of the adeles where it is not   *)
(* 0.                                                                        *)

let RSAB_MEMBER_NONZERO_POINT = prove
 (`!(k:A ring) s0 xc U s chis ev chi ac (f:rsab_ad^2^2->complex).
        f IN cbd_class_space k s0 xc U s chis (ev,chi,ac) /\
        ~(f = (\gx. Cx(&0)))
        ==> ?g1. g1 IN group_carrier(general_linear_group(adele_ring k)) /\
                 ~(f g1 = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) MP_TAC) THEN
  REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* RS_TABLE_CASIMIR_EXISTS.                                                  *)
(* ------------------------------------------------------------------------- *)

let RS_TABLE_CASIMIR_EXISTS = prove
 (`!(k:A ring) alpha beta s0 xc md U s ev chi ac f. number_field k /\
   is_slab_fundamental_domain k alpha beta s0 /\ hecke_character k xc /\
   has_modulus k xc md /\ cbd_level k s U /\ chi IN (cbd_ktypes k) /\ f IN
   cbd_class_space k s0 xc U s (cbd_ktypes k) (ev,chi,ac) /\ ~(f = (\gx.
   Cx(&0))) ==> ?lam. (!w fa. w IN infinite_places k /\ fa IN
   cbd_arch_algebra k (cbd_ktypes k) ==> ac(\x. if x IN
   group_carrier(general_linear_group(infinite_adele_ring k)) then
   arch_left_casimir k w fa x else Cx(&0)) = lam w * ac fa)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RSAB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "U"; "s"; "ev"; "chi"; "ac";
    "f"] GPS_UNIT MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa0:rsab_ia^2^2->complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:rsab_ad^2^2->bool`; `xc:rsab_ad->complex`;
    `U:rsab_ad^2^2->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
    `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
    `chi:(A->real)->complex^2^2->complex`;
    `ac:(rsab_ia^2^2->complex)->complex`; `f:rsab_ad^2^2->complex`]
   RSAB_MEMBER_NONZERO_POINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:rsab_ad^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\w:A->real.
      (ac:(rsab_ia^2^2->complex)->complex)
        (\x. if x IN group_carrier
                      (general_linear_group(infinite_adele_ring (k:A ring)))
             then arch_left_casimir k w fa0 x else Cx(&0)) / ac fa0` THEN
  MAP_EVERY X_GEN_TAC [`w:A->real`; `fa:rsab_ia^2^2->complex`] THEN
  STRIP_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(w:A->real) IN real_infinite_places k` THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `ac:(rsab_ia^2^2->complex)->complex`;
      `f:rsab_ad^2^2->complex`; `fa0:rsab_ia^2^2->complex`]
     RSAB_BRIDGE_REAL) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `ac:(rsab_ia^2^2->complex)->complex`;
      `f:rsab_ad^2^2->complex`; `fa:rsab_ia^2^2->complex`]
     RSAB_BRIDGE_REAL) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `ac:(rsab_ia^2^2->complex)->complex`;
      `f:rsab_ad^2^2->complex`; `fa0:rsab_ia^2^2->complex`]
     RSAB_BRIDGE_COMPLEX) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->real`; `ac:(rsab_ia^2^2->complex)->complex`;
      `f:rsab_ad^2^2->complex`; `fa:rsab_ia^2^2->complex`]
     RSAB_BRIDGE_COMPLEX) THEN
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(MP_TAC o SPEC `g1:rsab_ad^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `g1:rsab_ad^2^2`) THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN
  UNDISCH_TAC `~((f:rsab_ad^2^2->complex) g1 = Cx(&0))` THEN
  UNDISCH_TAC `~((ac:(rsab_ia^2^2->complex)->complex) fa0 = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* PART 3. Archimedean convolutions at a complex place are smooth in the     *)
(* eight real coordinates of the complex matrix at the place.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Abbreviations for the long terms of this part (no new constants): in a    *)
(* quotation passed to rsab_tm the free variables below stand for closed     *)
(* terms, which are substituted and beta reduced. The first five are those   *)
(* of FLT/cbd_ann_selberg.ml (the same terms, so that its lemmas apply       *)
(* as they are):                                                             *)
(*   mat8 x          the complex 2 x 2 matrix with the real coordinates x;   *)
(*   crd8 c          the real coordinates of the complex matrix c;           *)
(*   dirm k w x      the direction at w of mat8 x;                           *)
(*   lin k y u t     the point y + t u of the line through y;                *)
(*   chart8 k w y x  the affine chart at y in the eight directions at w;     *)
(* and four more:                                                            *)
(*   gl8             the coordinates x with mat8 x invertible;               *)
(*   e8              the coordinates of the identity matrix;                 *)
(*   cmp k w y       the complex matrix of the entries of y at the           *)
(*                   embedding of w;                                         *)
(*   lm8 x h         the coordinates of (mat8 x)^-1 * mat8 h.                *)
(* ------------------------------------------------------------------------- *)

let rsab_macros =
 [`mat8:real^8->complex^2^2`,
  `\x:real^8. (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                         (complex(x$5,x$6)) (complex(x$7,x$8)):complex^2^2)`;
  `crd8:complex^2^2->real^8`,
  `\c:complex^2^2.
      (vector[Re(c$1$1); Im(c$1$1); Re(c$1$2); Im(c$1$2);
              Re(c$2$1); Im(c$2$1); Re(c$2$2); Im(c$2$2)]:real^8)`;
  `dirm:(A)ring->(A->real)->real^8->((A->complex)->complex)^2^2`,
  `\(k:A ring) (w:A->real) (x:real^8).
      ((lambda i j. RESTRICTION (complex_embeddings k)
          (\e. if e = infinite_place_embedding k w
               then (ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                               (complex(x$5,x$6)) (complex(x$7,x$8))
                     :complex^2^2)$i$j
               else if e = RESTRICTION (ring_carrier k)
                             (cnj o infinite_place_embedding k w)
               then cnj((ring_mat2 (complex(x$1,x$2)) (complex(x$3,x$4))
                                   (complex(x$5,x$6)) (complex(x$7,x$8))
                         :complex^2^2)$i$j)
               else Cx(&0)))
       :((A->complex)->complex)^2^2)`;
  `lin:(A)ring->((A->complex)->complex)^2^2->((A->complex)->complex)^2^2
       ->real->((A->complex)->complex)^2^2`,
  `\(k:A ring) (y:((A->complex)->complex)^2^2)
    (u:((A->complex)->complex)^2^2) (t:real).
      ((lambda i j. RESTRICTION (complex_embeddings k)
          (\e. (y$i$j) e + Cx t * (u$i$j) e))
       :((A->complex)->complex)^2^2)`];;

let rsab_tm0 tm =
  let tm' = vsubst (map (fun (v,t) -> (t,v)) rsab_macros) tm in
  rand(concl(REDEPTH_CONV BETA_CONV tm'));;

let rsab_macros =
  rsab_macros @
  [`chart8:(A)ring->(A->real)->((A->complex)->complex)^2^2->real^8
           ->((A->complex)->complex)^2^2`,
   rsab_tm0
    `\(k:A ring) (w:A->real) (y:((A->complex)->complex)^2^2) (x:real^8).
        ((lambda i j. RESTRICTION (complex_embeddings k)
            (\e. (y$i$j) e +
                 vsum (1..dimindex(:8))
                      (\n. Cx(x$n) *
                           ((dirm k w (basis n:real^8)
                             :((A->complex)->complex)^2^2)$i$j) e)))
         :((A->complex)->complex)^2^2)`];;

let rsab_macros =
  rsab_macros @
  [`gl8:real^8->bool`,
   rsab_tm0
    `{x:real^8 | ~(ring_matrix_det complex_ring
                    ((mat8:real^8->complex^2^2) x) = Cx(&0))}`;
   `e8:real^8`,
   `vector[&1; &0; &0; &0; &0; &0; &1; &0]:real^8`;
   `cmp:(A)ring->(A->real)->((A->complex)->complex)^2^2->complex^2^2`,
   `\(k:A ring) (w:A->real) (y:((A->complex)->complex)^2^2).
       (ring_mat2 ((y$1$1) (infinite_place_embedding k w))
                  ((y$1$2) (infinite_place_embedding k w))
                  ((y$2$1) (infinite_place_embedding k w))
                  ((y$2$2) (infinite_place_embedding k w)):complex^2^2)`;
   `lm8:real^8->real^8->real^8`,
   rsab_tm0
    `\(x:real^8) (h:real^8).
       (crd8:complex^2^2->real^8)
        (ring_matrix_mul complex_ring
          (ring_matrix_inv complex_ring ((mat8:real^8->complex^2^2) x))
          ((mat8:real^8->complex^2^2) h))`];;

let rsab_tm tm =
  let tm' = vsubst (map (fun (v,t) -> (t,v)) rsab_macros) tm in
  let tm'' = rand(concl(REDEPTH_CONV BETA_CONV tm')) in
  let names = map (fst o dest_var o fst) rsab_macros in
  if exists (fun v -> mem (fst(dest_var v)) names) (frees tm'')
  then failwith "rsab_tm: an abbreviation is left (wrong type?)"
  else tm'';;

(* In the quotations of this file the abbreviations have their types         *)
(* without annotations (put back at the end of the file).                    *)

let rsab_saved_implicit_types = !the_implicit_types;;
the_implicit_types :=
  map (dest_var o fst) rsab_macros @ !the_implicit_types;;

(* ------------------------------------------------------------------------- *)
(* The coordinates real^8 of the complex 2 x 2 matrices.                     *)
(* ------------------------------------------------------------------------- *)

let RSAB_MAT8_CRD8 = prove
 (rsab_tm `!c:complex^2^2. mat8(crd8 c) = c`,
  GEN_TAC THEN REWRITE_TAC[VECTOR_8_LOCAL; COMPLEX; GSYM RING_MAT2_EXPAND]);;

let RSAB_MAT8_E8 = prove
 (rsab_tm
  `mat8 e8 = ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)) /\ e8 IN gl8`,
  REWRITE_TAC[IN_ELIM_THM; VECTOR_8_LOCAL; GSYM CX_DEF;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
              CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let RSAB_GL8_OPEN = prove
 (rsab_tm `open gl8`,
  REWRITE_TAC[IS_OPEN_SET_OF_DET_NE_ZERO_COMPLEX]);;

(* The inverse of the identity and the product of the inverse of a matrix    *)
(* with the matrix.                                                          *)

let RSAB_CINV_ONE = prove
 (`ring_matrix_inv complex_ring
     (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) =
   ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`,
  REWRITE_TAC[COMPLEX_RING_MATRIX_INV_MAT2; RING_MAT2_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
              COMPLEX_INV_1; COMPLEX_NEG_0; COMPLEX_MUL_RZERO]);;

let RSAB_CINV_MUL = prove
 (`!c:complex^2^2.
        ~(ring_matrix_det complex_ring c = Cx(&0))
        ==> ring_matrix_mul complex_ring (ring_matrix_inv complex_ring c) c =
            ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)) /\
            ring_matrix_mul complex_ring c (ring_matrix_inv complex_ring c) =
            ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1)) /\
            ~(ring_matrix_det complex_ring (ring_matrix_inv complex_ring c) =
              Cx(&0))`,
  GEN_TAC THEN SUBST1_TAC(ISPEC `c:complex^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_INV_MAT2; COMPLEX_RING_MATRIX_MUL_MAT2;
              COMPLEX_RING_MATRIX_DET_MAT2; RING_MAT2_EQ] THEN
  CONV_TAC COMPLEX_FIELD);;

(* Left multiplication by a fixed matrix is linear in the coordinates.       *)

let RSAB_CRD8_LMUL_LINEAR = prove
 (rsab_tm
  `!c:complex^2^2.
        linear (\h:real^8. crd8(ring_matrix_mul complex_ring c (mat8 h)))`,
  GEN_TAC THEN
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
              VECTOR_8_LOCAL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              CR_CONV_MATRIX_MUL_ENTRIES; RING_MAT2_COMPONENT] THEN
  REWRITE_TAC[RE_ADD; IM_ADD; complex_mul; RE; IM] THEN
  REPEAT STRIP_TAC THEN CONV_TAC REAL_RING);;

(* The map h |-> (mat8 x)^-1 * mat8 h is linear, and it maps x to e8.        *)

let RSAB_LM8_LINEAR = prove
 (rsab_tm `!x:real^8. linear (\h:real^8. lm8 x h)`,
  GEN_TAC THEN
  MP_TAC(SPEC
   (rsab_tm `ring_matrix_inv complex_ring (mat8 (x:real^8))`)
   RSAB_CRD8_LMUL_LINEAR) THEN
  REWRITE_TAC[]);;

let RSAB_LM8_SELF = prove
 (rsab_tm `!x:real^8. x IN gl8 ==> lm8 x x = e8`,
  GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[CONJUNCT1(MATCH_MP RSAB_CINV_MUL th)]) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
              RING_MAT2_COMPONENT; RE_CX; IM_CX]);;

(* A derivative with other expressions for the function and the derivative.  *)

let RSAB_HD_TRANSFORM = prove
 (`!(f:real^M->real^N) f' fg fg' x.
        (f has_derivative f') (at x) /\
        (!y. f y = fg y) /\ (!h. f' h = fg' h)
        ==> (fg has_derivative fg') (at x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM FUN_EQ_THM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
  ASM_REWRITE_TAC[]);;

(* The real and imaginary parts of a differentiable complex function.        *)

let RSAB_HD_RE_IM = prove
 (`!(f:real^N->complex) f' x.
        (f has_derivative f') (at x)
        ==> ((\y. lift(Re(f y))) has_derivative (\h. lift(Re(f' h)))) (at x) /\
            ((\y. lift(Im(f y))) has_derivative (\h. lift(Im(f' h)))) (at x)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; GSYM RE_DEF; GSYM IM_DEF] THEN
  SIMP_TAC[]);;

(* The quotient of a linear form in the four entries by the determinant, at  *)
(* the identity matrix (the complex twin of                                  *)
(* HAS_DERIVATIVE_LINEAR_DIV_DET2_AT_ID).                                    *)

let RSAB_HAS_DERIVATIVE_LINEAR_DIV_DET_AT_E8 = prove
 (rsab_tm
  `!c1 c2 c3 c4:complex.
     ((\x:real^8.
         inv(complex(x$1,x$2) * complex(x$7,x$8) -
             complex(x$3,x$4) * complex(x$5,x$6)) *
         (c1 * complex(x$1,x$2) + c2 * complex(x$3,x$4) +
          c3 * complex(x$5,x$6) + c4 * complex(x$7,x$8)))
      has_derivative
      (\v:real^8.
         (c1 * complex(v$1,v$2) + c2 * complex(v$3,v$4) +
          c3 * complex(v$5,v$6) + c4 * complex(v$7,v$8)) -
         (c1 + c4) * (complex(v$1,v$2) + complex(v$7,v$8))))
     (at e8)`,
  let ev = [VECTOR_8_LOCAL; GSYM CX_DEF; COMPLEX_MUL_LID; COMPLEX_MUL_RID;
            COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID;
            COMPLEX_ADD_RID; COMPLEX_SUB_RZERO; COMPLEX_INV_1;
            COMPLEX_POW_ONE] in
  let e8 = rsab_tm `e8:real^8` in
  let fn i j =
    vsubst [mk_small_numeral i,`i:num`; mk_small_numeral j,`j:num`]
     `\x:real^8. complex(x$i,x$j)` in
  (* from a derivative th to the goal: equal functions, equal derivatives *)
  let FIN_TAC : thm_tactic = fun th ->
    MATCH_MP_TAC RSAB_HD_TRANSFORM THEN
    EXISTS_TAC (rand(rator(rator(concl th)))) THEN
    EXISTS_TAC (rand(rator(concl th))) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] THEN
    REWRITE_TAC ev THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING in
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!i j (a:real^8).
        ((\x:real^8. complex(x$i,x$j)) has_derivative
         (\x:real^8. complex(x$i,x$j))) (at a)`
  (LABEL_TAC "hd") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    SIMP_TAC[linear; COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE; IM;
             VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT];
    ALL_TAC] THEN
  (* the determinant *)
  SUBGOAL_THEN
   (rsab_tm
    `((\x:real^8. complex(x$1,x$2) * complex(x$7,x$8) -
                  complex(x$3,x$4) * complex(x$5,x$6))
      has_derivative
      (\v:real^8. complex(v$1,v$2) + complex(v$7,v$8))) (at e8)`)
  (LABEL_TAC "det") THENL
   [MP_TAC(ISPECL
     [`( * ):complex->complex->complex`; fn 3 4; fn 5 6; fn 3 4; fn 5 6; e8]
     HAS_DERIVATIVE_BILINEAR_AT) THEN
    MP_TAC(ISPECL
     [`( * ):complex->complex->complex`; fn 1 2; fn 7 8; fn 1 2; fn 7 8; e8]
     HAS_DERIVATIVE_BILINEAR_AT) THEN
    USE_THEN "hd" (fun th -> REWRITE_TAC[th; BILINEAR_COMPLEX_MUL]) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_DERIVATIVE_SUB) THEN
    REWRITE_TAC ev THEN DISCH_THEN FIN_TAC;
    ALL_TAC] THEN
  (* its inverse *)
  SUBGOAL_THEN
   (rsab_tm
    `((\x:real^8. inv(complex(x$1,x$2) * complex(x$7,x$8) -
                      complex(x$3,x$4) * complex(x$5,x$6)))
      has_derivative
      (\v:real^8. --(complex(v$1,v$2) + complex(v$7,v$8)))) (at e8)`)
  (LABEL_TAC "inv") THENL
   [MP_TAC(ISPECL
     [`\x:real^8. complex(x$1,x$2) * complex(x$7,x$8) -
                  complex(x$3,x$4) * complex(x$5,x$6)`;
      `inv:complex->complex`;
      `\v:real^8. complex(v$1,v$2) + complex(v$7,v$8)`;
      `\h:complex. --Cx(&1) * h`; e8] DIFF_CHAIN_AT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "det" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC ev THEN REWRITE_TAC[GSYM has_complex_derivative] THEN
      MP_TAC(SPEC `Cx(&1)` HAS_COMPLEX_DERIVATIVE_INV_BASIC) THEN
      REWRITE_TAC[CX_INJ; COMPLEX_POW_ONE; COMPLEX_INV_1] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
      REWRITE_TAC[o_DEF]] THEN
    DISCH_THEN FIN_TAC;
    ALL_TAC] THEN
  (* the linear form *)
  SUBGOAL_THEN
   (rsab_tm
    `((\x:real^8. (c1:complex) * complex(x$1,x$2) + c2 * complex(x$3,x$4) +
                  c3 * complex(x$5,x$6) + c4 * complex(x$7,x$8))
      has_derivative
      (\v:real^8. (c1:complex) * complex(v$1,v$2) + c2 * complex(v$3,v$4) +
                  c3 * complex(v$5,v$6) + c4 * complex(v$7,v$8))) (at e8)`)
  (LABEL_TAC "lf") THENL
   [REPEAT(MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC HAS_DERIVATIVE_COMPLEX_LMUL_AT THEN
    USE_THEN "hd" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the product *)
  MP_TAC(ISPECL
   [`( * ):complex->complex->complex`;
    `\x:real^8. inv(complex(x$1,x$2) * complex(x$7,x$8) -
                    complex(x$3,x$4) * complex(x$5,x$6))`;
    `\x:real^8. (c1:complex) * complex(x$1,x$2) + c2 * complex(x$3,x$4) +
                c3 * complex(x$5,x$6) + c4 * complex(x$7,x$8)`;
    `\v:real^8. --(complex(v$1,v$2) + complex(v$7,v$8))`;
    `\v:real^8. (c1:complex) * complex(v$1,v$2) + c2 * complex(v$3,v$4) +
                c3 * complex(v$5,v$6) + c4 * complex(v$7,v$8)`; e8]
   HAS_DERIVATIVE_BILINEAR_AT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN CONJ_TAC THENL
     [USE_THEN "inv" ACCEPT_TAC; USE_THEN "lf" ACCEPT_TAC];
    DISCH_THEN FIN_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The inverse matrix in the coordinates: the derivative at the identity of  *)
(* x |-> (mat8 x)^-1 * p is v |-> --(mat8 v * p), and the coordinates of     *)
(* (mat8 x)^-1 * p are smooth where mat8 x is invertible.                    *)
(* ------------------------------------------------------------------------- *)

let RSAB_HAS_DERIVATIVE_MAT8_INV_MUL_AT_E8 = prove
 (rsab_tm
  `!p:complex^2^2.
     ((\x:real^8.
         crd8(ring_matrix_mul complex_ring
               (ring_matrix_inv complex_ring (mat8 x)) p))
      has_derivative
      (\v:real^8. --crd8(ring_matrix_mul complex_ring (mat8 v) p)))
     (at e8)`,
  let tac c1 c2 c3 c4 sel : tactic =
    MP_TAC(sel(MATCH_MP RSAB_HD_RE_IM
      (SPECL [c1; c2; c3; c4] RSAB_HAS_DERIVATIVE_LINEAR_DIV_DET_AT_E8))) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC RSAB_HD_TRANSFORM THEN
      EXISTS_TAC (rand(rator(rator(concl th)))) THEN
      EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
    REWRITE_TAC[LIFT_EQ; GSYM RE_NEG; GSYM IM_NEG] THEN
    CONJ_TAC THEN GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING in
  let p11 = `(p:complex^2^2)$1$1` and p12 = `(p:complex^2^2)$1$2`
  and p21 = `(p:complex^2^2)$2$1` and p22 = `(p:complex^2^2)$2$2`
  and z = `Cx(&0)` in
  let ng t = mk_comb(`(--):complex->complex`,t) in
  GEN_TAC THEN ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
  REWRITE_TAC[DIMINDEX_8_LOCAL; FORALL_8_LOCAL; VECTOR_8_LOCAL;
              VECTOR_NEG_COMPONENT; COMPLEX_RING_MATRIX_INV_MAT2;
              CR_CONV_MATRIX_MUL_ENTRIES; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THENL
   [tac z (ng p21) z p11 CONJUNCT1; tac z (ng p21) z p11 CONJUNCT2;
    tac z (ng p22) z p12 CONJUNCT1; tac z (ng p22) z p12 CONJUNCT2;
    tac p21 z (ng p11) z CONJUNCT1; tac p21 z (ng p11) z CONJUNCT2;
    tac p22 z (ng p12) z CONJUNCT1; tac p22 z (ng p12) z CONJUNCT2]);;

(* The square of the norm of a nonzero complex number, and the parts of      *)
(* a quotient.                                                               *)

let RSAB_COMPLEX_NORMSQ_POS = prove
 (`!z. ~(z = Cx(&0)) ==> &0 < Re z pow 2 + Im z pow 2`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX; DE_MORGAN_THM] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < a /\ &0 <= b ==> &0 < a + b`);
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> &0 < a + b`)] THEN
  ASM_REWRITE_TAC[REAL_LT_POW_2; REAL_LE_POW_2]);;

let RSAB_RE_IM_INV_MUL = prove
 (`!z n. ~(z = Cx(&0))
         ==> Re(inv z * n) =
             (Re n * Re z + Im n * Im z) * inv(Re z pow 2 + Im z pow 2) /\
             Im(inv z * n) =
             (Im n * Re z - Re n * Im z) * inv(Re z pow 2 + Im z pow 2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP RSAB_COMPLEX_NORMSQ_POS) THEN
  REWRITE_TAC[complex_inv; complex_mul; RE; IM] THEN
  CONV_TAC REAL_FIELD);;

(* The real and the imaginary part of the quotient of a linear form in the   *)
(* four entries by the determinant are smooth where the determinant is not   *)
(* 0 (the complex twin of SMOOTH_ON_LINEAR_DIV_DET2).                        *)

let RSAB_SMOOTH_ON_LINEAR_DIV_DET = prove
 (rsab_tm
  `!c1 c2 c3 c4:complex.
     smooth_on gl8
      (\x:real^8.
         lift(Re(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                     complex(x$3,x$4) * complex(x$5,x$6)) *
                 (c1 * complex(x$1,x$2) + c2 * complex(x$3,x$4) +
                  c3 * complex(x$5,x$6) + c4 * complex(x$7,x$8))))) /\
     smooth_on gl8
      (\x:real^8.
         lift(Im(inv(complex(x$1,x$2) * complex(x$7,x$8) -
                     complex(x$3,x$4) * complex(x$5,x$6)) *
                 (c1 * complex(x$1,x$2) + c2 * complex(x$3,x$4) +
                  c3 * complex(x$5,x$6) + c4 * complex(x$7,x$8)))))`,
  let ex = [RE_ADD; IM_ADD; RE_SUB; IM_SUB; complex_mul; RE; IM] in
  let dt = `complex((x:real^8)$1,x$2) * complex(x$7,x$8) -
            complex(x$3,x$4) * complex(x$5,x$6)`
  and lf = `(c1:complex) * complex((x:real^8)$1,x$2) +
            c2 * complex(x$3,x$4) +
            c3 * complex(x$5,x$6) + c4 * complex(x$7,x$8)` in
  let mk tm =
    mk_abs(`x:real^8`,vsubst [dt,`dt:complex`; lf,`lf:complex`] tm) in
  let fre = mk
   `lift((Re(lf:complex) * Re(dt:complex) + Im lf * Im dt) *
         exp(-- &1 * log(Re dt pow 2 + Im dt pow 2)))`
  and fim = mk
   `lift((Im(lf:complex) * Re(dt:complex) - Re lf * Im dt) *
         exp(-- &1 * log(Re dt pow 2 + Im dt pow 2)))`
  and fq = mk `-- &1 * log(Re(dt:complex) pow 2 + Im dt pow 2)` in
  let gl8 = rsab_tm `gl8:real^8->bool` in
  REPEAT GEN_TAC THEN
  ASSUME_TAC RSAB_GL8_OPEN THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_ON_TRANSFORM THENL
   [EXISTS_TAC fre; EXISTS_TAC fim] THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `x:real^8` THEN
     REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_MATRIX_DET_MAT2] THEN
     DISCH_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
     FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSAB_COMPLEX_NORMSQ_POS) THEN
     FIRST_X_ASSUM(fun th ->
       if is_neg(concl th)
       then REWRITE_TAC[MATCH_MP RSAB_RE_IM_INV_MUL th] else NO_TAC) THEN
     ASM_SIMP_TAC[REAL_MUL_LNEG; REAL_MUL_LID; REAL_EXP_NEG; EXP_LOG];
     ALL_TAC] THEN
   REWRITE_TAC ex THEN
   MATCH_MP_TAC SMOOTH_ON_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
     REWRITE_TAC[SUBSET_UNIV] THEN SMOOTH_ON_LIFT_UNIV_TAC;
     ALL_TAC] THEN
   MP_TAC(ISPECL
    [gl8; `(:real)`; rand(concl(REWRITE_CONV ex fq));
     `\(m:num) (y:real). exp y`] SMOOTH_ON_COMPOSE_REAL) THEN
   ASM_REWRITE_TAC[IN_UNIV; ETA_AX; HAS_REAL_DERIVATIVE_EXP] THEN
   DISCH_THEN MATCH_MP_TAC THEN
   MATCH_MP_TAC SMOOTH_ON_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [MATCH_MP_TAC SMOOTH_ON_CONST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
   MATCH_MP_TAC SMOOTH_ON_LOG THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
    [X_GEN_TAC `x:real^8` THEN
     REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_MATRIX_DET_MAT2] THEN
     DISCH_THEN(MP_TAC o MATCH_MP RSAB_COMPLEX_NORMSQ_POS) THEN
     REWRITE_TAC ex;
     MATCH_MP_TAC SMOOTH_ON_SUBSET THEN EXISTS_TAC `(:real^8)` THEN
     REWRITE_TAC[SUBSET_UNIV] THEN SMOOTH_ON_LIFT_UNIV_TAC]));;

(* The coordinates of (mat8 x)^-1 * p are smooth on gl8.                     *)

let RSAB_SMOOTH_COEFF = prove
 (rsab_tm
  `!(p:complex^2^2) n.
     1 <= n /\ n <= 8
     ==> smooth_on gl8
          (\x:real^8.
             lift((crd8(ring_matrix_mul complex_ring
                         (ring_matrix_inv complex_ring (mat8 x)) p))$n))`,
  let tac c1 c2 c3 c4 sel : tactic =
    let th = sel(SPECL [c1; c2; c3; c4] RSAB_SMOOTH_ON_LINEAR_DIV_DET) in
    MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
    EXISTS_TAC (rand(concl th)) THEN
    REWRITE_TAC[RSAB_GL8_OPEN; th] THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LIFT_EQ] THEN
    AP_TERM_TAC THEN CONV_TAC COMPLEX_RING in
  let p11 = `(p:complex^2^2)$1$1` and p12 = `(p:complex^2^2)$1$2`
  and p21 = `(p:complex^2^2)$2$1` and p22 = `(p:complex^2^2)$2$2`
  and z = `Cx(&0)` in
  let ng t = mk_comb(`(--):complex->complex`,t) in
  GEN_TAC THEN
  REWRITE_TAC[FORALL_8_LOCAL; VECTOR_8_LOCAL; COMPLEX_RING_MATRIX_INV_MAT2;
              CR_CONV_MATRIX_MUL_ENTRIES; RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THENL
   [tac z (ng p21) z p11 CONJUNCT1; tac z (ng p21) z p11 CONJUNCT2;
    tac z (ng p22) z p12 CONJUNCT1; tac z (ng p22) z p12 CONJUNCT2;
    tac p21 z (ng p11) z CONJUNCT1; tac p21 z (ng p11) z CONJUNCT2;
    tac p22 z (ng p12) z CONJUNCT1; tac p22 z (ng p12) z CONJUNCT2]);;

(* The map x |-> lm8 x p is continuous at the points of gl8.                 *)

let RSAB_LM8_CONTINUOUS = prove
 (rsab_tm
  `!(p:real^8) (x0:real^8).
     x0 IN gl8 ==> (\x:real^8. lm8 x p) continuous (at x0)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONTINUOUS_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_8_LOCAL] THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [rsab_tm `mat8 (p:real^8)`; `n:num`] RSAB_SMOOTH_COEFF) THEN
  ASM_REWRITE_TAC[smooth_on] THEN
  DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
  REWRITE_TAC[ALL; higher_partial] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; RSAB_GL8_OPEN] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion at a complex place and inverses: (J c)^-1 = J(c^-1).        *)
(* ------------------------------------------------------------------------- *)

let RSAB_INCL_INV = prove
 (`!(k:A ring) w (c:complex^2^2).
        w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
        ~(ring_matrix_det complex_ring c = Cx(&0))
        ==> ring_matrix_inv (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w c) =
            arch_inf_gl_incl_at k w (ring_matrix_inv complex_ring c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSAB_CINV_MUL) THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV)
   [GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
  MATCH_MP_TAC(MESON[GROUP_LINV_EQ]
   `!G (x:Q) y. x IN group_carrier G /\ y IN group_carrier G /\
                group_mul G x y = group_id G
                ==> group_inv G x = y`) THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPLEX_MUL;
               ARCH_INF_GL_INCL_AT_COMPLEX_ID]);;

(* ------------------------------------------------------------------------- *)
(* The inverse orbit map x |-> q(J(mat8 x)^-1 * y) at the identity, J =      *)
(* arch_inf_gl_incl_at k w at a complex place w: for q with continuous       *)
(* derivatives gq 1, .., gq 8 along the lines in the eight directions at w   *)
(* its Frechet derivative is v |-> sum of the coordinates of --(mat8 v *     *)
(* y_w) times gq n y (the chart lemma of FLT/cbd_ann_selberg.ml and the      *)
(* chain rule; the Frechet twin of                                           *)
(* ARCH_INF_GL_INCL_AT_COMPLEX_FLOW_DERIVATIVE).                             *)
(* ------------------------------------------------------------------------- *)

let rsab_xi_tm = rsab_tm
 `\x:real^8.
     crd8
      (ring_mat2
        (((y$1$1) (infinite_place_embedding (k:A ring) w) *
          (ring_matrix_inv complex_ring (mat8 x))$1$1 +
          (y$2$1) (infinite_place_embedding k w) *
          (ring_matrix_inv complex_ring (mat8 x))$1$2) -
         ((y:((A->complex)->complex)^2^2)$1$1)
         (infinite_place_embedding k w))
        (((y$1$2) (infinite_place_embedding k w) *
          (ring_matrix_inv complex_ring (mat8 x))$1$1 +
          (y$2$2) (infinite_place_embedding k w) *
          (ring_matrix_inv complex_ring (mat8 x))$1$2) -
         (y$1$2) (infinite_place_embedding k w))
        (((y$1$1) (infinite_place_embedding k w) *
          (ring_matrix_inv complex_ring (mat8 x))$2$1 +
          (y$2$1) (infinite_place_embedding k w) *
          (ring_matrix_inv complex_ring (mat8 x))$2$2) -
         (y$2$1) (infinite_place_embedding k w))
        (((y$1$2) (infinite_place_embedding k w) *
          (ring_matrix_inv complex_ring (mat8 x))$2$1 +
          (y$2$2) (infinite_place_embedding k w) *
          (ring_matrix_inv complex_ring (mat8 x))$2$2) -
         (y$2$2) (infinite_place_embedding k w)))`;;

let RSAB_INVERSE_ORBIT_DERIVATIVE_ID = prove
 (rsab_tm
  `!(k:A ring) w (q:((A->complex)->complex)^2^2->complex)
    (gq:num->((A->complex)->complex)^2^2->complex)
    (y:((A->complex)->complex)^2^2).
     number_field k /\
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!n. 1 <= n /\ n <= 8
          ==> continuous_map
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k),euclidean) (gq n)) /\
     (!n z. 1 <= n /\ n <= 8 /\
            z IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> ((\t:real^1.
                    q(lin k z (dirm k w (basis n:real^8)) (drop t)
                      :((A->complex)->complex)^2^2))
                 has_vector_derivative gq n z) (at (lift(&0))))
     ==> ((\x:real^8.
             q(ring_matrix_mul (infinite_adele_ring k)
                (ring_matrix_inv (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (mat8 x))) y))
          has_derivative
          (\v:real^8.
             vsum (1..8)
              (\n. (--crd8(ring_matrix_mul complex_ring (mat8 v)
                             (cmp k w y)))$n % gq n y)))
         (at e8)`,
  let e8 = rsab_tm `e8:real^8`
  and ycmp = rsab_tm `cmp (k:A ring) w (y:((A->complex)->complex)^2^2)` in
  let xi' = rsab_tm
   `\v:real^8.
       --crd8(ring_matrix_mul complex_ring (mat8 v)
                (cmp (k:A ring) w (y:((A->complex)->complex)^2^2)))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
                (y:((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  (* the function in the affine chart at y *)
  MP_TAC(ISPECL
   [`k:A ring`; `q:((A->complex)->complex)^2^2->complex`;
    `gq:num->((A->complex)->complex)^2^2->complex`;
    rsab_tm `\n. dirm (k:A ring) w (basis n:real^8)`;
    `y:((A->complex)->complex)^2^2`]
   (INST_TYPE [`:8`,`:N`] AFFINE_CHART_INFINITE_ADELE_HAS_DERIVATIVE)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_8_LOCAL] THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC INFINITE_ADELE_COMPLEX_PLACE_DIRECTION_RING_MATRIX THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "chart")] THEN
  (* the coordinates of J(mat8 x)^-1 * y in the chart *)
  SUBGOAL_THEN
   (mk_comb(mk_comb(mk_comb(
      `(has_derivative):(real^8->real^8)->(real^8->real^8)
                        ->(real^8)net->bool`,rsab_xi_tm),xi'),
      mk_comb(`at:real^8->(real^8)net`,e8)))
  (LABEL_TAC "xi") THENL
   [MP_TAC(CONJ (SPEC ycmp RSAB_HAS_DERIVATIVE_MAT8_INV_MUL_AT_E8)
                (ISPECL [mk_comb(rsab_tm `crd8:complex^2^2->real^8`,ycmp);
                         mk_comb(`at:real^8->(real^8)net`,e8)]
                   HAS_DERIVATIVE_CONST)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_DERIVATIVE_SUB) THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC RSAB_HD_TRANSFORM THEN
      EXISTS_TAC (rand(rator(rator(concl th)))) THEN
      EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
    REWRITE_TAC[VECTOR_SUB_RZERO] THEN GEN_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                VECTOR_SUB_COMPONENT; VECTOR_8_LOCAL;
                CR_CONV_MATRIX_MUL_ENTRIES; RING_MAT2_COMPONENT;
                GSYM RE_SUB; GSYM IM_SUB] THEN
    REPEAT CONJ_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [rsab_tm
     (mk_abs(`x:real^8`,
       mk_comb(`q:((A->complex)->complex)^2^2->complex`,
         list_mk_comb(
          `chart8:(A)ring->(A->real)->((A->complex)->complex)^2^2->real^8
                  ->((A->complex)->complex)^2^2`,
          [`k:A ring`; `w:A->real`; `y:((A->complex)->complex)^2^2`;
           mk_comb(rsab_xi_tm,`x:real^8`)]))));
    rsab_tm `gl8:real^8->bool`] THEN
  REWRITE_TAC[RSAB_GL8_OPEN; RSAB_MAT8_E8] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^8` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RSAB_INCL_INV; ARCH_INF_GL_INCL_AT_COMPLEX_MUL_CHART];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [rsab_xi_tm;
    rsab_tm
     `\z:real^8. (q:((A->complex)->complex)^2^2->complex)
                 (chart8 (k:A ring) w y z)`;
    xi';
    `\h:real^8. vsum (1..dimindex(:8))
       (\n. h$n % (gq:num->((A->complex)->complex)^2^2->complex) n y)`;
    e8] DIFF_CHAIN_AT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "xi" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN (mk_eq(mk_comb(rsab_xi_tm,e8),`vec 0:real^8`))
    SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_8_LOCAL; GSYM CX_DEF; RSAB_CINV_ONE;
                  RING_MAT2_COMPONENT; COMPLEX_MUL_RID; COMPLEX_MUL_RZERO;
                  COMPLEX_ADD_RID; COMPLEX_ADD_LID; COMPLEX_SUB_REFL;
                  RE_CX; IM_CX; CART_EQ; DIMINDEX_8_LOCAL; FORALL_8_LOCAL;
                  VEC_COMPONENT];
      USE_THEN "chart" ACCEPT_TAC];
    REWRITE_TAC[o_DEF; DIMINDEX_8_LOCAL]]);;

(* ------------------------------------------------------------------------- *)
(* The class of a test factor at a complex place with the left flow          *)
(* derivatives in Frechet form (the complex twin of                          *)
(* ARCH_TEST_FACTOR_LEFT_FLOW_CLASS; the class is that of                    *)
(* ARCH_TEST_FACTOR_COMPLEX_PLACE_LINE_CLASS): every q of the class has      *)
(* members qd 1, .., qd 8 such that x |-> q(J(mat8 x)^-1 * y) has at the     *)
(* identity the derivative v |-> sum of v$n * qd n y. With P a b = (gq n1 -  *)
(* ii gq n2) / 2 for the two coordinates n1, n2 of the entry (a,b) and its   *)
(* conjugate form PB a b, T a c = y_c1 P a 1 + y_c2 P a 2 at the embedding   *)
(* of w and TB a c the same at the conjugate embedding with PB, the members  *)
(* are qd(2m - 1) = --(T a c + TB a c), qd(2m) = --ii (T a c - TB a c) for   *)
(* m = 2(a - 1) + c.                                                         *)
(* ------------------------------------------------------------------------- *)

let rsab_qd_witness =
  let yv = `y:((A->complex)->complex)^2^2`
  and ew = `infinite_place_embedding (k:A ring) w`
  and ewb = `RESTRICTION (ring_carrier (k:A ring))
               (cnj o infinite_place_embedding k w)` in
  let gqn n = vsubst [mk_small_numeral n,`n0:num`]
   `(gq:num->((A->complex)->complex)^2^2->complex) n0 y` in
  let n1 a b = 2 * (2 * (a - 1) + (b - 1)) + 1 in
  let pp a b = vsubst [gqn (n1 a b),`g1:complex`;
                       gqn (n1 a b + 1),`g2:complex`]
   `Cx(&1 / &2) * ((g1:complex) + --ii * (g2:complex))`
  and ppb a b = vsubst [gqn (n1 a b),`g1:complex`;
                        gqn (n1 a b + 1),`g2:complex`]
   `Cx(&1 / &2) * ((g1:complex) + ii * (g2:complex))` in
  let ent c b e = vsubst [mk_small_numeral c,`c0:num`;
                          mk_small_numeral b,`b0:num`; e,`e0:A->complex`]
   `((y:((A->complex)->complex)^2^2)$c0$b0) (e0:A->complex)` in
  let comb e p a c = vsubst
   [ent c 1 e,`ea1:complex`; p a 1,`p1:complex`;
    ent c 2 e,`ea2:complex`; p a 2,`p2:complex`]
   `(ea1:complex) * (p1:complex) + (ea2:complex) * (p2:complex)` in
  let tt = comb ew pp and ttb = comb ewb ppb in
  let odd a c = vsubst [tt a c,`t1:complex`; ttb a c,`t2:complex`]
   `--Cx(&1) * ((t1:complex) + (t2:complex))`
  and even a c = vsubst [tt a c,`t1:complex`; ttb a c,`t2:complex`]
   `--ii * ((t1:complex) + --Cx(&1) * (t2:complex))` in
  let terms =
   [odd 1 1; even 1 1; odd 1 2; even 1 2;
    odd 2 1; even 2 1; odd 2 2; even 2 2] in
  let rec chain i l =
    match l with
      [t] -> t
    | t::r -> mk_cond(mk_eq(`n:num`,mk_small_numeral i),t,chain (i + 1) r)
    | [] -> failwith "rsab_qd_witness" in
  list_mk_abs([`n:num`; yv],chain 1 terms);;

(* Membership in the class of a combination built with its closure           *)
(* properties (after cbdsel_mem_tac; labels en1, en2, scl, add; the          *)
(* members gq n by an assumption).                                           *)

let rec RSAB_MEM_TAC g =
  (FIRST
    [USE_THEN "en1" MATCH_MP_TAC THEN REWRITE_TAC[ARITH] THEN RSAB_MEM_TAC;
     USE_THEN "en2" MATCH_MP_TAC THEN REWRITE_TAC[ARITH] THEN RSAB_MEM_TAC;
     USE_THEN "scl" MATCH_MP_TAC THEN RSAB_MEM_TAC;
     USE_THEN "add" MATCH_MP_TAC THEN CONJ_TAC THEN RSAB_MEM_TAC;
     REWRITE_TAC[ETA_AX] THEN FIRST_ASSUM MATCH_MP_TAC THEN
     CONV_TAC NUM_REDUCE_CONV]) g;;

let RSAB_LEFT_FLOW_CLASS_COMPLEX = prove
 (rsab_tm
  `!(k:A ring) w (fa:((A->complex)->complex)^2^2->complex).
     number_field k /\
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     is_arch_test_factor k fa
     ==> ?ee c.
           fa IN ee /\
           compact_in (general_linear_topology (infinite_adele_ring k)
                         (infinite_adele_topology k)) c /\
           (!q r. q IN ee /\ r IN ee ==> (\y. q y + r y) IN ee) /\
           (!a q. q IN ee ==> (\y. a * q y) IN ee) /\
           (!q. q IN ee
                ==> continuous_map
                     (general_linear_topology (infinite_adele_ring k)
                        (infinite_adele_topology k),euclidean) q /\
                    (!y. y IN group_carrier
                               (general_linear_group(infinite_adele_ring k)) /\
                         ~(y IN c) ==> q y = Cx(&0)) /\
                    ?qd. (!n. 1 <= n /\ n <= 8 ==> qd n IN ee) /\
                         !y. y IN group_carrier
                                    (general_linear_group
                                      (infinite_adele_ring k))
                             ==> ((\x:real^8.
                                     q(ring_matrix_mul
                                        (infinite_adele_ring k)
                                        (ring_matrix_inv
                                          (infinite_adele_ring k)
                                          (arch_inf_gl_incl_at k w (mat8 x)))
                                        y))
                                  has_derivative
                                  (\v. vsum (1..8) (\n. v$n % qd n y)))
                                 (at e8))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARCH_TEST_FACTOR_COMPLEX_PLACE_LINE_CLASS) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ee:(((A->complex)->complex)^2^2->complex)->bool`
   (X_CHOOSE_THEN `c:((A->complex)->complex)^2^2->bool` (fun th ->
      EVERY(map2 LABEL_TAC
        ["fain"; "cpt"; "add"; "scl"; "en1"; "en2"; "prop"]
        (CONJUNCTS th))))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MAP_EVERY EXISTS_TAC
   [`ee:(((A->complex)->complex)^2^2->complex)->bool`;
    `c:((A->complex)->complex)^2^2->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:((A->complex)->complex)^2^2->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun qin -> USE_THEN "prop" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th qin))) THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC rsab_qd_witness THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_8_LOCAL; ARITH_EQ] THEN REPEAT CONJ_TAC THEN
    RSAB_MEM_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `q:((A->complex)->complex)^2^2->complex`;
    `gq:num->((A->complex)->complex)^2^2->complex`;
    `y:((A->complex)->complex)^2^2`] RSAB_INVERSE_ORBIT_DERIVATIVE_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "prop" (fun th ->
      MP_TAC(SPEC `(gq:num->((A->complex)->complex)^2^2->complex) n` th)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MATCH_MP_TAC RSAB_HD_TRANSFORM THEN
    EXISTS_TAC (rand(rator(rator(concl th)))) THEN
    EXISTS_TAC (rand(rator(concl th))) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]) THEN
  REWRITE_TAC[] THEN X_GEN_TAC `v:real^8` THEN
  SUBGOAL_THEN
   `ring_matrix (infinite_adele_ring (k:A ring))
                (y:((A->complex)->complex)^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  REWRITE_TAC[ARITH_EQ; VECTOR_NEG_COMPONENT; VECTOR_8_LOCAL;
              CR_CONV_MATRIX_MUL_ENTRIES; RING_MAT2_COMPONENT; COMPLEX_CMUL;
              CX_NEG; CBDSEL_CX_RE; CBDSEL_CX_IM; CNJ_ADD; CNJ_MUL;
              COMPLEX_TRAD; CNJ_II; CNJ_CX] THEN
  MP_TAC(ISPECL [`k:A ring`] INFINITE_ADELE_CNJ) THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL [`(y:((A->complex)->complex)^2^2)$1$1`;
                   `infinite_place_embedding (k:A ring) w`] th) THEN
    MP_TAC(ISPECL [`(y:((A->complex)->complex)^2^2)$1$2`;
                   `infinite_place_embedding (k:A ring) w`] th) THEN
    MP_TAC(ISPECL [`(y:((A->complex)->complex)^2^2)$2$1`;
                   `infinite_place_embedding (k:A ring) w`] th) THEN
    MP_TAC(ISPECL [`(y:((A->complex)->complex)^2^2)$2$2`;
                   `infinite_place_embedding (k:A ring) w`] th)) THEN
  ASM_SIMP_TAC[RING_MATRIX_COMPONENT_IN_CARRIER;
               INFINITE_PLACE_EMBEDDING] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The inverse orbit map x |-> q(J(mat8 x)^-1 * y) at any invertible x1: its *)
(* Frechet derivative is that at the identity, at the point J(mat8 x1)^-1 *  *)
(* y, composed with the linear map h |-> lm8 x1 h (the complex twin of       *)
(* CRK_INVERSE_ORBIT_DERIVATIVE).                                            *)
(* ------------------------------------------------------------------------- *)

let RSAB_INVERSE_ORBIT_DERIVATIVE =
  let glinv = el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and grp2 = GROUP_RULE
   `!G (a:Q) b y.
        a IN group_carrier G /\ b IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_inv G (group_mul G (group_inv G a) b))
                        (group_mul G (group_inv G a) y) =
            group_mul G (group_inv G b) y` in
  prove
 (rsab_tm
  `!(k:A ring) w (q:((A->complex)->complex)^2^2->complex)
    (qd:num->((A->complex)->complex)^2^2->complex) (x1:real^8) y.
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     x1 IN gl8 /\
     y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> ((\x:real^8.
                  q(ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k w (mat8 x))) y))
               has_derivative
               (\v. vsum (1..8) (\n. v$n % qd n y))) (at e8))
     ==> ((\x:real^8.
             q(ring_matrix_mul (infinite_adele_ring k)
                (ring_matrix_inv (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (mat8 x))) y))
          has_derivative
          (\h. vsum (1..8)
                (\n. (lm8 x1 h)$n %
                     qd n (ring_matrix_mul (infinite_adele_ring k)
                            (ring_matrix_inv (infinite_adele_ring k)
                              (arch_inf_gl_incl_at k w (mat8 x1))) y))))
         (at x1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (rsab_tm
    `~(ring_matrix_det complex_ring (mat8 (x1:real^8)) = Cx(&0))`)
  ASSUME_TAC THENL
   [UNDISCH_TAC (rsab_tm `(x1:real^8) IN gl8`) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (rsab_tm
    `arch_inf_gl_incl_at (k:A ring) w (mat8 (x1:real^8)) IN
     group_carrier(general_linear_group(infinite_adele_ring k))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   (rsab_tm
    `y1 = ring_matrix_mul (infinite_adele_ring (k:A ring))
           (ring_matrix_inv (infinite_adele_ring k)
             (arch_inf_gl_incl_at k w (mat8 (x1:real^8))))
           (y:((A->complex)->complex)^2^2)`) THEN
  SUBGOAL_THEN
   `(y1:((A->complex)->complex)^2^2) IN
    group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y1" THEN REWRITE_TAC[GSYM glmul; GSYM glinv] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [rsab_tm
     `\x:real^8.
        (q:((A->complex)->complex)^2^2->complex)
        (ring_matrix_mul (infinite_adele_ring (k:A ring))
          (ring_matrix_inv (infinite_adele_ring k)
            (arch_inf_gl_incl_at k w (mat8 (lm8 (x1:real^8) x)))) y1)`;
    rsab_tm `gl8:real^8->bool`] THEN
  ASM_REWRITE_TAC[RSAB_GL8_OPEN] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^8` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     (rsab_tm
      `arch_inf_gl_incl_at (k:A ring) w (mat8 (lm8 (x1:real^8) x)) =
       ring_matrix_mul (infinite_adele_ring k)
        (ring_matrix_inv (infinite_adele_ring k)
          (arch_inf_gl_incl_at k w (mat8 x1)))
        (arch_inf_gl_incl_at k w (mat8 (x:real^8)))`)
    SUBST1_TAC THENL
     [REWRITE_TAC[RSAB_MAT8_CRD8] THEN
      ASM_SIMP_TAC[RSAB_INCL_INV; ARCH_INF_GL_INCL_AT_COMPLEX_MUL];
      ALL_TAC] THEN
    EXPAND_TAC "y1" THEN REWRITE_TAC[GSYM glmul; GSYM glinv] THEN
    MATCH_MP_TAC grp2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `x1:real^8` RSAB_LM8_LINEAR) THEN
  DISCH_THEN(LABEL_TAC "lin") THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(mk_comb(
      `(has_derivative):(real^8->complex)->(real^8->complex)
                        ->(real^8)net->bool`,
      rsab_tm
       `\x:real^8.
          (q:((A->complex)->complex)^2^2->complex)
          (ring_matrix_mul (infinite_adele_ring (k:A ring))
            (ring_matrix_inv (infinite_adele_ring k)
              (arch_inf_gl_incl_at k w (mat8 x))) y1)`),
      `\v:real^8. vsum (1..8)
          (\n. v$n %
               (qd:num->((A->complex)->complex)^2^2->complex) n y1)`),
      mk_comb(`at:real^8->(real^8)net`,
        mk_comb(rsab_tm `\h:real^8. lm8 (x1:real^8) h`,`x1:real^8`))))
  (fun th -> USE_THEN "lin" (fun lth ->
     MP_TAC(MATCH_MP DIFF_CHAIN_AT
      (CONJ (ISPEC `at (x1:real^8)` (MATCH_MP HAS_DERIVATIVE_LINEAR lth))
            th)))) THENL
   [SUBGOAL_THEN
     (mk_eq(mk_comb(rsab_tm `\h:real^8. lm8 (x1:real^8) h`,`x1:real^8`),
            rsab_tm `e8:real^8`))
    SUBST1_TAC THENL
     [REWRITE_TAC[] THEN MATCH_MP_TAC RSAB_LM8_SELF THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[o_DEF]]);;

(* ------------------------------------------------------------------------- *)
(* A linear map is bounded by the norms of its values on the basis.          *)
(* ------------------------------------------------------------------------- *)

let LINEAR_NORM_LE_BASIS_SUM = prove
 (`!(f:real^M->real^N) x.
        linear f
        ==> norm(f x) <=
            norm x * sum (1..dimindex(:M)) (\i. norm(f(basis i)))`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM BASIS_EXPANSION] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; NORM_MUL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[NORM_POS_LE; COMPONENT_LE_NORM]);;

(* Near an invertible x0 the maps h |-> lm8 x h are bounded uniformly in x.  *)

let RSAB_LM8_LOCAL_BOUND = prove
 (rsab_tm
  `!x0:real^8.
     x0 IN gl8
     ==> ?r l. &0 < r /\ &0 <= l /\
               !x:real^8.
                  dist(x,x0) < r
                  ==> x IN gl8 /\
                      !(h:real^8) n.
                         1 <= n /\ n <= 8
                         ==> abs((lm8 x h)$n) <= l * norm h`,
  let ssum x = rsab_tm
   (mk_comb(`\x:real^8. sum (1..8) (\i. norm(lm8 x (basis i:real^8)))`,x)) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   (rsab_tm
    `(\x:real^8. lift(sum (1..8) (\i. norm(lm8 x (basis i:real^8)))))
     continuous (at (x0:real^8))`)
  MP_TAC THENL
   [SIMP_TAC[LIFT_SUM; FINITE_NUMSEG; o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
    MATCH_MP_TAC RSAB_LM8_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at; DIST_LIFT] THEN
  DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC (rsab_tm `gl8:real^8->bool`) OPEN_CONTAINS_BALL) THEN
  REWRITE_TAC[RSAB_GL8_OPEN; SUBSET; IN_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `x0:real^8`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`min d0 d1`; mk_binop `(+):real->real->real` (ssum `x0:real^8`) `&1`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= s ==> &0 <= s + &1`) THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^8` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[DIST_SYM]; DISCH_TAC] THEN
  SUBGOAL_THEN
   (mk_binop `(<=):real->real->bool` (ssum `x:real^8`)
     (mk_binop `(+):real->real->real` (ssum `x0:real^8`) `&1`))
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x:real^8` o check
      (fun th -> is_forall(concl th) &&
                 free_in `d1:real` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:real^8`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [rsab_tm `\h:real^8. lm8 (x:real^8) h`; `h:real^8`]
    LINEAR_NORM_LE_BASIS_SUM) THEN
  REWRITE_TAC[RSAB_LM8_LINEAR; DIMINDEX_8_LOCAL] THEN
  MP_TAC(ISPECL
   [rsab_tm `lm8 (x:real^8) (h:real^8)`; `n:num`] COMPONENT_LE_NORM) THEN
  SUBGOAL_THEN
   (mk_binop `(<=):real->real->bool`
     (mk_binop `( * ):real->real->real` `norm(h:real^8)` (ssum `x:real^8`))
     (mk_binop `( * ):real->real->real` `norm(h:real^8)`
       (mk_binop `(+):real->real->real` (ssum `x0:real^8`) `&1`)))
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A Lipschitz bound for the inverse orbit maps near x0, uniform in the      *)
(* point y, when the left flow derivatives qd n are bounded by m (the twin   *)
(* of CRK_INVERSE_ORBIT_LIPSCHITZ).                                          *)
(* ------------------------------------------------------------------------- *)

let RSAB_INVERSE_ORBIT_LIPSCHITZ =
  let glinv = el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  prove
 (rsab_tm
  `!(k:A ring) w (q:((A->complex)->complex)^2^2->complex)
    (qd:num->((A->complex)->complex)^2^2->complex) (x0:real^8) m.
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     x0 IN gl8 /\
     (!n y. 1 <= n /\ n <= 8 /\
            y IN group_carrier(general_linear_group(infinite_adele_ring k))
            ==> norm(qd n y) <= m) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> ((\x:real^8.
                  q(ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k w (mat8 x))) y))
               has_derivative
               (\v. vsum (1..8) (\n. v$n % qd n y))) (at e8))
     ==> ?r b. &0 < r /\ &0 <= b /\
               !x:real^8.
                  dist(x,x0) < r
                  ==> x IN gl8 /\
                      !y. y IN group_carrier
                                (general_linear_group(infinite_adele_ring k))
                          ==> norm(q(ring_matrix_mul (infinite_adele_ring k)
                                      (ring_matrix_inv (infinite_adele_ring k)
                                        (arch_inf_gl_incl_at k w (mat8 x)))
                                      y) -
                                   q(ring_matrix_mul (infinite_adele_ring k)
                                      (ring_matrix_inv (infinite_adele_ring k)
                                        (arch_inf_gl_incl_at k w (mat8 x0)))
                                      y)) <=
                              b * norm(x - x0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x0:real^8` RSAB_LM8_LOCAL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `l:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "lb"))))) THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `&8 * l * abs m`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; REAL_POS]; ALL_TAC] THEN
  X_GEN_TAC `x:real^8` THEN DISCH_TAC THEN
  USE_THEN "lb" (MP_TAC o SPEC `x:real^8`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [rsab_tm
     `\x:real^8.
        (q:((A->complex)->complex)^2^2->complex)
        (ring_matrix_mul (infinite_adele_ring (k:A ring))
          (ring_matrix_inv (infinite_adele_ring k)
            (arch_inf_gl_incl_at k w (mat8 x))) y)`;
    rsab_tm
     `\(x:real^8) (h:real^8).
        vsum (1..8)
         (\n. (lm8 x h)$n %
              (qd:num->((A->complex)->complex)^2^2->complex) n
              (ring_matrix_mul (infinite_adele_ring (k:A ring))
                (ring_matrix_inv (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (mat8 x))) y))`;
    `ball(x0:real^8,r)`; `&8 * l * abs m`] DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_BALL; IN_BALL] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL [`x:real^8`; `x0:real^8`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DIST_REFL] THEN ASM_SMT_TAC[DIST_SYM];
      REWRITE_TAC[]]] THEN
  CONJ_TAC THEN X_GEN_TAC `z:real^8` THEN DISCH_TAC THEN
  (USE_THEN "lb" (MP_TAC o SPEC `z:real^8`) THEN
   ANTS_TAC THENL [ASM_SMT_TAC[DIST_SYM]; STRIP_TAC]) THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
    MATCH_MP_TAC RSAB_INVERSE_ORBIT_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (rsab_tm
    `ring_matrix_mul (infinite_adele_ring (k:A ring))
       (ring_matrix_inv (infinite_adele_ring k)
         (arch_inf_gl_incl_at k w (mat8 (z:real^8))))
       (y:((A->complex)->complex)^2^2) IN
     group_carrier(general_linear_group(infinite_adele_ring k))`)
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM glmul; GSYM glinv] THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_INV THEN
    MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC (rsab_tm `(z:real^8) IN gl8`) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `q:((A->complex)->complex)^2^2->complex`;
    `qd:num->((A->complex)->complex)^2^2->complex`; `z:real^8`;
    `y:((A->complex)->complex)^2^2`] RSAB_INVERSE_ORBIT_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[has_derivative]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP ONORM) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  X_GEN_TAC `h:real^8` THEN BETA_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (1..8) (\n:num. (l * norm(h:real^8)) * abs m)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `x <= m ==> x <= abs m`) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUM_CONST_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The inclusion x |-> J(mat8 x) is continuous on gl8 into GL2 of the        *)
(* infinite adeles (after CONTINUOUS_MAP_ARCH_INF_GL_INCL_AT_COMPLEX_CURVE,  *)
(* for the eight coordinates).                                               *)
(* ------------------------------------------------------------------------- *)

let RSAB_CONTINUOUS_MAP_INCL_MAT8 = prove
 (rsab_tm
  `!(k:A ring) w.
     number_field k /\
     w IN infinite_places k /\ ~(w IN real_infinite_places k)
     ==> continuous_map
          (subtopology euclidean gl8,
           general_linear_topology (infinite_adele_ring k)
             (infinite_adele_topology k))
          (\x:real^8. arch_inf_gl_incl_at k w (mat8 x))`,
  let lin_tac =
    TRY(MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
        REWRITE_TAC[linear; cnj; COMPLEX_EQ; RE; IM; VECTOR_ADD_COMPONENT;
                    VECTOR_MUL_COMPONENT; RE_ADD; IM_ADD; COMPLEX_CMUL;
                    RE_MUL_CX; IM_MUL_CX] THEN
        REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`]
    COMPLEX_INFINITE_PLACE_EMBEDDING_CNJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    rsab_tm `\x:real^8. arch_inf_gl_incl_at (k:A ring) w (mat8 x)`]
   (INST_TYPE [`:8`,`:N`]
     CONTINUOUS_MAP_INFINITE_ADELE_MATRIX_FAMILY_INTO_GL)) THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPLEX_RING_MATRIX] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `e:A->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)`
    MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_ENTRY; ARITH; RESTRICTION;
                 RING_MAT2_COMPONENT] THEN
    (ASM_CASES_TAC
      `(e:A->complex) = infinite_place_embedding (k:A ring) w` THEN
     ASM_REWRITE_TAC[] THENL [lin_tac; ALL_TAC] THEN
     ASM_CASES_TAC
      `(e:A->complex) =
       RESTRICTION (ring_carrier (k:A ring))
         (cnj o infinite_place_embedding k w)` THEN
     ASM_REWRITE_TAC[CONTINUOUS_ON_CONST] THEN lin_tac);
    DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
    EXISTS_TAC
     (rsab_tm
      `{x:real^8 |
        arch_inf_gl_incl_at (k:A ring) w (mat8 x) IN
        group_carrier(general_linear_group(infinite_adele_ring k))}`) THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL]]);;

(* ------------------------------------------------------------------------- *)
(* The translates y |-> q(J(mat8 x)^-1 * y), x near x0, of a function that   *)
(* vanishes off a compact set c vanish off one compact set c1 (the twin of   *)
(* CRK_TRANSLATE_COMPACT_SUPPORT).                                           *)
(* ------------------------------------------------------------------------- *)

let RSAB_TRANSLATE_COMPACT_SUPPORT =
  let glinv = el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and grp1 = GROUP_RULE
   `!G (a:Q) p.
        a IN group_carrier G /\ p IN group_carrier G
        ==> group_mul G a (group_mul G (group_inv G a) p) = p` in
  prove
 (rsab_tm
  `!(k:A ring) w c (x0:real^8).
     number_field k /\
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) c /\
     x0 IN gl8
     ==> ?r c1.
           &0 < r /\
           compact_in (general_linear_topology (infinite_adele_ring k)
                         (infinite_adele_topology k)) c1 /\
           !x:real^8.
              dist(x,x0) < r
              ==> x IN gl8 /\
                  !y. y IN group_carrier
                            (general_linear_group(infinite_adele_ring k)) /\
                      ring_matrix_mul (infinite_adele_ring k)
                        (ring_matrix_inv (infinite_adele_ring k)
                          (arch_inf_gl_incl_at k w (mat8 x)))
                        y IN c
                      ==> y IN c1`,
  let gl8 = rsab_tm `gl8:real^8->bool` in
  let ptop = mk_comb(mk_comb(
     `prod_topology:(real^8)topology->
        (((A->complex)->complex)^2^2)topology->
        (real^8#((A->complex)->complex)^2^2)topology`,
     mk_comb(`subtopology (euclidean:(real^8)topology)`,gl8)),
     `general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):
        (((A->complex)->complex)^2^2)topology`) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure] o
    MATCH_MP CR_ARCH_HAAR_GL2) THEN
  MP_TAC(ISPEC gl8 OPEN_CONTAINS_CBALL) THEN
  REWRITE_TAC[RSAB_GL8_OPEN] THEN
  DISCH_THEN(MP_TAC o SPEC `x0:real^8`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`d:real`;
    rsab_tm
     `IMAGE (\p:real^8#((A->complex)->complex)^2^2.
               group_mul (general_linear_group(infinite_adele_ring (k:A ring)))
                 (arch_inf_gl_incl_at k w (mat8 (FST p))) (SND p))
            (cball(x0:real^8,d) CROSS
             (c:((A->complex)->complex)^2^2->bool))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC ptop THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPACT_IN_CROSS] THEN REPEAT DISJ2_TAC THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEAN;
                      COMPACT_CBALL];
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_SND] THEN
      MP_TAC(ISPECL
       [ptop; mk_comb(`subtopology (euclidean:(real^8)topology)`,gl8);
        `general_linear_topology (infinite_adele_ring (k:A ring))
           (infinite_adele_topology k):
           (((A->complex)->complex)^2^2)topology`;
        `FST:real^8#((A->complex)->complex)^2^2->real^8`;
        rsab_tm `\x:real^8. arch_inf_gl_incl_at (k:A ring) w (mat8 x)`]
       CONTINUOUS_MAP_COMPOSE) THEN
      REWRITE_TAC[o_DEF; CONTINUOUS_MAP_FST] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RSAB_CONTINUOUS_MAP_INCL_MAT8]];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^8` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:real^8) IN cball(x0,d)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_CBALL] THEN ASM_MESON_TAC[DIST_SYM; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):real^8->(real^8->bool)->bool`,
                                `x:real^8`),gl8))
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
  REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
  MAP_EVERY EXISTS_TAC
   [`x:real^8`;
    rsab_tm
     `ring_matrix_mul (infinite_adele_ring (k:A ring))
        (ring_matrix_inv (infinite_adele_ring k)
          (arch_inf_gl_incl_at k w (mat8 (x:real^8))))
        (y:((A->complex)->complex)^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[GSYM glmul; GSYM glinv] THEN MATCH_MP_TAC grp1 THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC (mk_comb(mk_comb(`(IN):real^8->(real^8->bool)->bool`,
                               `x:real^8`),gl8)) THEN
  REWRITE_TAC[IN_ELIM_THM]);;

(* Eight continuous functions that vanish off a compact set are bounded by   *)
(* one constant (CRK_FLOW_DERIVATIVES_BOUNDED is the statement for four).    *)

let RSAB_FLOW_DERIVATIVES_BOUNDED = prove
 (`!(k:A ring) (qd:num->((A->complex)->complex)^2^2->complex) c.
        compact_in (general_linear_topology (infinite_adele_ring k)
                      (infinite_adele_topology k)) c /\
        (!n. 1 <= n /\ n <= 8
             ==> continuous_map
                  (general_linear_topology (infinite_adele_ring k)
                     (infinite_adele_topology k),euclidean) (qd n) /\
                 (!y. y IN group_carrier
                            (general_linear_group(infinite_adele_ring k)) /\
                      ~(y IN c) ==> qd n y = Cx(&0)))
        ==> ?m. !n. 1 <= n /\ n <= 8
                    ==> !y. y IN group_carrier
                                  (general_linear_group
                                    (infinite_adele_ring k))
                            ==> norm(qd n y) <= m`,
  let bs = map (fun i -> mk_var("b" ^ string_of_int i,`:real`)) (1--8) in
  let msum = end_itlist (fun s t -> mk_binop `(+):real->real->real` s t)
               (map (fun b -> mk_comb(`abs:real->real`,b)) bs) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. 1 <= n /\ n <= 8
        ==> ?b. !x. x IN c
                    ==> norm((qd:num->((A->complex)->complex)^2^2->complex)
                             n x) <= b`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COMPACT_IN_CONTINUOUS_MAP_NORM_BOUND THEN
    EXISTS_TAC
     `general_linear_topology (infinite_adele_ring (k:A ring))
        (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology` THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_8_LOCAL] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (b,c) -> X_CHOOSE_TAC b c) (zip bs (CONJUNCTS th))) THEN
  EXISTS_TAC msum THEN
  REWRITE_TAC[FORALL_8_LOCAL] THEN REPEAT CONJ_TAC THEN
  X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  (ASM_CASES_TAC `(y:((A->complex)->complex)^2^2) IN c` THENL
    [REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `y:((A->complex)->complex)^2^2`)) THEN
     ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
     ASM_SIMP_TAC[ARITH; COMPLEX_NORM_0] THEN REAL_ARITH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* Differentiation under the integral at a complex place (the twin of        *)
(* CRK_ARCH_CONV_INTEGRAL_HAS_DERIVATIVE): for a continuous q that vanishes  *)
(* off a compact set, with left flow derivatives qd n of the same kind, the  *)
(* integral of f(ga * embedding y) * q(J(mat8 x)^-1 * y) has at every x0 of  *)
(* gl8 the Frechet derivative given by the integrals with the qd n.          *)
(* ------------------------------------------------------------------------- *)

let RSAB_ARCH_CONV_INTEGRAL_HAS_DERIVATIVE =
  let glinv = el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  prove
 (rsab_tm
  `!(k:A ring) w
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (q:((A->complex)->complex)^2^2->complex)
    (qd:num->((A->complex)->complex)^2^2->complex) c ga (x0:real^8).
     number_field k /\
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),
        euclidean) f /\
     ga IN group_carrier(general_linear_group(adele_ring k)) /\
     x0 IN gl8 /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) c /\
     continuous_map
       (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k),euclidean) q /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN c) ==> q y = Cx(&0)) /\
     (!n. 1 <= n /\ n <= 8
          ==> continuous_map
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k),euclidean) (qd n) /\
              (!y. y IN group_carrier
                         (general_linear_group(infinite_adele_ring k)) /\
                   ~(y IN c) ==> qd n y = Cx(&0))) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> ((\x:real^8.
                  q(ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k w (mat8 x))) y))
               has_derivative
               (\v. vsum (1..8) (\n. v$n % qd n y))) (at e8))
     ==> ((\x:real^8.
             measure_integral (arch_haar_gl2 k)
              (\y. f(ring_matrix_mul (adele_ring k) ga
                       (arch_gl_embedding k y)) *
                   q(ring_matrix_mul (infinite_adele_ring k)
                      (ring_matrix_inv (infinite_adele_ring k)
                        (arch_inf_gl_incl_at k w (mat8 x))) y)))
          has_derivative
          (\h. measure_integral (arch_haar_gl2 k)
                (\y. f(ring_matrix_mul (adele_ring k) ga
                         (arch_gl_embedding k y)) *
                     vsum (1..8)
                      (\n. (lm8 x0 h)$n %
                           qd n (ring_matrix_mul (infinite_adele_ring k)
                                  (ring_matrix_inv (infinite_adele_ring k)
                                    (arch_inf_gl_incl_at k w (mat8 x0)))
                                  y)))))
         (at x0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2) THEN
  SUBGOAL_THEN
   (rsab_tm
    `!x:real^8.
        x IN gl8
        ==> ring_matrix_inv (infinite_adele_ring (k:A ring))
              (arch_inf_gl_incl_at k w (mat8 x)) IN
            group_carrier(general_linear_group(infinite_adele_ring k))`)
  (LABEL_TAC "jinv") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM glinv] THEN MATCH_MP_TAC GROUP_INV THEN
    MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `ga:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   CRK_ARCH_SLICE_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `qd:num->((A->complex)->complex)^2^2->complex`;
    `c:((A->complex)->complex)^2^2->bool`] RSAB_FLOW_DERIVATIVES_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `m:real`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `q:((A->complex)->complex)^2^2->complex`;
    `qd:num->((A->complex)->complex)^2^2->complex`; `x0:real^8`; `m:real`]
   RSAB_INVERSE_ORBIT_LIPSCHITZ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:real` (X_CHOOSE_THEN `b1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "lip"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `c:((A->complex)->complex)^2^2->bool`;
    `x0:real^8`] RSAB_TRANSLATE_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:real`
   (X_CHOOSE_THEN `c1:((A->complex)->complex)^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "sup"))))) THEN
  MP_TAC(ISPECL
   [`general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `\y:((A->complex)->complex)^2^2.
        (f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
        (ring_matrix_mul (adele_ring (k:A ring)) ga (arch_gl_embedding k y))`;
    `c1:((A->complex)->complex)^2^2->bool`]
   COMPACT_IN_CONTINUOUS_MAP_NORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:real` (LABEL_TAC "phib")) THEN
  SUBGOAL_THEN
   (rsab_tm
    `!(x:real^8) y.
        dist(x,x0) < r2 /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ring_matrix_mul (infinite_adele_ring (k:A ring))
              (ring_matrix_inv (infinite_adele_ring k)
                (arch_inf_gl_incl_at k w (mat8 x)))
              y IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            (~(y IN c1)
             ==> (q:((A->complex)->complex)^2^2->complex)
                 (ring_matrix_mul (infinite_adele_ring k)
                   (ring_matrix_inv (infinite_adele_ring k)
                     (arch_inf_gl_incl_at k w (mat8 x)))
                   y) = Cx(&0))`)
  (LABEL_TAC "tx") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "sup" (MP_TAC o SPEC `x:real^8`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM glmul] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[glmul] THEN
      USE_THEN "jinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_HAAR_INTEGRAL_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring (k:A ring)):
       (((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `min r1 r2`; `c1:((A->complex)->complex)^2^2->bool`;
    `abs p0 * b1`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [(* continuity of the integrands *)
    X_GEN_TAC `x:real^8` THEN STRIP_TAC THEN
    USE_THEN "lip" (MP_TAC o SPEC `x:real^8`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CRK_ARCH_LEFT_TRANSLATE_CONTINUOUS THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "jinv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    (* continuity of the derivatives *)
    X_GEN_TAC `h:real^8` THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
    MATCH_MP_TAC CRK_ARCH_LEFT_TRANSLATE_CONTINUOUS THEN
    ASM_SIMP_TAC[] THEN USE_THEN "jinv" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    (* common support *)
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    (* the Lipschitz bound *)
    MAP_EVERY X_GEN_TAC [`x:real^8`; `y:((A->complex)->complex)^2^2`] THEN
    STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL;
                GSYM REAL_MUL_ASSOC] THEN
    ASM_CASES_TAC `(y:((A->complex)->complex)^2^2) IN c1` THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `x <= p ==> x <= abs p`) THEN
        USE_THEN "phib" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "lip" (MP_TAC o SPEC `x:real^8`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[DIST_REFL; COMPLEX_SUB_REFL; COMPLEX_NORM_0;
                   REAL_MUL_RZERO] THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS; NORM_POS_LE]];
    (* the derivative at each point *)
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_COMPLEX_LMUL_AT THEN
    MATCH_MP_TAC RSAB_INVERSE_ORBIT_DERIVATIVE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The convolution at ga * (inclusion at w of an invertible complex matrix)  *)
(* as an integral with the translated factor; the integrand is integrable.   *)
(* ------------------------------------------------------------------------- *)

let RSAB_ARCH_CONV_INCL = prove
 (rsab_tm
  `!(k:A ring) w (q:((A->complex)->complex)^2^2->complex)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    ga (x:real^8).
     number_field k /\
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     ga IN group_carrier(general_linear_group(adele_ring k)) /\
     x IN gl8
     ==> ring_matrix_mul (adele_ring k) ga
           (arch_gl_incl_at k w (mat8 x)) IN
         group_carrier(general_linear_group(adele_ring k)) /\
         cbd_arch_conv k q f
           (ring_matrix_mul (adele_ring k) ga
             (arch_gl_incl_at k w (mat8 x))) =
         measure_integral (arch_haar_gl2 k)
           (\y. f(ring_matrix_mul (adele_ring k) ga
                    (arch_gl_embedding k y)) *
                q(ring_matrix_mul (infinite_adele_ring k)
                    (ring_matrix_inv (infinite_adele_ring k)
                      (arch_inf_gl_incl_at k w (mat8 x)))
                    y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[CRK_ARCH_GL_INCL_EMBED] THEN
  MATCH_MP_TAC CRK_ARCH_CONV_TRANSLATE THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL]);;

let RSAB_ARCH_CONV_INTEGRAND_INTEGRABLE =
  let glinv = el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  prove
 (rsab_tm
  `!(k:A ring) w
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (q:((A->complex)->complex)^2^2->complex) c ga (x:real^8).
     number_field k /\
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),
        euclidean) f /\
     ga IN group_carrier(general_linear_group(adele_ring k)) /\
     x IN gl8 /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) c /\
     continuous_map
       (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k),euclidean) q /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN c) ==> q y = Cx(&0))
     ==> measure_integrable (arch_haar_gl2 k)
          (\y. f(ring_matrix_mul (adele_ring k) ga
                   (arch_gl_embedding k y)) *
               q(ring_matrix_mul (infinite_adele_ring k)
                  (ring_matrix_inv (infinite_adele_ring k)
                    (arch_inf_gl_incl_at k w (mat8 x)))
                  y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   (rsab_tm
    `ring_matrix_inv (infinite_adele_ring (k:A ring))
       (arch_inf_gl_incl_at k w (mat8 (x:real^8))) IN
     group_carrier(general_linear_group(infinite_adele_ring k))`)
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM glinv] THEN MATCH_MP_TAC GROUP_INV THEN
    MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC (rsab_tm `(x:real^8) IN gl8`) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `c:((A->complex)->complex)^2^2->bool`;
    `x:real^8`] RSAB_TRANSLATE_COMPACT_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real`
   (X_CHOOSE_THEN `c1:((A->complex)->complex)^2^2->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPEC `x:real^8`))))) THEN
  ASM_REWRITE_TAC[DIST_REFL] THEN DISCH_TAC THEN
  MATCH_MP_TAC HAAR_MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group(infinite_adele_ring (k:A ring)):
       (((A->complex)->complex)^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology`;
    `c1:((A->complex)->complex)^2^2->bool`] THEN
  ASM_SIMP_TAC[CR_ARCH_HAAR_GL2; TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    ASM_SIMP_TAC[CRK_ARCH_SLICE_CONTINUOUS;
                 CRK_ARCH_LEFT_TRANSLATE_CONTINUOUS];
    X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING `b = Cx(&0) ==> a * b = Cx(&0)`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM glmul] THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The central statement (the twin of CRK_ARCH_CONV_HAS_DERIVATIVE): the     *)
(* convolution with a factor q as above, as a function of the coordinates x  *)
(* of the complex matrix at the place w, has at every x0 of gl8 the Frechet  *)
(* derivative h |-> sum of (lm8 x0 h)$n times the convolution with qd n.     *)
(* ------------------------------------------------------------------------- *)

let RSAB_ARCH_CONV_HAS_DERIVATIVE =
  let pth = prove
   (`!(a:complex) (c:num->real) (z:num->complex).
        a * vsum (1..8) (\n. c n % z n) = vsum (1..8) (\n. c n % (a * z n))`,
    REPEAT GEN_TAC THEN SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    AP_TERM_TAC THEN ABS_TAC THEN REWRITE_TAC[COMPLEX_CMUL] THEN
    CONV_TAC COMPLEX_RING) in
  prove
 (rsab_tm
  `!(k:A ring) w
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (q:((A->complex)->complex)^2^2->complex)
    (qd:num->((A->complex)->complex)^2^2->complex) c ga (x0:real^8).
     number_field k /\
     w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     continuous_map
       (general_linear_topology (adele_ring k) (adele_topology k),
        euclidean) f /\
     ga IN group_carrier(general_linear_group(adele_ring k)) /\
     x0 IN gl8 /\
     compact_in (general_linear_topology (infinite_adele_ring k)
                   (infinite_adele_topology k)) c /\
     continuous_map
       (general_linear_topology (infinite_adele_ring k)
          (infinite_adele_topology k),euclidean) q /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
          ~(y IN c) ==> q y = Cx(&0)) /\
     (!n. 1 <= n /\ n <= 8
          ==> continuous_map
               (general_linear_topology (infinite_adele_ring k)
                  (infinite_adele_topology k),euclidean) (qd n) /\
              (!y. y IN group_carrier
                         (general_linear_group(infinite_adele_ring k)) /\
                   ~(y IN c) ==> qd n y = Cx(&0))) /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> ((\x:real^8.
                  q(ring_matrix_mul (infinite_adele_ring k)
                     (ring_matrix_inv (infinite_adele_ring k)
                       (arch_inf_gl_incl_at k w (mat8 x))) y))
               has_derivative
               (\v. vsum (1..8) (\n. v$n % qd n y))) (at e8))
     ==> ((\x:real^8.
             cbd_arch_conv k q f
              (ring_matrix_mul (adele_ring k) ga
                (arch_gl_incl_at k w (mat8 x))))
          has_derivative
          (\h. vsum (1..8)
                (\n. (lm8 x0 h)$n %
                     cbd_arch_conv k (qd n) f
                      (ring_matrix_mul (adele_ring k) ga
                        (arch_gl_incl_at k w (mat8 x0))))))
         (at x0)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [rsab_tm
     `\x:real^8.
        measure_integral (arch_haar_gl2 (k:A ring))
         (\y. (f:(((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                 ->complex)
              (ring_matrix_mul (adele_ring k) ga (arch_gl_embedding k y)) *
              (q:((A->complex)->complex)^2^2->complex)
              (ring_matrix_mul (infinite_adele_ring k)
                (ring_matrix_inv (infinite_adele_ring k)
                  (arch_inf_gl_incl_at k w (mat8 x))) y))`;
    rsab_tm `gl8:real^8->bool`] THEN
  ASM_REWRITE_TAC[RSAB_GL8_OPEN] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^8` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[RSAB_ARCH_CONV_INCL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `q:((A->complex)->complex)^2^2->complex`;
    `qd:num->((A->complex)->complex)^2^2->complex`;
    `c:((A->complex)->complex)^2^2->bool`;
    `ga:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
    `x0:real^8`] RSAB_ARCH_CONV_INTEGRAL_HAS_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^8` THEN
  ASM_SIMP_TAC[RSAB_ARCH_CONV_INCL] THEN REWRITE_TAC[pth] THEN
  MP_TAC(ISPECL
   [`arch_haar_gl2 (k:A ring)`;
    rsab_tm `\n:num. (lm8 (x0:real^8) (h:real^8))$n`;
    rsab_tm
     `\(n:num) (y:((A->complex)->complex)^2^2).
        (f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
        (ring_matrix_mul (adele_ring k) ga (arch_gl_embedding k y)) *
        (qd:num->((A->complex)->complex)^2^2->complex) n
        (ring_matrix_mul (infinite_adele_ring k)
          (ring_matrix_inv (infinite_adele_ring k)
            (arch_inf_gl_incl_at k w (mat8 (x0:real^8)))) y)`;
    `1..8`] MEASURE_INTEGRAL_VSUM_CMUL) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC RSAB_ARCH_CONV_INTEGRAND_INTEGRABLE THEN
  EXISTS_TAC `c:((A->complex)->complex)^2^2->bool` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SMOOTHNESS THEOREM at a complex place (the twin of                    *)
(* CRK_ARCH_CONV_SMOOTH): the convolution of a continuous function with a    *)
(* test factor is smooth in the eight real coordinates of the complex matrix *)
(* at the place.                                                             *)
(* ------------------------------------------------------------------------- *)

let CBD_ARCH_CONV_SMOOTH_AT_COMPLEX = prove
 (`!(k:A ring) (w:A->real) fa
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex).
        number_field k /\
        w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
        is_arch_test_factor k fa /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f
        ==> is_arch_smooth_at_complex k w (cbd_arch_conv k fa f)`,
  let gl8 = rsab_tm `gl8:real^8->bool` in
  let fam = rsab_tm
   `\u:real^8->complex.
      ?q. q IN (ee:(((A->complex)->complex)^2^2->complex)->bool) /\
          u = (\x:real^8.
                 cbd_arch_conv (k:A ring) q
                  (f:(((A->complex)->complex)#
                      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
                     ->complex)
                  (ring_matrix_mul (adele_ring k) ga
                    (arch_gl_incl_at k w (mat8 x))))` in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[is_arch_smooth_at_complex] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  X_GEN_TAC
   `ga:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
  EXISTS_TAC
   (rsab_tm
    `\x:real^8.
        cbd_arch_conv (k:A ring) fa
         (f:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
         (ring_matrix_mul (adele_ring k) ga
           (arch_gl_incl_at k w (mat8 x)))`) THEN
  REWRITE_TAC[RSAB_GL8_OPEN] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^8` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[arch_complex_lift_at; arch_complex_gl_at];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `fa:((A->complex)->complex)^2^2->complex`]
   RSAB_LEFT_FLOW_CLASS_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ee:(((A->complex)->complex)^2^2->complex)->bool`
   (X_CHOOSE_THEN `c:((A->complex)->complex)^2^2->bool` (fun th ->
      let ths = CONJUNCTS th in
      ASSUME_TAC(el 0 ths) THEN ASSUME_TAC(el 1 ths) THEN
      LABEL_TAC "cls" (el 4 ths)))) THEN
  SUBGOAL_THEN
   (rsab_tm
    `!q. q IN (ee:(((A->complex)->complex)^2^2->complex)->bool)
         ==> ?qd. (!n. 1 <= n /\ n <= 8 ==> qd n IN ee) /\
                  !x0:real^8.
                     x0 IN gl8
                     ==> ((\x:real^8.
                             cbd_arch_conv (k:A ring) q
                              (f:(((A->complex)->complex)#
                                  ((A->bool)->(num->A->bool)#
                                   (num->A->bool)->bool))^2^2->complex)
                              (ring_matrix_mul (adele_ring k) ga
                                (arch_gl_incl_at k w (mat8 x))))
                          has_derivative
                          (\h. vsum (1..8)
                                (\n. (lm8 x0 h)$n %
                                     cbd_arch_conv k (qd n) f
                                      (ring_matrix_mul (adele_ring k) ga
                                        (arch_gl_incl_at k w (mat8 x0))))))
                         (at x0)`)
  (LABEL_TAC "phi") THENL
   [X_GEN_TAC `q:((A->complex)->complex)^2^2->complex` THEN DISCH_TAC THEN
    USE_THEN "cls" (MP_TAC o SPEC
      `q:((A->complex)->complex)^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `qd:num->((A->complex)->complex)^2^2->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "qm") (LABEL_TAC "qr"))))) THEN
    EXISTS_TAC `qd:num->((A->complex)->complex)^2^2->complex` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x0:real^8` THEN DISCH_TAC THEN
    MATCH_MP_TAC RSAB_ARCH_CONV_HAS_DERIVATIVE THEN
    EXISTS_TAC `c:((A->complex)->complex)^2^2->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "cls" (MP_TAC o SPEC
      `(qd:num->((A->complex)->complex)^2^2->complex) n`) THEN
    ANTS_TAC THENL
     [USE_THEN "qm" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]);
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_ON_INVARIANT_FAMILY_COMBINATIONS THEN
  EXISTS_TAC fam THEN
  REWRITE_TAC[RSAB_GL8_OPEN] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `fa:((A->complex)->complex)^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `u:real^8->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `q:((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC DIFFERENTIABLE_AT_IMP_DIFFERENTIABLE_ON THEN
    X_GEN_TAC `x0:real^8` THEN DISCH_TAC THEN
    USE_THEN "phi" (MP_TAC o SPEC
      `q:((A->complex)->complex)^2^2->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `qd:num->((A->complex)->complex)^2^2->complex`
      (MP_TAC o SPEC `x0:real^8` o CONJUNCT2)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[differentiable] THEN
      EXISTS_TAC (rand(rator(concl th))) THEN ACCEPT_TAC th);
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:real^8->complex`; `i:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `q:((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) STRIP_ASSUME_TAC) THEN
  USE_THEN "phi" (MP_TAC o SPEC
    `q:((A->complex)->complex)^2^2->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `qd:num->((A->complex)->complex)^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "qm") (LABEL_TAC "qp"))) THEN
  MAP_EVERY EXISTS_TAC
   [`8`;
    rsab_tm `\(n:num) (x:real^8). (lm8 x (basis i:real^8))$n`;
    rsab_tm
     `\(n:num) (x:real^8).
        cbd_arch_conv (k:A ring)
         ((qd:num->((A->complex)->complex)^2^2->complex) n)
         (f:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
         (ring_matrix_mul (adele_ring k) ga
           (arch_gl_incl_at k w (mat8 x)))`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [rsab_tm `mat8 (basis i:real^8)`; `j:num`]
        RSAB_SMOOTH_COEFF) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `(qd:num->((A->complex)->complex)^2^2->complex) j` THEN
      REWRITE_TAC[] THEN USE_THEN "qm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `x0:real^8` THEN DISCH_TAC THEN
    USE_THEN "qp" (MP_TAC o SPEC `x0:real^8`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT) THEN
    REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The antiholomorphic Casimir operator on the members of a class space of   *)
(* the two K-types: smoothness at a complex place, invariance under SU(2),   *)
(* and the statement ARCH_CASIMIR_BAR_COMPLEX_EQ.                            *)
(* ========================================================================= *)

(* A continuous function v on GL2 of the adeles that is 0 off the group and  *)
(* on which one test factor acts by convolution through a scalar c that is   *)
(* not 0 is smooth at every complex place: v is the convolution of v with    *)
(* the test factor divided by c.                                             *)

let RSAB_EIGEN_SMOOTH_AT_COMPLEX = prove
 (`!(k:A ring) w (v:rsab_ad^2^2->complex) fa0 c.
        number_field k /\ w IN infinite_places k /\
        ~(w IN real_infinite_places k) /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k)))
              ==> v gx = Cx(&0)) /\
        is_arch_test_factor k fa0 /\ ~(c = Cx(&0)) /\
        cbd_arch_conv k fa0 v = (\gx. c * v gx)
        ==> is_arch_smooth_at_complex k w v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(v:rsab_ad^2^2->complex) =
    cbd_arch_conv (k:A ring) (\y. inv c * fa0 y + Cx(&0)) v`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CBD_ARCH_CONV_SMOOTH_AT_COMPLEX THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IS_ARCH_TEST_FACTOR_LINEAR_COMBINATION THEN
    ASM_SIMP_TAC[IS_ARCH_TEST_FACTOR_ZERO; FINITE_COMPLEX_EMBEDDINGS;
                 ETA_AX]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gx:rsab_ad^2^2` THEN
  ASM_CASES_TAC
   `(gx:rsab_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  THENL [ALL_TAC; ASM_SIMP_TAC[cbd_arch_conv]] THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `csup:rsab_ia^2^2->bool` STRIP_ASSUME_TAC)) THEN
  TRANS_TAC EQ_TRANS
   `cbd_arch_conv (k:A ring) (\y. inv c * fa0 y + Cx(&0) * fa0 y)
      (v:rsab_ad^2^2->complex) gx` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CRK_ARCH_CONV_EQ_ON THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO]] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:rsab_ad^2^2->complex`; `fa0:rsab_ia^2^2->complex`;
    `fa0:rsab_ia^2^2->complex`; `inv c:complex`; `Cx(&0)`;
    `csup:rsab_ia^2^2->bool`; `gx:rsab_ad^2^2`] CRK_ARCH_CONV_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~(c = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* The Whittaker function of a member, translated by an element of the       *)
(* finite adelic group, as a function on GL2 of the adeles: it is continuous *)
(* and the archimedean algebra acts on it as on the member (Fubini for the   *)
(* box integral and the convolution integral).                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The two iterated integrals of a continuous function agree, for a finite   *)
(* measure carried by a compact set and a Haar measure, when the function    *)
(* vanishes off a compact set in the second variable.                        *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_FUBINI_COMPACT_HAAR = prove
 (`!(t1:A topology) (m1:A measure_space) k1
    (G:B group) (t2:B topology) (m2:B measure_space) c (h:A#B->complex).
        second_countable t1 /\ second_countable t2 /\
        compact_in t1 k1 /\ measure_carrier m1 SUBSET k1 /\
        measure_carrier m1 SUBSET topspace t1 /\
        measure_carrier m1 IN measure_finite m1 /\
        (!u. open_in (subtopology t1 (measure_carrier m1)) u
             ==> u IN measure_sets m1) /\
        haar_measure G t2 m2 /\ compact_in t2 c /\
        continuous_map (prod_topology t1 t2,euclidean) h /\
        (!x y. y IN topspace t2 /\ ~(y IN c) ==> h(x,y) = Cx(&0))
        ==> measure_integral m1 (\x. measure_integral m2 (\y. h(x,y))) =
            measure_integral m2 (\y. measure_integral m1 (\x. h(x,y)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN
   `(c:B->bool) IN measure_sets m2 /\ c IN measure_finite m2 /\
    c SUBSET topspace t2 /\
    (!u:B->bool. open_in t2 u ==> u IN measure_sets m2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPACT_IN_SUBSET_TOPSPACE; OPEN_IMP_BOREL_IN] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MATCH_MP_TAC COMPACT_IN_IMP_CLOSED_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m2:B measure_space`; `c:B->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t2:B topology`; `m2:B measure_space`; `c:B->bool`]
    RESTRICT_MEASURE_SUBTOPOLOGY_OPEN_SETS) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_integrable (prod_measure m1 (restrict_measure m2 c))
      (h:A#B->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURE_INTEGRABLE_PROD_COMPACT_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC
     [`t1:A topology`; `t2:B topology`; `k1:A->bool`; `c:B->bool`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o MATCH_MP PROD_FUBINI_VECTOR) THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
    MATCH_MP PROD_FUBINI_VECTOR_SWAP) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(LABEL_TAC "fub") THEN
  SUBGOAL_THEN
   `!x:A. measure_integral (restrict_measure m2 c)
            (\y:B. (h:A#B->complex)(x,y)) =
          measure_integral m2 (\y. h(x,y))`
  (LABEL_TAC "inn") THENL
   [X_GEN_TAC `x:A` THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_MEASURE_IF] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integral (restrict_measure m2 c)
      (\y:B. measure_integral m1 (\x:A. (h:A#B->complex)(x,y))) =
    measure_integral m2 (\y. measure_integral m1 (\x. h(x,y)))`
  (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_MEASURE_IF] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\x:A. (h:A#B->complex)(x,y)) = (\x. vec 0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN GEN_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[MEASURE_INTEGRAL_0]];
    ALL_TAC] THEN
  USE_THEN "fub" (SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ABS_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "inn" MATCH_ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The embedding of GL2 of the infinite adeles into GL2 of the adeles is     *)
(* continuous, and GL2 of the adeles is a topological group.                 *)
(* ------------------------------------------------------------------------- *)

let RSAB_EMBED_CONTINUOUS = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (general_linear_topology (infinite_adele_ring k)
                (infinite_adele_topology k),
              general_linear_topology (adele_ring k) (adele_topology k))
             (arch_gl_embedding k:rsab_ia^2^2->rsab_ad^2^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_adele_ring (k:A ring)`;
    `finite_adele_ring(ring_of_integers (k:A ring))`;
    `infinite_adele_topology (k:A ring)`;
    `finite_adele_topology(ring_of_integers (k:A ring))`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(rsab_ia^2^2)topology`;
    `\y:rsab_ia^2^2. y`;
    `\y:rsab_ia^2^2.
        ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A ring))):
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
   (INST_TYPE [`:2`,`:N`] CONTINUOUS_MAP_GENERAL_LINEAR_PROD_RING_PAIR)) THEN
  ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_TOPOLOGY;
               TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
               GSYM adele_ring; GSYM adele_topology; CONTINUOUS_MAP_ID;
               CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
               RSAB_ONE_IN_GL] THEN
  REWRITE_TAC[GSYM CRK_ARCH_EMBED_EQ; ETA_AX]);;

let RSAB_GA_TOPOLOGICAL_GROUP = prove
 (`!k:A ring.
        number_field k
        ==> topological_group
             (general_linear_group(adele_ring k):(rsab_ad^2^2)group)
             (general_linear_topology (adele_ring k) (adele_topology k))`,
  MATCH_ACCEPT_TAC TOPOLOGICAL_GROUP_GL2_ADELE_RING);;

(* ------------------------------------------------------------------------- *)
(* The elements of the finite adelic group commute with the embedded GL2 of  *)
(* the infinite adeles.                                                      *)
(* ------------------------------------------------------------------------- *)

let RSAB_FIN_COMMUTE =
  let glid = el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  prove
 (`!(k:A ring) (g0:rsab_ad^2^2) (y:rsab_ia^2^2).
        g0 IN finite_adelic_gl_subgroup k /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ring_matrix_mul (adele_ring k) (arch_gl_embedding k y) g0 =
            ring_matrix_mul (adele_ring k) g0 (arch_gl_embedding k y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_FINITE_ADELIC_GL_SUBGROUP] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ADELE_GL2_GROUP_FRAME_EMBEDDINGS) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  SUBGOAL_THEN
   `(g0:rsab_ad^2^2) = finite_gl_embedding k (ring_matrix_map SND g0)`
  SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `g0:rsab_ad^2^2` o
      MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_FRAME_EQ_MUL)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM glid] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM glmul] THEN
  FIRST_ASSUM(MATCH_MP_TAC o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] GROUP_FRAME_COMM)) THEN
  ASM_SIMP_TAC[]);;

(* A rearrangement in a general linear group: an element e that commutes     *)
(* with g0 moves to the right end of n * ((h * e) * g0).                     *)

let RSAB_GL_MUL_SWAP = prove
 (`!(r:Q ring) (n:Q^N^N) h e g0.
        n IN group_carrier(general_linear_group r) /\
        h IN group_carrier(general_linear_group r) /\
        e IN group_carrier(general_linear_group r) /\
        g0 IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r e g0 = ring_matrix_mul r g0 e
        ==> ring_matrix_mul r n
             (ring_matrix_mul r (ring_matrix_mul r h e) g0) =
            ring_matrix_mul r
             (ring_matrix_mul r n (ring_matrix_mul r h g0)) e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (r:Q ring) (ring_matrix_mul r (h:Q^N^N) (e:Q^N^N))
      (g0:Q^N^N) =
    ring_matrix_mul r (ring_matrix_mul r h g0) e`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CBDSEL_GL_MUL_ASSOC];
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the Whittaker function of a convolution, as a function   *)
(* of the pair (x,y) of an adele and an element of GL2 of the infinite       *)
(* adeles: fa y * v(n(x) * ((h * embedding y) * g0)) * psi(-x).              *)
(* ------------------------------------------------------------------------- *)

let rsab_wker =
 `\p:rsab_ad#rsab_ia^2^2.
     (fa:rsab_ia^2^2->complex) (SND p) *
     (v:rsab_ad^2^2->complex)
     (ring_matrix_mul (adele_ring (k:A ring))
       (ring_mat2 (ring_1(adele_ring k)) (FST p) (ring_0(adele_ring k))
                  (ring_1(adele_ring k)))
       (ring_matrix_mul (adele_ring k)
         (ring_matrix_mul (adele_ring k) h (arch_gl_embedding k (SND p)))
         g0)) *
     standard_adelic_character k
      (ring_neg (adele_ring k)
        (ring_mul (adele_ring k) (ring_1(adele_ring k)) (FST p)))`;;

let RSAB_COMPOSE_FST = prove
 (`!(f:P->R) (top1:P topology) (tq2:Q topology) (top:R topology).
        continuous_map (top1,top) f
        ==> continuous_map (prod_topology top1 tq2,top) (\p. f(FST p))`,
  SIMP_TAC[CONTINUOUS_MAP_OF_FST]);;

let RSAB_WHITTAKER_KERNEL_CONTINUOUS =
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  let fst_tac f : tactic =
    MATCH_MP_TAC(REWRITE_RULE[] (ISPEC f RSAB_COMPOSE_FST)) in
  prove
 (list_mk_forall(
   [`k:A ring`; `v:rsab_ad^2^2->complex`; `fa:rsab_ia^2^2->complex`;
    `h:rsab_ad^2^2`; `g0:rsab_ad^2^2`],
   mk_imp(
    `number_field (k:A ring) /\
     continuous_map
      (general_linear_topology (adele_ring k) (adele_topology k),
       euclidean) (v:rsab_ad^2^2->complex) /\
     continuous_map
      (general_linear_topology (infinite_adele_ring k)
         (infinite_adele_topology k),euclidean)
      (fa:rsab_ia^2^2->complex) /\
     (h:rsab_ad^2^2) IN group_carrier(general_linear_group(adele_ring k)) /\
     (g0:rsab_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`,
    mk_comb(
     `continuous_map
       (prod_topology (adele_topology (k:A ring))
         (general_linear_topology (infinite_adele_ring k)
            (infinite_adele_topology k)),
        euclidean):(rsab_ad#rsab_ia^2^2->complex)->bool`,rsab_wker))),
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSAB_GA_TOPOLOGICAL_GROUP) THEN
  REWRITE_TAC[GSYM glmul] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[CONTINUOUS_MAP_OF_SND]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`prod_topology (adele_topology (k:A ring))
        (general_linear_topology (infinite_adele_ring k)
           (infinite_adele_topology k)):
       (rsab_ad#rsab_ia^2^2)topology`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
       (rsab_ad^2^2)topology`;
      `euclidean:(complex)topology`;
      `\p:rsab_ad#rsab_ia^2^2.
          group_mul (general_linear_group(adele_ring (k:A ring)))
           (ring_mat2 (ring_1(adele_ring k)) (FST p) (ring_0(adele_ring k))
                      (ring_1(adele_ring k)))
           (group_mul (general_linear_group(adele_ring k))
             (group_mul (general_linear_group(adele_ring k)) h
               (arch_gl_embedding k (SND p)))
             (g0:rsab_ad^2^2))`;
      `v:rsab_ad^2^2->complex`] CONTINUOUS_MAP_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [fst_tac
       `\x:rsab_ad. ring_mat2 (ring_1(adele_ring (k:A ring))) x
                      (ring_0(adele_ring k)) (ring_1(adele_ring k))` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_ADELE_UNIPOTENT_GL2];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST;
                    TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                    CONTINUOUS_MAP_OF_SND] THEN
    ASM_SIMP_TAC[RSAB_EMBED_CONTINUOUS; ETA_AX];
    ALL_TAC] THEN
  fst_tac
   `\x:rsab_ad.
       standard_adelic_character (k:A ring)
        (ring_neg (adele_ring k)
          (ring_mul (adele_ring k) (ring_1(adele_ring k)) x))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `\gx:rsab_ad^2^2. Cx(&1)`; `ring_1(adele_ring (k:A ring))`;
    `ring_matrix_1 (adele_ring (k:A ring)):rsab_ad^2^2`]
   RSWA_INTEGRAND_CONTINUOUS) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV; RING_1;
                  RSAB_ONE_IN_GL; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* THE CONVOLUTION IDENTITY of the Whittaker function: if a test factor fa   *)
(* acts on a continuous function v by convolution through the scalar c, it   *)
(* acts in the same way on h |-> W(v, h * g0), cut off to GL2 of the adeles, *)
(* for g0 in the finite adelic group (Fubini; g0 commutes with the embedded  *)
(* archimedean group).                                                       *)
(* ------------------------------------------------------------------------- *)

let RSAB_WHITTAKER_CONV =
  let fubini_tac (tac1:tactic) (tac2:tactic) : thm_tactic =
    fun fub (asl,w) ->
      let fr = rand(concl fub) and gl = lhand w in
      (SUBGOAL_THEN (mk_eq(gl,fr)) SUBST1_TAC THENL
        [tac1; SUBST1_TAC(SYM fub) THEN tac2]) (asl,w) in
  let nx =
   `ring_mat2 (ring_1(adele_ring (k:A ring))) (x:rsab_ad)
              (ring_0(adele_ring k)) (ring_1(adele_ring k)):rsab_ad^2^2` in
  let px = mk_comb(mk_comb(
    `ring_matrix_mul (adele_ring (k:A ring)):
     rsab_ad^2^2->rsab_ad^2^2->rsab_ad^2^2`,nx),
    `ring_matrix_mul (adele_ring (k:A ring)) (h:rsab_ad^2^2)
       (g0:rsab_ad^2^2)`) in
  let mid = mk_binop `( * ):complex->complex->complex`
   `standard_adelic_character (k:A ring)
     (ring_neg (adele_ring k)
       (ring_mul (adele_ring k) (ring_1(adele_ring k)) (x:rsab_ad)))`
   (mk_binop `( * ):complex->complex->complex` `c:complex`
     (mk_comb(`v:rsab_ad^2^2->complex`,px))) in
  prove
 (`!(k:A ring) (v:rsab_ad^2^2->complex) (fa:rsab_ia^2^2->complex) c g0.
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) v /\
        is_arch_test_factor k fa /\
        cbd_arch_conv k fa v = (\gx. c * v gx) /\
        g0 IN finite_adelic_gl_subgroup k
        ==> cbd_arch_conv k fa
             (\h. if h IN group_carrier(general_linear_group(adele_ring k))
                  then cbd_whittaker k v
                        (ring_matrix_mul (adele_ring k) h g0)
                  else Cx(&0)) =
            (\h. c * (if h IN group_carrier
                               (general_linear_group(adele_ring k))
                      then cbd_whittaker k v
                            (ring_matrix_mul (adele_ring k) h g0)
                      else Cx(&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `h:rsab_ad^2^2` THEN
  ASM_CASES_TAC
   `(h:rsab_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`
  THENL
   [ALL_TAC; ASM_REWRITE_TAC[cbd_arch_conv; COMPLEX_MUL_RZERO]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CR_ARCH_HAAR_GL2_CARRIER) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP IS_ARCH_TEST_FACTOR_CONTINUOUS_COMPACT_SUPPORT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c2:rsab_ia^2^2->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_ADELIC_GL_SUBGROUP]) THEN
  SUBGOAL_THEN
   `!y:rsab_ia^2^2.
        y IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> ring_matrix_mul (adele_ring (k:A ring))
              (arch_gl_embedding k y) g0 =
            ring_matrix_mul (adele_ring k) g0 (arch_gl_embedding k y)`
  (LABEL_TAC "comm") THENL [ASM_SIMP_TAC[RSAB_FIN_COMMUTE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RSWA_BOX_MEASURE) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `k1:rsab_ad->bool` STRIP_ASSUME_TAC)
                    (LABEL_TAC "opn")))) THEN
  MP_TAC(ISPECL
   [`adele_topology (k:A ring)`; `cbd_box_measure (k:A ring)`;
    `k1:rsab_ad->bool`;
    `general_linear_group(infinite_adele_ring (k:A ring)):
     (rsab_ia^2^2)group`;
    `general_linear_topology (infinite_adele_ring (k:A ring))
       (infinite_adele_topology k):(rsab_ia^2^2)topology`;
    `arch_haar_gl2 (k:A ring)`; `c2:rsab_ia^2^2->bool`; rsab_wker]
   MEASURE_INTEGRAL_FUBINI_COMPACT_HAAR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_ADELE_TOPOLOGY; SPM_K3_GL_SC;
                 TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
                 COMPLEX_MUL_LZERO] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN X_GEN_TAC `u:rsab_ad->bool` THEN
      DISCH_THEN(X_CHOOSE_THEN `t:rsab_ad->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      REMOVE_THEN "opn" (MP_TAC o SPEC `t:rsab_ad->bool`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC[];
      MATCH_MP_TAC RSAB_WHITTAKER_KERNEL_CONTINUOUS THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[]] THEN
  DISCH_THEN(fubini_tac
   (* the convolution of the Whittaker function is the second integral *)
   (ASM_REWRITE_TAC[cbd_arch_conv] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:rsab_ia^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; CBDSEL_EMBED_IN_GL] THEN
    REWRITE_TAC[cbd_whittaker; whittaker_coefficient;
                MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM)
   (* the first integral is c times the Whittaker function *)
   (ASM_REWRITE_TAC[cbd_whittaker; whittaker_coefficient;
                    GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN
    X_GEN_TAC `x:rsab_ad` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:rsab_ad) IN ring_carrier(adele_ring (k:A ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RSWA_BOX_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_comb(mk_comb(`(IN):rsab_ad^2^2->(rsab_ad^2^2->bool)->bool`,nx),
        `group_carrier(general_linear_group(adele_ring (k:A ring))):
         rsab_ad^2^2->bool`))
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS mid THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
    UNDISCH_TAC
     `cbd_arch_conv (k:A ring) fa (v:rsab_ad^2^2->complex) =
      (\gx. c * v gx)` THEN
    DISCH_THEN(MP_TAC o C AP_THM px) THEN
    ASM_SIMP_TAC[cbd_arch_conv; GENERAL_LINEAR_GROUP_MUL_IN] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON_CARRIER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:rsab_ia^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; nx; `h:rsab_ad^2^2`;
      `arch_gl_embedding (k:A ring) (y:rsab_ia^2^2)`; `g0:rsab_ad^2^2`]
     RSAB_GL_MUL_SWAP) THEN
    ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING)));;

(* The same function is continuous on GL2 of the adeles when the Whittaker   *)
(* function is.                                                              *)

let RSAB_WHITTAKER_TRANSLATE_CONTINUOUS =
  let glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  prove
 (`!(k:A ring) (wf:rsab_ad^2^2->complex) g0.
        number_field k /\
        continuous_map
         (general_linear_topology (adele_ring k) (adele_topology k),
          euclidean) wf /\
        g0 IN group_carrier(general_linear_group(adele_ring k))
        ==> continuous_map
             (general_linear_topology (adele_ring k) (adele_topology k),
              euclidean)
             (\h. if h IN group_carrier(general_linear_group(adele_ring k))
                  then wf(ring_matrix_mul (adele_ring k) h g0)
                  else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RSAB_GA_TOPOLOGICAL_GROUP) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\h:rsab_ad^2^2.
       (wf:rsab_ad^2^2->complex)
       (group_mul (general_linear_group(adele_ring (k:A ring))) h g0)` THEN
  CONJ_TAC THENL
   [SIMP_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; glmul]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     (rsab_ad^2^2)topology`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     (rsab_ad^2^2)topology`;
    `euclidean:(complex)topology`;
    `\h:rsab_ad^2^2.
        group_mul (general_linear_group(adele_ring (k:A ring))) h g0`;
    `wf:rsab_ad^2^2->complex`] CONTINUOUS_MAP_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);;

(* ========================================================================= *)
(* GL2 of the infinite adeles of a field without real places as the product  *)
(* of the groups GL2(C) over the places: the matrix PE k x with component    *)
(* x w at each place w (entry by entry: the value at the embedding of the    *)
(* place is the entry of x w, at the conjugate embedding its conjugate).     *)
(* ========================================================================= *)

(* The entry (i0,j0) of PE k x and PE k x itself (terms with the free        *)
(* variables k, x, i0, j0).                                                  *)

let rsab_pent =
 `RESTRICTION (complex_embeddings (k:A ring))
   (\h:A->complex.
       if infinite_place_embedding k (\t. norm(h t)) = h
       then ((x:(A->real)->complex^2^2) (\t. norm(h t)))$i0$j0
       else cnj((x (\t. norm(h t)))$i0$j0))`;;

let rsab_pe =
  let ent i j =
    vsubst [mk_small_numeral i,`i0:num`; mk_small_numeral j,`j0:num`]
           rsab_pent in
  list_mk_comb(`ring_mat2:rsab_ia->rsab_ia->rsab_ia->rsab_ia->rsab_ia^2^2`,
               [ent 1 1; ent 1 2; ent 2 1; ent 2 2]);;

let rsab_pe_at (xt:term) = vsubst [xt,`x:(A->real)->complex^2^2`] rsab_pe;;

let rsab_cmp (y:term) (w:term) =
  rsab_tm(list_mk_comb(
    `cmp:(A)ring->(A->real)->rsab_ia^2^2->complex^2^2`,
    [`k:A ring`; w; y]));;

let rsab_in_ginf (y:term) =
  mk_comb(mk_comb(`(IN):rsab_ia^2^2->(rsab_ia^2^2->bool)->bool`,y),
   `group_carrier(general_linear_group(infinite_adele_ring (k:A ring))):
    rsab_ia^2^2->bool`);;

let rsab_inf_mul (a:term) (b:term) =
  mk_comb(mk_comb(
   `ring_matrix_mul (infinite_adele_ring (k:A ring)):
    rsab_ia^2^2->rsab_ia^2^2->rsab_ia^2^2`,a),b);;

let RSAB_PENT_IN_RING = prove
 (list_mk_forall(
   [`k:A ring`; `x:(A->real)->complex^2^2`; `i0:num`; `j0:num`],
   mk_imp(`real_infinite_places (k:A ring) = {}`,
    mk_comb(mk_comb(`(IN):rsab_ia->(rsab_ia->bool)->bool`,rsab_pent),
            `ring_carrier(infinite_adele_ring (k:A ring))`))),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[RESTRICTION_IN_INFINITE_ADELES] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP NORM_CONJUGATE_EMBEDDING th]) THEN
  SUBGOAL_THEN
   `~(RESTRICTION (ring_carrier (k:A ring)) (cnj o (s:A->complex)) = s) /\
    ~(s = RESTRICTION (ring_carrier k) (cnj o s))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!a b:A->complex. ~(a = b) ==> ~(a = b) /\ ~(b = a)`) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
      IN_REAL_INFINITE_PLACES_NORM) THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ; NOT_IN_EMPTY];
    ALL_TAC] THEN
  FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC o
    MATCH_MP INFINITE_PLACE_EMBEDDING_CASES) THEN
  ASM_REWRITE_TAC[CNJ_CNJ]);;

let RSAB_PENT_EVAL = prove
 (list_mk_forall(
   [`k:A ring`; `x:(A->real)->complex^2^2`; `i0:num`; `j0:num`;
    `s:A->complex`],
   mk_imp(`(s:A->complex) IN complex_embeddings (k:A ring)`,
    mk_eq(mk_comb(rsab_pent,`s:A->complex`),
     `if infinite_place_embedding (k:A ring) (\t. norm((s:A->complex) t)) = s
      then ((x:(A->real)->complex^2^2) (\t. norm(s t)))$i0$j0
      else cnj((x (\t. norm(s t)))$i0$j0)`))),
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION]);;

(* The determinant and the unit laws of complex matrices of size 2.          *)

let RSAB_CDET = prove
 (`!m:complex^2^2.
        ring_matrix_det complex_ring m = m$1$1 * m$2$2 - m$1$2 * m$2$1`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2]);;

let RSAB_CMUL_ID = prove
 (`(!m:complex^2^2.
        ring_matrix_mul complex_ring
         (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) m = m) /\
   (!m:complex^2^2.
        ring_matrix_mul complex_ring m
         (ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))) = m)`,
  CONJ_TAC THEN GEN_TAC THEN
  SUBST1_TAC(ISPEC `m:complex^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ;
              RING_MAT2_COMPONENT] THEN
  CONV_TAC COMPLEX_RING);;

(* PE k x has the component x w at every place w, and it is invertible when  *)
(* all the x w are.                                                          *)

let RSAB_PE_COMP = prove
 (list_mk_forall([`k:A ring`; `x:(A->real)->complex^2^2`; `w:A->real`],
   mk_imp(`(w:A->real) IN infinite_places (k:A ring)`,
    mk_eq(rsab_cmp rsab_pe `w:A->real`,
          `(x:(A->real)->complex^2^2) w`))),
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
  ASM_SIMP_TAC[RING_MAT2_COMPONENT; RSAB_PENT_EVAL; GSYM RING_MAT2_EXPAND]);;

let RSAB_PE_IN_GL = prove
 (list_mk_forall([`k:A ring`; `x:(A->real)->complex^2^2`],
   mk_imp(
    `real_infinite_places (k:A ring) = {} /\
     (!j. j IN infinite_places k
          ==> ~(ring_matrix_det complex_ring
                 ((x:(A->real)->complex^2^2) j) = Cx(&0)))`,
    rsab_in_ginf rsab_pe)),
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE; RING_MATRIX_MAT2] THEN
  ASM_SIMP_TAC[RSAB_PENT_IN_RING] THEN
  REWRITE_TAC[INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2; RING_MAT2_COMPONENT;
              COMPLEX_RING_MATRIX_DET_MAT2] THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RSAB_PENT_EVAL] THEN
  SUBGOAL_THEN
   `~(ring_matrix_det complex_ring
       ((x:(A->real)->complex^2^2) (\t. norm((s:A->complex) t))) = Cx(&0))`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[infinite_places; IN_IMAGE] THEN
    EXISTS_TAC `s:A->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RSAB_CDET] THEN COND_CASES_TAC THEN
  REWRITE_TAC[GSYM CNJ_MUL; GSYM CNJ_SUB; CNJ_EQ_0]);;

(* PE k x depends only on the values of x at the places.                     *)

let RSAB_PE_CONG = prove
 (list_mk_forall(
   [`k:A ring`; `x:(A->real)->complex^2^2`; `y:(A->real)->complex^2^2`],
   mk_imp(
    `!j. j IN infinite_places (k:A ring)
         ==> (x:(A->real)->complex^2^2) j = y j`,
    mk_eq(rsab_pe,rsab_pe_at `y:(A->real)->complex^2^2`))),
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MAT2_EQ; RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:(A->real)->complex^2^2) (\t. norm((h:A->complex) t)) =
    y (\t. norm(h t))`
  (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[infinite_places; IN_IMAGE] THEN
  EXISTS_TAC `h:A->complex` THEN ASM_REWRITE_TAC[]);;

(* Two elements of GL2 of the infinite adeles with the same components at    *)
(* all the places are equal.                                                 *)

let RSAB_COMP_EXT =
  let glid = el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)
  and glmul = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
  let ai =
   `group_inv (general_linear_group(infinite_adele_ring (k:A ring)))
      (a:rsab_ia^2^2)` in
  prove
 (list_mk_forall([`k:A ring`; `a:rsab_ia^2^2`; `b:rsab_ia^2^2`],
   mk_imp(list_mk_conj
    [rsab_in_ginf `a:rsab_ia^2^2`; rsab_in_ginf `b:rsab_ia^2^2`;
     mk_forall(`w:A->real`,mk_imp(
       `(w:A->real) IN infinite_places (k:A ring)`,
       mk_eq(rsab_cmp `a:rsab_ia^2^2` `w:A->real`,
             rsab_cmp `b:rsab_ia^2^2` `w:A->real`)))],
    `(a:rsab_ia^2^2) = b`)),
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN (rsab_in_ginf ai) ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj
     (map (fun t -> mk_comb(
        `ring_matrix (infinite_adele_ring (k:A ring)):rsab_ia^2^2->bool`,t))
      [`a:rsab_ia^2^2`; `b:rsab_ia^2^2`; ai]))
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(rsab_inf_mul ai `a:rsab_ia^2^2`,
      `ring_matrix_1 (infinite_adele_ring (k:A ring)):rsab_ia^2^2`))
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM glmul; GSYM glid] THEN ASM_SIMP_TAC[GROUP_MUL_LINV];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; rsab_inf_mul ai `b:rsab_ia^2^2`]
    CBDSEL_COMP_ALL_ONE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN]; ALL_TAC] THEN
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CBDSEL_COMP_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:A->real` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`k:A ring`; `w:A->real`; ai; `a:rsab_ia^2^2`]
      CBDSEL_COMP_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CBDSEL_COMP_ONE];
    REWRITE_TAC[GSYM glmul; GSYM glid] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group(infinite_adele_ring (k:A ring)):
       (rsab_ia^2^2)group`; ai; `b:rsab_ia^2^2`] GROUP_LINV_EQ) THEN
    ASM_SIMP_TAC[GROUP_INV_INV]]);;

(* ------------------------------------------------------------------------- *)
(* Peeling off the component at a place i: if x1 agrees with x at the other  *)
(* places and is 1 at i, then PE k x = PE k x1 * J i (x i), and PE k x1 is   *)
(* trivial at i (so it commutes with the inclusions at i).                   *)
(* ------------------------------------------------------------------------- *)

let RSAB_PE_PEEL =
  let x1 = `x1:(A->real)->complex^2^2` in
  let pe1 = rsab_pe_at x1
  and ji = `arch_inf_gl_incl_at (k:A ring) i
              ((x:(A->real)->complex^2^2) i)` in
  prove
 (list_mk_forall(
   [`k:A ring`; `x:(A->real)->complex^2^2`; x1; `i:A->real`],
   mk_imp(
    `real_infinite_places (k:A ring) = {} /\
     (i:A->real) IN infinite_places k /\
     (!j. j IN infinite_places k
          ==> ~(ring_matrix_det complex_ring
                 ((x:(A->real)->complex^2^2) j) = Cx(&0))) /\
     (!j. j IN infinite_places k
          ==> (x1:(A->real)->complex^2^2) j =
              if j = i then ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))
              else x j)`,
    list_mk_conj
     [rsab_in_ginf pe1;
      mk_eq(rsab_cmp pe1 `i:A->real`,
            `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`);
      mk_eq(rsab_pe,rsab_inf_mul pe1 ji)])),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((i:A->real) IN real_infinite_places (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN infinite_places (k:A ring)
        ==> ~(ring_matrix_det complex_ring
               ((x1:(A->real)->complex^2^2) j) = Cx(&0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:A->real` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(rsab_in_ginf rsab_pe,rsab_in_ginf pe1))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RSAB_PE_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (rsab_in_ginf ji) ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RSAB_PE_COMP]; ALL_TAC] THEN
  MATCH_MP_TAC RSAB_COMP_EXT THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `w:A->real`; pe1; ji] CBDSEL_COMP_MUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RSAB_PE_COMP] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[CBDSEL_COMP_INCL; RSAB_CMUL_ID];
    ASM_SIMP_TAC[CBDSEL_COMP_INCL_OTHER; RSAB_CMUL_ID]]);;

(* The embedded PE k x1 commutes with the inclusions at the place i.         *)

let RSAB_EMBED_INCL_COMMUTE = prove
 (list_mk_forall([`k:A ring`; `xb:rsab_ia^2^2`; `i:A->real`; `m:complex^2^2`],
   mk_imp(list_mk_conj
    [`number_field (k:A ring)`;
     `(i:A->real) IN infinite_places (k:A ring)`;
     `~((i:A->real) IN real_infinite_places (k:A ring))`;
     rsab_in_ginf `xb:rsab_ia^2^2`;
     mk_eq(rsab_cmp `xb:rsab_ia^2^2` `i:A->real`,
           `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`);
     `~(ring_matrix_det complex_ring (m:complex^2^2) = Cx(&0))`],
    `ring_matrix_mul (adele_ring (k:A ring))
       (arch_gl_embedding k (xb:rsab_ia^2^2)) (arch_gl_incl_at k i m) =
     ring_matrix_mul (adele_ring k)
       (arch_gl_incl_at k i m) (arch_gl_embedding k xb)`)),
  REPEAT STRIP_TAC THEN REWRITE_TAC[CRK_ARCH_GL_INCL_EMBED] THEN
  SUBGOAL_THEN (rsab_in_ginf `arch_inf_gl_incl_at (k:A ring) i m`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CBDSEL_EMBED_MUL] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(SPECL [`k:A ring`; `i:A->real`; `m:complex^2^2`; `xb:rsab_ia^2^2`]
    CBDSEL_INCL_COMMUTE) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The inclusions at a complex place of the unipotent, the central and the   *)
(* unitary matrices of GL2(C) as matrices over the adeles, and the laws of   *)
(* the Whittaker function under them.                                        *)
(* ========================================================================= *)

(* The adele with u at the embedding of w, cnj u at the conjugate embedding  *)
(* and 0 elsewhere (the form of STANDARD_ADELIC_CHARACTER_COMPLEX_           *)
(* EMBEDDING), and the idele with z, cnj z there and 1 elsewhere.            *)

let rsab_uadele =
 `(RESTRICTION (complex_embeddings (k:A ring))
    (\h:A->complex.
        if h = infinite_place_embedding k w then (u:complex)
        else if h = RESTRICTION (ring_carrier k)
                      (cnj o infinite_place_embedding k w)
        then cnj u else Cx(&0)),
   ring_0(finite_adele_ring(ring_of_integers k))):rsab_ad`;;

let rsab_zadele =
 `(RESTRICTION (complex_embeddings (k:A ring))
    (\h:A->complex.
        if h = infinite_place_embedding k w then (z:complex)
        else if h = RESTRICTION (ring_carrier k)
                      (cnj o infinite_place_embedding k w)
        then cnj z else Cx(&1)),
   ring_1(finite_adele_ring(ring_of_integers k))):rsab_ad`;;

let rsab_mat2 a b c d =
  list_mk_comb(`ring_mat2:rsab_ad->rsab_ad->rsab_ad->rsab_ad->rsab_ad^2^2`,
               [a; b; c; d]);;

let rsab_a0 = `ring_0(adele_ring (k:A ring))`
and rsab_a1 = `ring_1(adele_ring (k:A ring))`;;

let RSAB_INCL_UNIPOTENT = prove
 (list_mk_forall([`k:A ring`; `w:A->real`; `u:complex`],
   mk_eq(`arch_gl_incl_at (k:A ring) w
           (ring_mat2 (Cx(&1)) u (Cx(&0)) (Cx(&1)))`,
         rsab_mat2 rsab_a1 rsab_uadele rsab_a0 rsab_a1)),
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_gl_incl_at] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; adele_ring; PROD_RING;
              INFINITE_ADELE_RING; ARITH_EQ; CNJ_CX; COND_ID; PAIR_EQ]);;

let RSAB_INCL_SCALAR = prove
 (list_mk_forall([`k:A ring`; `w:A->real`; `z:complex`],
   mk_eq(`arch_gl_incl_at (k:A ring) w
           (ring_mat2 z (Cx(&0)) (Cx(&0)) z)`,
         rsab_mat2 rsab_zadele rsab_a0 rsab_a0 rsab_zadele)),
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_gl_incl_at] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; adele_ring; PROD_RING;
              INFINITE_ADELE_RING; ARITH_EQ; CNJ_CX; COND_ID; PAIR_EQ]);;

(* The adele is in the ring; the idele is a unit with finite part 1.         *)

let RSAB_UADELE = prove
 (list_mk_forall([`k:A ring`; `w:A->real`; `u:complex`],
   mk_imp(
    `(w:A->real) IN infinite_places (k:A ring) /\
     ~(w IN real_infinite_places k)`,
    mk_comb(mk_comb(`(IN):rsab_ad->(rsab_ad->bool)->bool`,rsab_uadele),
            `ring_carrier(adele_ring (k:A ring))`))),
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `ring_mat2 (Cx(&1)) u (Cx(&0)) (Cx(&1))`]
   CBDSEL_INCL_IN_GL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; RSAB_INCL_UNIPOTENT;
                  IN_GENERAL_LINEAR_GROUP; RING_MATRIX_MAT2] THEN
  ANTS_TAC THENL [CONV_TAC COMPLEX_RING; SIMP_TAC[]]);;

let RSAB_ZADELE = prove
 (list_mk_forall([`k:A ring`; `w:A->real`; `z:complex`],
   mk_imp(
    `(w:A->real) IN infinite_places (k:A ring) /\
     ~(w IN real_infinite_places k) /\ ~(z = Cx(&0))`,
    mk_conj(
     mk_comb(`ring_unit (adele_ring (k:A ring))`,rsab_zadele),
     mk_eq(mk_comb(`SND:rsab_ad->
                    (A->bool)->(num->A->bool)#(num->A->bool)->bool`,
                   rsab_zadele),
           `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`)))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SND] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `ring_mat2 z (Cx(&0)) (Cx(&0)) z`]
   CBDSEL_INCL_IN_GL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; RSAB_INCL_SCALAR;
                  IN_GENERAL_LINEAR_GROUP; RING_MATRIX_MAT2] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_UNIT_PROD_RING;
              RING_UNIT_1; RING_UNIT_INFINITE_ADELE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_EQ_0]) THEN
  CONV_TAC COMPLEX_RING);;

(* The inclusion of a row isometry has row isometries at all embeddings.     *)

let RSAB_INCL_ROW_ISOMETRY = prove
 (`!(k:A ring) w (y:complex^2^2).
        w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
        complex_row_isometry y
        ==> arch_inf_gl_incl_at k w y IN
            group_carrier(general_linear_group(infinite_adele_ring k)) /\
            !e. e IN complex_embeddings k
                ==> complex_row_isometry
                     ((lambda i j. ((arch_inf_gl_incl_at k w y)$i$j) e)
                      :complex^2^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `complex_row_isometry (y:complex^2^2)` THEN
    REWRITE_TAC[complex_row_isometry] THEN
    MESON_TAC[COMPLEX_NORM_0; REAL_ARITH `~(&0 = &1)`];
    ALL_TAC] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. ((arch_inf_gl_incl_at (k:A ring) w y)$i$j) e):complex^2^2) =
    if e = infinite_place_embedding k w then y
    else if e = RESTRICTION (ring_carrier k)
                  (cnj o infinite_place_embedding k w)
    then (lambda i j. cnj(y$i$j))
    else ring_matrix_1 complex_ring`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             ARCH_INF_GL_INCL_AT_ENTRY] THEN
    ASM_REWRITE_TAC[RESTRICTION; ARITH_EQ] THEN
    REPEAT(COND_CASES_TAC THEN
           ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH;
                        RING_MATRIX_1_COMPONENT; COMPLEX_RING_CLAUSES]);
    REPEAT(COND_CASES_TAC THEN
           ASM_SIMP_TAC[COMPLEX_ROW_ISOMETRY_1;
                        CR_ADELIC_COMPLEX_ROW_ISOMETRY_CNJ])]);;

(* ------------------------------------------------------------------------- *)
(* The Whittaker function of a member of a spherical class space is right    *)
(* invariant under the unitary groups at infinity (RS_MEMBER_SPHERICAL and   *)
(* RS_WHITTAKER_TRANSLATE).                                                  *)
(* ------------------------------------------------------------------------- *)

let RSAB_WHITTAKER_UNITARY = prove
 (`!(k:A ring) alpha beta s0 xc U s N a b chi ac f (gx:rsab_ad^2^2) y.
        number_field k /\ real_infinite_places k = {} /\
        is_slab_fundamental_domain k alpha beta s0 /\ hecke_character k xc /\
        cbd_level k s U /\
        cbd_table_spherical k (cbd_ktypes k) ((N,a,b),chi,ac) /\
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) ((N,a,b),chi,ac) /\
        gx IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(infinite_adele_ring k)) /\
        (!e. e IN complex_embeddings k
             ==> complex_row_isometry ((lambda i j. (y$i$j) e):complex^2^2))
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k) gx (arch_gl_embedding k y)) =
            cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:rsab_ad^2^2->complex`; `gx:rsab_ad^2^2`;
    `arch_gl_embedding (k:A ring) (y:rsab_ia^2^2)`]
   RS_WHITTAKER_TRANSLATE) THEN
  ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `hx:rsab_ad^2^2` THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC RS_MEMBER_SPHERICAL THEN
    RSAB_EXISTS_TAC
     ["alpha"; "beta"; "s0"; "xc"; "U"; "s"; "N"; "a"; "b"; "chi"; "ac"] THEN
    ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The laws under the unipotent and the central matrices at a complex place  *)
(* (RS_WHITTAKER_UNIPOTENT with the value of the standard character, which   *)
(* gives kap = Cx(&4 * pi); RS_WHITTAKER_CENTRE).                            *)
(* ------------------------------------------------------------------------- *)

let RSAB_WHITTAKER_UNIPOTENT_PLACE = prove
 (`!(k:A ring) alpha beta s0 xc U s chis tb f w u (gx:rsab_ad^2^2).
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        f IN cbd_class_space k s0 xc U s chis tb /\
        w IN infinite_places k /\ ~(w IN real_infinite_places k) /\
        gx IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_whittaker k f
             (ring_matrix_mul (adele_ring k)
               (arch_gl_incl_at k w (ring_mat2 (Cx(&1)) u (Cx(&0)) (Cx(&1))))
               gx) =
            cexp(ii * Cx(Re(Cx(&4 * pi) * u))) * cbd_whittaker k f gx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RSAB_INCL_UNIPOTENT] THEN
  RSAB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"]
   RS_WHITTAKER_UNIPOTENT
   (MP_TAC o SPECL [rsab_uadele; `gx:rsab_ad^2^2`]) THEN
  ASM_SIMP_TAC[RSAB_UADELE] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `infinite_place_embedding (k:A ring) w`; `u:complex`]
   STANDARD_ADELIC_CHARACTER_COMPLEX_EMBEDDING) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`]
    COMPLEX_INFINITE_PLACE_EMBEDDING_CNJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RE_MUL_CX; CX_MUL] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let RSAB_WHITTAKER_CENTRE_PLACE = prove
 (list_mk_forall(
   map (fun n -> find (fun v -> fst(dest_var v) = n)
     (frees
       `number_field (k:A ring) /\
        is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ cbd_level k s U /\
        (f:rsab_ad^2^2->complex) IN cbd_class_space k s0 xc U s chis tb /\
        (w:A->real) IN infinite_places k /\ ~(z = Cx(&0)) /\
        (gx:rsab_ad^2^2) IN
        group_carrier(general_linear_group(adele_ring k))`))
    ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"; "w";
     "z"; "gx"],
   mk_imp(
    `number_field (k:A ring) /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s U /\
     (f:rsab_ad^2^2->complex) IN cbd_class_space k s0 xc U s chis tb /\
     (w:A->real) IN infinite_places k /\ ~(w IN real_infinite_places k) /\
     ~(z = Cx(&0)) /\
     (gx:rsab_ad^2^2) IN group_carrier(general_linear_group(adele_ring k))`,
    mk_eq(
     `cbd_whittaker (k:A ring) (f:rsab_ad^2^2->complex)
       (ring_matrix_mul (adele_ring k)
         (arch_gl_incl_at k w (ring_mat2 z (Cx(&0)) (Cx(&0)) z)) gx)`,
     mk_binop `( * ):complex->complex->complex`
      (mk_comb(`xc:rsab_ad->complex`,rsab_zadele))
      `cbd_whittaker (k:A ring) (f:rsab_ad^2^2->complex) gx`))),
  REPEAT STRIP_TAC THEN REWRITE_TAC[RSAB_INCL_SCALAR] THEN
  RSAB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "chis"; "tb"; "f"]
   RS_WHITTAKER_CENTRE
   (MP_TAC o SPECL [rsab_zadele; `gx:rsab_ad^2^2`]) THEN
  ASM_SIMP_TAC[RSAB_ZADELE]);;

(* ------------------------------------------------------------------------- *)
(* Rearrangements in a general linear group: a factor a that commutes with   *)
(* hb moves to the left end, and a factor c that commutes with g0 to the     *)
(* right end.                                                                *)
(* ------------------------------------------------------------------------- *)

let RSAB_PULL_LEFT = prove
 (`!(r:Q ring) (hb:Q^N^N) a b g0.
        hb IN group_carrier(general_linear_group r) /\
        a IN group_carrier(general_linear_group r) /\
        b IN group_carrier(general_linear_group r) /\
        g0 IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r hb a = ring_matrix_mul r a hb
        ==> ring_matrix_mul r
             (ring_matrix_mul r hb (ring_matrix_mul r a b)) g0 =
            ring_matrix_mul r a
             (ring_matrix_mul r (ring_matrix_mul r hb b) g0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_mul (r:Q ring) (hb:Q^N^N)
      (ring_matrix_mul r (a:Q^N^N) (b:Q^N^N)) =
    ring_matrix_mul r a (ring_matrix_mul r hb b)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_ASSOC];
    MATCH_MP_TAC CBDSEL_GL_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN]]);;

let RSAB_PULL_BOTH = prove
 (`!(r:Q ring) (hb:Q^N^N) a b c g0.
        hb IN group_carrier(general_linear_group r) /\
        a IN group_carrier(general_linear_group r) /\
        b IN group_carrier(general_linear_group r) /\
        c IN group_carrier(general_linear_group r) /\
        g0 IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r hb a = ring_matrix_mul r a hb /\
        ring_matrix_mul r c g0 = ring_matrix_mul r g0 c
        ==> ring_matrix_mul r
             (ring_matrix_mul r hb
               (ring_matrix_mul r (ring_matrix_mul r a b) c)) g0 =
            ring_matrix_mul r
             (ring_matrix_mul r a
               (ring_matrix_mul r (ring_matrix_mul r hb b) g0)) c`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul (r:Q ring) (hb:Q^N^N)
     (ring_matrix_mul r
       (ring_matrix_mul r (ring_matrix_mul r (a:Q^N^N) (b:Q^N^N))
         (c:Q^N^N)) (g0:Q^N^N))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDSEL_GL_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:Q ring`; `hb:Q^N^N`;
    `ring_matrix_mul (r:Q ring) (a:Q^N^N) (b:Q^N^N)`;
    `c:Q^N^N`; `g0:Q^N^N`] RSAB_GL_MUL_SWAP) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN] THEN DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul (r:Q ring)
     (ring_matrix_mul r (hb:Q^N^N)
       (ring_matrix_mul r (a:Q^N^N) (b:Q^N^N))) (g0:Q^N^N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_MUL_ASSOC THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN];
    MATCH_MP_TAC RSAB_PULL_LEFT THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The hypotheses on one member of a spherical class space with Casimir      *)
(* eigenvalues lam and on g0, and the function                               *)
(*   Wg = \h. if h IN GL2(adeles) then W(f, h * g0) else 0                   *)
(* (terms with the free variables k, alpha, beta, s0, xc, U, s, N, a, b, ac, *)
(* lam, f, g0).                                                              *)
(* ------------------------------------------------------------------------- *)

let rsab_whyp =
 `number_field (k:A ring) /\ real_infinite_places k = {} /\
  is_slab_fundamental_domain k alpha beta s0 /\ hecke_character k xc /\
  cbd_level k s U /\
  cbd_table_spherical k (cbd_ktypes k)
    ((N,a,b),cbd_weight_type k (&0),ac) /\
  (!w fa. w IN infinite_places k /\ fa IN cbd_arch_algebra k (cbd_ktypes k)
          ==> ac(\x. if x IN group_carrier
                              (general_linear_group(infinite_adele_ring k))
                     then arch_left_casimir k w fa x else Cx(&0)) =
              lam w * ac fa) /\
  (f:rsab_ad^2^2->complex) IN
  cbd_class_space k s0 xc U s (cbd_ktypes k)
    ((N,a,b),cbd_weight_type k (&0),ac) /\
  (g0:rsab_ad^2^2) IN finite_adelic_gl_subgroup k`;;

let rsab_wvars =
  map (fun n -> find (fun v -> fst(dest_var v) = n) (frees rsab_whyp))
   ["k"; "alpha"; "beta"; "s0"; "xc"; "U"; "s"; "N"; "a"; "b"; "ac"; "lam";
    "f"; "g0"];;

let rsab_tb =
  rand(find_term (fun u ->
     is_comb u &&
     (try fst(dest_const(fst(strip_comb u))) = "cbd_table_spherical" &&
          length(snd(strip_comb u)) = 3
      with Failure _ -> false)) rsab_whyp);;

let rsab_wg =
 `\h:rsab_ad^2^2.
     if h IN group_carrier(general_linear_group(adele_ring (k:A ring)))
     then cbd_whittaker k (f:rsab_ad^2^2->complex)
           (ring_matrix_mul (adele_ring k) h g0)
     else Cx(&0)`;;

let RSAB_WG_FACTS = prove
 (list_mk_forall(rsab_wvars,mk_imp(rsab_whyp,mk_conj(
    mk_comb(
     `continuous_map
       (general_linear_topology (adele_ring (k:A ring)) (adele_topology k),
        euclidean):(rsab_ad^2^2->complex)->bool`,rsab_wg),
    mk_forall(`w:A->real`,mk_imp(
     `(w:A->real) IN infinite_places (k:A ring)`,
     mk_conj(
      mk_comb(`is_arch_smooth_at_complex (k:A ring) w`,rsab_wg),
      mk_forall(`gx:rsab_ad^2^2`,mk_imp(
       `(gx:rsab_ad^2^2) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))`,
       mk_eq(list_mk_comb(`arch_casimir_complex (k:A ring) w`,
                          [rsab_wg; `gx:rsab_ad^2^2`]),
        `(lam:(A->real)->complex) w *
         cbd_whittaker (k:A ring) (f:rsab_ad^2^2->complex)
          (ring_matrix_mul (adele_ring k) (gx:rsab_ad^2^2)
            (g0:rsab_ad^2^2))`))))))))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_ADELIC_GL_SUBGROUP]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RSAB_SPHERICAL_WITNESS) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa0:rsab_ia^2^2->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `is_arch_test_factor (k:A ring) fa0` ASSUME_TAC THENL
   [MATCH_MP_TAC RSAB_ALGEBRA_TEST_FACTOR THEN
    EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC RSAB_WHITTAKER_TRANSLATE_CONTINUOUS THEN
    ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC RS_WHITTAKER_CONTINUOUS THEN
    RSAB_EXISTS_TAC ["alpha"; "beta"; "s0"; "xc"; "U"; "s"] THEN
    MAP_EVERY EXISTS_TAC [`cbd_ktypes (k:A ring)`; rsab_tb] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   (mk_forall(`fa:rsab_ia^2^2->complex`,mk_imp(
     `(fa:rsab_ia^2^2->complex) IN
      cbd_arch_algebra (k:A ring) (cbd_ktypes k)`,
     mk_eq(list_mk_comb(`cbd_arch_conv (k:A ring)`,
             [`fa:rsab_ia^2^2->complex`; rsab_wg]),
      `\h:rsab_ad^2^2.
          (ac:(rsab_ia^2^2->complex)->complex) fa *
          (if h IN group_carrier(general_linear_group(adele_ring (k:A ring)))
           then cbd_whittaker k (f:rsab_ad^2^2->complex)
                 (ring_matrix_mul (adele_ring k) h g0)
           else Cx(&0))`))))
  ASSUME_TAC THENL
   [X_GEN_TAC `fa:rsab_ia^2^2->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `is_arch_test_factor (k:A ring) fa` ASSUME_TAC THENL
     [MATCH_MP_TAC RSAB_ALGEBRA_TEST_FACTOR THEN
      EXISTS_TAC `cbd_ktypes (k:A ring)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RSAB_WHITTAKER_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((w:A->real) IN real_infinite_places (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; `ac:(rsab_ia^2^2->complex)->complex`; rsab_wg;
    `fa0:rsab_ia^2^2->complex`; `(lam:(A->real)->complex) w`]
   RSAB_CASIMIR_EIGEN) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`; rsab_wg; `fa0:rsab_ia^2^2->complex`;
    `(ac:(rsab_ia^2^2->complex)->complex) fa0`]
   RSAB_EIGEN_SMOOTH_AT_COMPLEX) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The slice at a place i through a base point that is trivial at i:         *)
(*   wf = \m. if det m = 0 then 0 else W(f, (emb xb * incl_i m) * g0),       *)
(* and its laws: smooth, the unipotent law, the law under the centre and the *)
(* unitary group, the Casimir equation.                                      *)
(* ========================================================================= *)

let rsab_exb = `arch_gl_embedding (k:A ring) (xb:rsab_ia^2^2)`;;

let rsab_incl (c:term) = mk_comb(`arch_gl_incl_at (k:A ring) i`,c);;

let rsab_amul (a:term) (b:term) =
  mk_comb(mk_comb(
   `ring_matrix_mul (adele_ring (k:A ring)):
    rsab_ad^2^2->rsab_ad^2^2->rsab_ad^2^2`,a),b);;

let rsab_wf =
 `\m:complex^2^2.
     if ring_matrix_det complex_ring m = Cx(&0) then Cx(&0)
     else cbd_whittaker (k:A ring) (f:rsab_ad^2^2->complex)
           (ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k)
               (arch_gl_embedding k (xb:rsab_ia^2^2))
               (arch_gl_incl_at k i m))
             g0)`;;

let rsab_lhyp =
  mk_conj(rsab_whyp,list_mk_conj
   [`(i:A->real) IN infinite_places (k:A ring)`;
    rsab_in_ginf `xb:rsab_ia^2^2`;
    mk_eq(rsab_cmp `xb:rsab_ia^2^2` `i:A->real`,
          `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`)]);;

let rsab_lvars = rsab_wvars @ [`xb:rsab_ia^2^2`; `i:A->real`];;

(* The start of the four proofs: the hypotheses, the place is complex, g0    *)
(* is in GL2 of the adeles, and the facts on Wg at the place i.              *)

let RSAB_LOCAL_START_TAC : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((i:A->real) IN real_infinite_places (k:A ring))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_FINITE_ADELIC_GL_SUBGROUP]) THEN
  MP_TAC(SPECL rsab_wvars RSAB_WG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:A->real` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let RSAB_SLICE_SMOOTH = prove
 (list_mk_forall(rsab_lvars,mk_imp(rsab_lhyp,
   rsab_tm(mk_comb(`smooth_on (gl8:real^8->bool):(real^8->complex)->bool`,
     mk_abs(`x8:real^8`,mk_comb(rsab_wf,
       `(mat8:real^8->complex^2^2) x8`)))))),
  RSAB_LOCAL_START_TAC THEN
  UNDISCH_TAC (mk_comb(`is_arch_smooth_at_complex (k:A ring) i`,rsab_wg)) THEN
  REWRITE_TAC[is_arch_smooth_at_complex] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(MP_TAC o SPEC rsab_exb) THEN
  ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC SMOOTH_ON_TRANSFORM THEN
    EXISTS_TAC (rand(concl th)) THEN
    REWRITE_TAC[th; RSAB_GL8_OPEN]) THEN
  X_GEN_TAC `x8:real^8` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[arch_complex_lift_at; arch_complex_gl_at] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; CBDSEL_EMBED_IN_GL;
               CBDSEL_INCL_IN_GL]);;

let RSAB_SLICE_UNIPOTENT = prove
 (list_mk_forall(rsab_lvars,mk_imp(rsab_lhyp,
   list_mk_forall([`u:complex`; `m:complex^2^2`],mk_imp(
    `~(ring_matrix_det complex_ring (m:complex^2^2) = Cx(&0))`,
    mk_eq(mk_comb(rsab_wf,
       `ring_matrix_mul complex_ring
         (ring_mat2 (Cx(&1)) u (Cx(&0)) (Cx(&1))) (m:complex^2^2)`),
     mk_binop `( * ):complex->complex->complex`
      `cexp(ii * Cx(Re(Cx(&4 * pi) * u)))`
      (mk_comb(rsab_wf,`m:complex^2^2`))))))),
  let nu = `ring_mat2 (Cx(&1)) u (Cx(&0)) (Cx(&1))` in
  RSAB_LOCAL_START_TAC THEN
  MAP_EVERY X_GEN_TAC [`u:complex`; `m:complex^2^2`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (mk_neg(mk_eq(mk_comb(
      `ring_matrix_det complex_ring:complex^2^2->complex`,nu),`Cx(&0)`)))
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_ENTIRE] THEN
  ASM_SIMP_TAC[CBDSEL_INCL_MUL] THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; rsab_exb; rsab_incl nu;
    rsab_incl `m:complex^2^2`; `g0:rsab_ad^2^2`] RSAB_PULL_LEFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL; CBDSEL_INCL_IN_GL;
                 RSAB_EMBED_INCL_COMMUTE];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RSAB_WHITTAKER_UNIPOTENT_PLACE THEN
  RSAB_EXISTS_TAC ["alpha"; "beta"; "s0"; "xc"; "U"; "s"] THEN
  MAP_EVERY EXISTS_TAC [`cbd_ktypes (k:A ring)`; rsab_tb] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; CBDSEL_EMBED_IN_GL;
               CBDSEL_INCL_IN_GL]);;

let RSAB_SLICE_CASIMIR = prove
 (list_mk_forall(rsab_lvars,mk_imp(rsab_lhyp,
   mk_forall(`m:complex^2^2`,mk_imp(
    `~(ring_matrix_det complex_ring (m:complex^2^2) = Cx(&0))`,
    mk_eq(list_mk_comb(`local_casimir_hol`,[rsab_wf; `m:complex^2^2`]),
     mk_binop `( * ):complex->complex->complex`
      `(lam:(A->real)->complex) i`
      (mk_comb(rsab_wf,`m:complex^2^2`))))))),
  let slice =
    mk_abs(`c:complex^2^2`,mk_cond(
      `ring_matrix_det complex_ring (c:complex^2^2) = Cx(&0)`,`Cx(&0)`,
      mk_comb(rsab_wg,rsab_amul rsab_exb (rsab_incl `c:complex^2^2`)))) in
  RSAB_LOCAL_START_TAC THEN
  X_GEN_TAC `m:complex^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_eq(rsab_wf,slice)) SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `c:complex^2^2` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; CBDSEL_EMBED_IN_GL;
                 CBDSEL_INCL_IN_GL];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`k:A ring`; `i:A->real`; rsab_exb; rsab_wg; `m:complex^2^2`]
   CBDSEL_SLICE_CASIMIR) THEN
  ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; CBDSEL_EMBED_IN_GL;
               CBDSEL_INCL_IN_GL]);;

(* The law of the slice under the centre and the unitary group at the place. *)

let RSAB_SLICE_CENTRE = prove
 (list_mk_forall(rsab_lvars,mk_imp(rsab_lhyp,
   list_mk_forall([`z:complex`; `m:complex^2^2`; `y:complex^2^2`],mk_imp(
    `~(z = Cx(&0)) /\
     ~(ring_matrix_det complex_ring (m:complex^2^2) = Cx(&0)) /\
     complex_row_isometry (y:complex^2^2)`,
    mk_eq(mk_comb(rsab_wf,
       `ring_matrix_mul complex_ring
         (ring_matrix_mul complex_ring
           (ring_mat2 z (Cx(&0)) (Cx(&0)) z) (m:complex^2^2))
         (y:complex^2^2)`),
     mk_binop `( * ):complex->complex->complex`
      (mk_comb(`xc:rsab_ad->complex`,
         vsubst [`i:A->real`,`w:A->real`] rsab_zadele))
      (mk_comb(rsab_wf,`m:complex^2^2`))))))),
  let zi = `ring_mat2 z (Cx(&0)) (Cx(&0)) z`
  and mv = `m:complex^2^2` and yv = `y:complex^2^2` in
  let pm = rsab_amul (rsab_amul rsab_exb (rsab_incl mv)) `g0:rsab_ad^2^2` in
  let inga x =
    mk_comb(mk_comb(`(IN):rsab_ad^2^2->(rsab_ad^2^2->bool)->bool`,x),
     `group_carrier(general_linear_group(adele_ring (k:A ring))):
      rsab_ad^2^2->bool`) in
  RSAB_LOCAL_START_TAC THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; mv; yv] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (mk_conj(
     mk_neg(mk_eq(mk_comb(
       `ring_matrix_det complex_ring:complex^2^2->complex`,zi),`Cx(&0)`)),
     `~(ring_matrix_det complex_ring (y:complex^2^2) = Cx(&0))`))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN
      UNDISCH_TAC `~(z = Cx(&0))` THEN CONV_TAC COMPLEX_RING;
      UNDISCH_TAC `complex_row_isometry (y:complex^2^2)` THEN
      REWRITE_TAC[complex_row_isometry] THEN
      MESON_TAC[COMPLEX_NORM_0; REAL_ARITH `~(&0 = &1)`]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj(map inga
     [rsab_exb; rsab_incl zi; rsab_incl mv; rsab_incl yv]))
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL; CBDSEL_INCL_IN_GL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_ENTIRE] THEN
  ASM_SIMP_TAC[CBDSEL_INCL_MUL; COMPLEX_RING_MATRIX_DET_MUL_2;
               COMPLEX_ENTIRE] THEN
  MP_TAC(ISPECL [`k:A ring`; `i:A->real`; yv] RSAB_INCL_ROW_ISOMETRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; rsab_exb; rsab_incl zi; rsab_incl mv;
    rsab_incl yv; `g0:rsab_ad^2^2`] RSAB_PULL_BOTH) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL; CBDSEL_INCL_IN_GL;
                 RSAB_EMBED_INCL_COMMUTE] THEN
    REWRITE_TAC[CRK_ARCH_GL_INCL_EMBED] THEN
    MATCH_MP_TAC RSAB_FIN_COMMUTE THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   (mk_comb(`cbd_whittaker (k:A ring) (f:rsab_ad^2^2->complex)`,
            rsab_amul (rsab_incl zi) pm)) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [CRK_ARCH_GL_INCL_EMBED] THEN
    MATCH_MP_TAC RSAB_WHITTAKER_UNITARY THEN
    RSAB_EXISTS_TAC
     ["alpha"; "beta"; "s0"; "xc"; "U"; "s"; "N"; "a"; "b"] THEN
    EXISTS_TAC `cbd_weight_type (k:A ring) (&0)` THEN
    RSAB_EXISTS_TAC ["ac"] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; CBDSEL_EMBED_IN_GL;
                 CBDSEL_INCL_IN_GL];
    MATCH_MP_TAC RSAB_WHITTAKER_CENTRE_PLACE THEN
    RSAB_EXISTS_TAC ["alpha"; "beta"; "s0"; "U"; "s"] THEN
    MAP_EVERY EXISTS_TAC [`cbd_ktypes (k:A ring)`; rsab_tb] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; CBDSEL_EMBED_IN_GL;
                 CBDSEL_INCL_IN_GL]]);;

(* ========================================================================= *)
(* BTOR: the slice is bounded on diag(t,1/t), t >= 1. A member is bounded    *)
(* on every slab a <= |det g| <= b of GL2 of the adeles (finitely many       *)
(* Siegel sets cover the slab modulo GL2(k), and GPS_DECAY with exponent 0   *)
(* bounds the member on them); the points n(v) * incl_i(diag(t,1/t)) * G0    *)
(* all have the absolute value of the determinant of G0.                     *)
(* ========================================================================= *)

let RSAB_MEMBER_SLAB_BOUNDED = prove
 (`!(k:A ring) alpha beta s0 xc md U s ev chi ac (f:rsab_ad^2^2->complex)
    a b.
        number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
        hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s U /\
        chi IN cbd_ktypes k /\
        f IN cbd_class_space k s0 xc U s (cbd_ktypes k) (ev,chi,ac) /\
        &0 < a
        ==> ?bd. !gx. gx IN group_carrier
                             (general_linear_group(adele_ring k)) /\
                      a <= idele_norm k
                             (ring_matrix_det (adele_ring k) gx) /\
                      idele_norm k (ring_matrix_det (adele_ring k) gx) <= b
                      ==> norm(f gx) <= bd`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CENTRE_CUT_SIEGEL_SET_FINITE_COVER) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:(rsab_ad^2^2)->bool`
   (X_CHOOSE_THEN `c0:real` (X_CHOOSE_THEN `u0:real` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&1`; `&2`]) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c0:real`; `u0:real`; `&1`; `&2`; `t0:(rsab_ad^2^2)->bool`;
    `a:real`; `b:real`] CENTRE_CUT_SIEGEL_SET_SLAB_COVER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t1:(rsab_ad^2^2)->bool` STRIP_ASSUME_TAC) THEN
  RSAB_INST_TAC
   ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "U"; "s"; "ev"; "chi"; "ac";
    "f"] GPS_DECAY
   (MP_TAC o SPECL
     [`t1:(rsab_ad^2^2)->bool`; `c0:real`; `u0:real`; `&1`; `&2`; `&0`]) THEN
  ASM_REWRITE_TAC[REAL_LT_01; RPOW_0; REAL_MUL_RID] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN
  REWRITE_TAC[siegel_union; SIMPLE_IMAGE] THEN DISCH_TAC THEN
  X_GEN_TAC `gx:rsab_ad^2^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `gx:rsab_ad^2^2` o check (fun th ->
    is_forall(concl th) && can (find_term is_exists) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:A^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RSWA_MEMBER_FACTS) THEN
  DISCH_THEN(MP_TAC o SPECL [`q:A^2^2`; `gx:rsab_ad^2^2`] o
    el 4 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The absolute value of the determinant: 1 on the unipotent matrices and on *)
(* the inclusions of diag(p,1/p) at a complex place (diag(p,1/p) is the      *)
(* product of diag(p,1) w and diag(1/p,1) w for the transposition w).        *)

let RSAB_NU_UNIPOTENT = prove
 (`!(k:A ring) v.
        number_field k /\ v IN ring_carrier(adele_ring k)
        ==> idele_norm k
             (ring_matrix_det (adele_ring k)
               (ring_mat2 (ring_1(adele_ring k)) v (ring_0(adele_ring k))
                          (ring_1(adele_ring k)):rsab_ad^2^2)) = &1`,
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_LID;
           RING_MUL_RZERO; RING_SUB_RZERO; IDELE_NORM_RING_1]);;

let RSAB_NU_INCL_DIAG =
  let d1 = `ring_mat2 p (Cx(&0)) (Cx(&0)) (Cx(&1))`
  and d2 = `ring_mat2 (inv p) (Cx(&0)) (Cx(&0)) (Cx(&1))`
  and wm = `ring_mat2 (Cx(&0)) (Cx(&1)) (Cx(&1)) (Cx(&0))`
  and one = `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))` in
  let cmul a b = mk_comb(mk_comb(
    `ring_matrix_mul complex_ring:complex^2^2->complex^2^2->complex^2^2`,
    a),b) in
  let nu c = mk_comb(`idele_norm (k:A ring)`,
    mk_comb(`ring_matrix_det (adele_ring (k:A ring)):rsab_ad^2^2->rsab_ad`,
            mk_comb(`arch_gl_incl_at (k:A ring) i`,c))) in
  let unit_tac (x:term) (y:term) : tactic =
    USE_THEN "mul" (MP_TAC o SPECL [x; y]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN (mk_eq(cmul x y,one)) SUBST1_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
      UNDISCH_TAC `~(p = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ASM_SIMP_TAC[CBDSEL_INCL_ID; RING_MATRIX_DET_1; IDELE_NORM_RING_1]] in
  prove
 (`!(k:A ring) i p.
        number_field k /\ i IN infinite_places k /\
        ~(i IN real_infinite_places k) /\ ~(p = Cx(&0))
        ==> idele_norm k
             (ring_matrix_det (adele_ring k)
               (arch_gl_incl_at k i
                 (ring_mat2 p (Cx(&0)) (Cx(&0)) (inv p)))) = &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   (list_mk_forall([`c1:complex^2^2`; `c2:complex^2^2`],mk_imp(
     `~(ring_matrix_det complex_ring (c1:complex^2^2) = Cx(&0)) /\
      ~(ring_matrix_det complex_ring (c2:complex^2^2) = Cx(&0))`,
     mk_eq(nu(cmul `c1:complex^2^2` `c2:complex^2^2`),
       mk_binop `( * ):real->real->real`
        (nu `c1:complex^2^2`) (nu `c2:complex^2^2`)))))
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[CBDSEL_INCL_MUL; IDELE_NORM_DET_RING_MATRIX_MUL;
                 CBDSEL_INCL_IN_GL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj(map (fun c -> mk_neg(mk_eq(mk_comb(
      `ring_matrix_det complex_ring:complex^2^2->complex`,c),`Cx(&0)`)))
     [d1; d2; wm]))
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2] THEN
    UNDISCH_TAC `~(p = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(`ring_mat2 p (Cx(&0)) (Cx(&0)) (inv p)`,
          cmul (cmul d1 wm) (cmul d2 wm)))
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    UNDISCH_TAC `~(p = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  USE_THEN "mul" (fun th ->
    ASM_SIMP_TAC[th; COMPLEX_RING_MATRIX_DET_MUL_2; COMPLEX_ENTIRE]) THEN
  SUBGOAL_THEN
   (mk_conj(
     mk_eq(mk_binop `( * ):real->real->real` (nu d1) (nu d2),`&1`),
     mk_eq(mk_binop `( * ):real->real->real` (nu wm) (nu wm),`&1`)))
  MP_TAC THENL
   [CONJ_TAC THENL [unit_tac d1 d2; unit_tac wm wm];
    CONV_TAC REAL_RING]);;

(* The standard character has absolute value 1.                              *)

let RSAB_PSI_NORM = prove
 (`!(k:A ring) (x:rsab_ad).
        number_field k /\ x IN ring_carrier(adele_ring k)
        ==> norm(standard_adelic_character k x) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 (k:A ring)`]
    THWH_STANDARD_CHARACTER_MUL) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  DISCH_THEN(MP_TAC o SPEC `x:rsab_ad` o CONJUNCT2) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1 o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_SIMP_TAC[RING_MUL_LID]);;

(* The slice is bounded on diag(t,1/t), t >= 1.                              *)

let RSAB_SLICE_BOUNDED =
  let bm = rand(concl(SPEC `k:A ring` cbd_box_measure)) in
  let hm = rand(rator(rand bm)) and wb = rand(rand(rand bm)) in
  let at = `ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx(inv t))` in
  let g0v = `g0:rsab_ad^2^2` in
  let gg = rsab_amul rsab_exb g0v in
  let pt = rsab_amul (rsab_incl at) gg in
  let nv = `ring_mat2 (ring_1(adele_ring (k:A ring))) (v:rsab_ad)
                      (ring_0(adele_ring k)) (ring_1(adele_ring k)):
            rsab_ad^2^2` in
  let nu x = mk_comb(`idele_norm (k:A ring)`,
    mk_comb(`ring_matrix_det (adele_ring (k:A ring)):rsab_ad^2^2->rsab_ad`,
            x)) in
  let ev = fst(dest_pair rsab_tb)
  and ch0 = fst(dest_pair(snd(dest_pair rsab_tb))) in
  prove
 (list_mk_forall(rsab_lvars @ [`md:real`],mk_imp(
    mk_conj(rsab_lhyp,`has_modulus (k:A ring) xc md`),
    mk_exists(`bd:real`,mk_forall(`t:real`,mk_imp(`&1 <= t`,
      mk_binop `(<=):real->real->bool`
       (mk_comb(`norm:complex->real`,mk_comb(rsab_wf,at)))
       `bd:real`))))),
  RSAB_LOCAL_START_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):rsab_ad^2^2->(rsab_ad^2^2->bool)->bool`,gg),
     `group_carrier(general_linear_group(adele_ring (k:A ring))):
      rsab_ad^2^2->bool`))
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; CBDSEL_EMBED_IN_GL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; gg] GPSK_ADET_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RSAB_INST_TAC ["k"; "alpha"; "beta"; "s0"; "xc"; "md"; "U"; "s"]
   RSAB_MEMBER_SLAB_BOUNDED
   (MP_TAC o ISPECL
     [ev; ch0; `ac:(rsab_ia^2^2->complex)->complex`;
      `f:rsab_ad^2^2->complex`; nu gg; nu gg]) THEN
  ASM_REWRITE_TAC[CBDSEL_WEIGHT0_KTYPE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bd:real` THEN
  DISCH_THEN(LABEL_TAC "slab") THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(Cx t = Cx(&0)) /\ inv(Cx t) = Cx(inv t) /\
    ~(ring_matrix_det complex_ring
       (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx(inv t))) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_MATRIX_DET_MAT2; GSYM CX_MUL; GSYM CX_SUB;
                GSYM CX_INV; CX_INJ] THEN
    UNDISCH_TAC `&1 <= t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):rsab_ad^2^2->(rsab_ad^2^2->bool)->bool`,
      rsab_incl at),
     `group_carrier(general_linear_group(adele_ring (k:A ring))):
      rsab_ad^2^2->bool`))
  ASSUME_TAC THENL [ASM_SIMP_TAC[CBDSEL_INCL_IN_GL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `xb:rsab_ia^2^2`; `i:A->real`; at]
    RSAB_EMBED_INCL_COMMUTE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`adele_ring (k:A ring)`; rsab_incl at; rsab_exb; g0v]
    CBDSEL_GL_MUL_ASSOC) THEN
  ASM_SIMP_TAC[CBDSEL_EMBED_IN_GL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   (mk_conj(
     mk_comb(mk_comb(`(IN):rsab_ad^2^2->(rsab_ad^2^2->bool)->bool`,pt),
      `group_carrier(general_linear_group(adele_ring (k:A ring))):
       rsab_ad^2^2->bool`),
     mk_eq(nu pt,nu gg)))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; rsab_incl at; gg]
      IDELE_NORM_DET_RING_MATRIX_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `i:A->real`; `Cx t`] RSAB_NU_INCL_DIAG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[cbd_whittaker; whittaker_coefficient] THEN
  MP_TAC(ISPECL [`k:A ring`; hm; wb; `cbd_box_measure (k:A ring)`]
    THWH_ADELIC_BOX_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RSWA_BOX_CHOICE] THEN REWRITE_TAC[cbd_box_measure];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    ASSUME_TAC(el 4 ths) THEN ASSUME_TAC(el 5 ths)) THEN
  (fun (asl,w) ->
     MP_TAC(ISPECL [`cbd_box_measure (k:A ring)`; rand(rand(lhand w));
                    `bd:real`] THAV_MEASURE_INTEGRAL_NORM_BOUND_SHARP)
     (asl,w)) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RSWA_BOX_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RSWA_INTEGRAND_CONTINUOUS THEN ASM_REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `v:rsab_ad` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(v:rsab_ad) IN ring_carrier(adele_ring (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RSWA_BOX_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):rsab_ad^2^2->(rsab_ad^2^2->bool)->bool`,nv),
     `group_carrier(general_linear_group(adele_ring (k:A ring))):
      rsab_ad^2^2->bool`))
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MAT2_UNIPOTENT_IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; RSAB_PSI_NORM; RING_NEG; RING_MUL; RING_1;
               REAL_MUL_RID] THEN
  USE_THEN "slab" MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; nv; pt] IDELE_NORM_DET_RING_MATRIX_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN; RSAB_NU_UNIPOTENT] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* The Whittaker function on the product of the groups GL2(C) over the       *)
(* places: FF x = W(f, emb(PE k x) * g0) when all the x w are invertible     *)
(* (0 otherwise). Its slices are the functions of the previous section, it   *)
(* depends only on the values at the places, and on the components of an     *)
(* element y of GL2 of the infinite adeles it is W(f, emb y * g0).           *)
(* ========================================================================= *)

let rsab_ff =
  let xf = `xf:(A->real)->complex^2^2` in
  mk_abs(xf,mk_cond(
   `!w. w IN infinite_places (k:A ring)
        ==> ~(ring_matrix_det complex_ring
               ((xf:(A->real)->complex^2^2) w) = Cx(&0))`,
   mk_comb(`cbd_whittaker (k:A ring) (f:rsab_ad^2^2->complex)`,
     rsab_amul (mk_comb(`arch_gl_embedding (k:A ring):
                         rsab_ia^2^2->rsab_ad^2^2`,rsab_pe_at xf))
               `g0:rsab_ad^2^2`),
   `Cx(&0)`));;

let rsab_one = `ring_mat2 (Cx(&1)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;;

let RSAB_FAMILY_CONG = prove
 (list_mk_forall(
   [`k:A ring`; `f:rsab_ad^2^2->complex`; `g0:rsab_ad^2^2`;
    `xa:(A->real)->complex^2^2`; `ya:(A->real)->complex^2^2`],
   mk_imp(
    `!j. j IN infinite_places (k:A ring)
         ==> (xa:(A->real)->complex^2^2) j = ya j`,
    mk_eq(mk_comb(rsab_ff,`xa:(A->real)->complex^2^2`),
          mk_comb(rsab_ff,`ya:(A->real)->complex^2^2`)))),
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RSAB_PE_CONG) THEN ASM_SIMP_TAC[]);;

let RSAB_FAMILY_VALUE =
  let yv = `y:rsab_ia^2^2` in
  let ycomp = mk_abs(`w:A->real`,rsab_cmp yv `w:A->real`) in
  prove
 (list_mk_forall(
   [`k:A ring`; `f:rsab_ad^2^2->complex`; `g0:rsab_ad^2^2`; yv],
   mk_imp(mk_conj(`real_infinite_places (k:A ring) = {}`,rsab_in_ginf yv),
    mk_conj(
     mk_forall(`w:A->real`,mk_imp(
      `(w:A->real) IN infinite_places (k:A ring)`,
      mk_neg(mk_eq(mk_comb(
        `ring_matrix_det complex_ring:complex^2^2->complex`,
        rsab_cmp yv `w:A->real`),`Cx(&0)`)))),
     mk_eq(mk_comb(rsab_ff,ycomp),
      mk_comb(`cbd_whittaker (k:A ring) (f:rsab_ad^2^2->complex)`,
       rsab_amul (mk_comb(`arch_gl_embedding (k:A ring):
                           rsab_ia^2^2->rsab_ad^2^2`,yv))
                 `g0:rsab_ad^2^2`))))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
    UNDISCH_TAC (rsab_in_ginf yv) THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_INFINITE_ADELE;
                INFINITE_ADELE_MATRIX_MAP_EVAL_MAT2] THEN
    DISCH_THEN(MP_TAC o SPEC `infinite_place_embedding (k:A ring) w` o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RSAB_COMP_EXT THEN EXISTS_TAC `k:A ring` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; ycomp] RSAB_PE_IN_GL) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `w:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; ycomp; `w:A->real`] RSAB_PE_COMP) THEN
    ASM_REWRITE_TAC[]]);;

let RSAB_FAMILY_SLICE =
  let xav = `xa:(A->real)->complex^2^2` and mv = `m:complex^2^2` in
  let x1t = mk_abs(`j:A->real`,mk_cond(`(j:A->real) = i`,rsab_one,
                   `(xa:(A->real)->complex^2^2) j`))
  and xmt = mk_abs(`j:A->real`,mk_cond(`(j:A->real) = i`,mv,
                   `(xa:(A->real)->complex^2^2) j`)) in
  let xbv = `xb:rsab_ia^2^2` in
  prove
 (list_mk_forall(
   [`k:A ring`; `f:rsab_ad^2^2->complex`; `g0:rsab_ad^2^2`; xav;
    `i:A->real`],
   mk_imp(
    `real_infinite_places (k:A ring) = {} /\
     (i:A->real) IN infinite_places k /\
     (!j. j IN infinite_places k
          ==> ~(ring_matrix_det complex_ring
                 ((xa:(A->real)->complex^2^2) j) = Cx(&0)))`,
    mk_exists(xbv,list_mk_conj
     [rsab_in_ginf xbv;
      mk_eq(rsab_cmp xbv `i:A->real`,rsab_one);
      mk_eq(mk_abs(mv,mk_comb(rsab_ff,xmt)),rsab_wf)]))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; xav; x1t; `i:A->real`] RSAB_PE_PEEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC (rsab_pe_at x1t) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC mv THEN BETA_TAC THEN
  ASM_CASES_TAC `ring_matrix_det complex_ring (m:complex^2^2) = Cx(&0)`
  THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `~(!w. w IN infinite_places (k:A ring)
            ==> ~(ring_matrix_det complex_ring
                   (if w = i then (m:complex^2^2)
                    else (xa:(A->real)->complex^2^2) w) = Cx(&0)))`
    (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MP_TAC o SPEC `i:A->real`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN infinite_places (k:A ring)
        ==> ~(ring_matrix_det complex_ring
               (if w = i then (m:complex^2^2)
                else (xa:(A->real)->complex^2^2) w) = Cx(&0))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; xmt; x1t; `i:A->real`] RSAB_PE_PEEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CRK_ARCH_GL_INCL_EMBED] THEN
  MATCH_MP_TAC CBDSEL_EMBED_MUL THEN
  ASM_SIMP_TAC[ARCH_INF_GL_INCL_AT_COMPLEX_IN_GL; NOT_IN_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* RS_WHITTAKER_ARCH_PROPORTIONAL: the uniqueness theorem                    *)
(* GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE_PRODUCT for the two family           *)
(* functions, with kap = Cx(&4 * pi) at every place and om i z = xc1(the     *)
(* idele with z at the place i).                                             *)
(* ------------------------------------------------------------------------- *)

let RS_WHITTAKER_ARCH_PROPORTIONAL =
  let ffj (f:term) (g:term) =
    vsubst [f,`f:rsab_ad^2^2->complex`; g,`g0:rsab_ad^2^2`] rsab_ff in
  let ff1 = ffj `x1:rsab_ad^2^2->complex` `g1:rsab_ad^2^2`
  and ff2 = ffj `x2:rsab_ad^2^2->complex` `g2:rsab_ad^2^2` in
  let kap = `\w:A->real. Cx(&4 * pi)`
  and om = mk_abs(`w:A->real`,mk_abs(`z:complex`,
             mk_comb(`xc1:rsab_ad->complex`,rsab_zadele))) in
  let yv = `y:rsab_ia^2^2` in
  let ycomp = mk_abs(`w:A->real`,rsab_cmp yv `w:A->real`) in
  let names j =
    let sfx n = n ^ string_of_int j in
    ["k"; "alpha"; "beta"; "s0"; sfx "xc"; sfx "U"; sfx "s"; sfx "N";
     sfx "a"; sfx "b"; sfx "ac"; "lam"; sfx "x"; sfx "g"; "xb"; "i"] in
  let law_tac j th : tactic =
    RSAB_INST_TAC (names j) th MP_TAC THEN
    ASM_SIMP_TAC[RSAB_ZADELE; NOT_IN_EMPTY] in
  let slice_tac j : tactic =
    RSAB_INST_TAC
     ["k"; "x" ^ string_of_int j; "g" ^ string_of_int j; "xa"; "i"]
     RSAB_FAMILY_SLICE MP_TAC THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `xb:rsab_ia^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    REPEAT CONJ_TAC THENL
     [law_tac j RSAB_SLICE_SMOOTH;
      RSAB_INST_TAC (names j) RSAB_SLICE_BOUNDED (MP_TAC o SPEC `&1`) THEN
      ASM_SIMP_TAC[RSAB_ZADELE; NOT_IN_EMPTY];
      law_tac j RSAB_SLICE_UNIPOTENT;
      law_tac j RSAB_SLICE_CENTRE;
      law_tac j RSAB_SLICE_CASIMIR] in
  prove
 (`!(k:A ring) alpha beta s0 xc1 xc2 U1 s1 U2 s2 N1 a1 b1 ac1 N2 a2 b2 ac2
   lam x1 x2 (g1:rsab_ad^2^2) (g2:rsab_ad^2^2). number_field k /\
   real_infinite_places k = {} /\ is_slab_fundamental_domain k alpha beta s0
   /\ hecke_character k xc1 /\ has_modulus k xc1 (&1) /\ hecke_character k
   xc2 /\ has_modulus k xc2 (&1) /\ (!z. ring_unit (adele_ring k) z /\ SND z
   = (ring_1(finite_adele_ring(ring_of_integers k))) ==> xc1 z = xc2 z) /\
   cbd_level k s1 U1 /\ cbd_level k s2 U2 /\ cbd_table_spherical k
   (cbd_ktypes k) ((N1,a1,b1),cbd_weight_type k (&0),ac1) /\
   cbd_table_spherical k (cbd_ktypes k) ((N2,a2,b2),cbd_weight_type k
   (&0),ac2) /\ (!w fa. w IN infinite_places k /\ fa IN cbd_arch_algebra k
   (cbd_ktypes k) ==> ac1(\x. if x IN
   group_carrier(general_linear_group(infinite_adele_ring k)) then
   arch_left_casimir k w fa x else Cx(&0)) = lam w * ac1 fa) /\ (!w fa. w IN
   infinite_places k /\ fa IN cbd_arch_algebra k (cbd_ktypes k) ==> ac2(\x.
   if x IN group_carrier(general_linear_group(infinite_adele_ring k)) then
   arch_left_casimir k w fa x else Cx(&0)) = lam w * ac2 fa) /\ x1 IN
   cbd_class_space k s0 xc1 U1 s1 (cbd_ktypes k) ((N1,a1,b1),cbd_weight_type
   k (&0),ac1) /\ x2 IN cbd_class_space k s0 xc2 U2 s2 (cbd_ktypes k)
   ((N2,a2,b2),cbd_weight_type k (&0),ac2) /\ g1 IN finite_adelic_gl_subgroup
   k /\ g2 IN finite_adelic_gl_subgroup k ==> ?c1 c2. ~(c1 = Cx(&0) /\ c2 =
   Cx(&0)) /\ !y. y IN group_carrier(general_linear_group(infinite_adele_ring
   k)) ==> c1 * cbd_whittaker k (x1) ((ring_matrix_mul (adele_ring k)
   (arch_gl_embedding k y) (g1))) + c2 * cbd_whittaker k (x2)
   ((ring_matrix_mul (adele_ring k) (arch_gl_embedding k y) (g2))) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`infinite_places (k:A ring)`; ff1; ff2; kap;
    `lam:(A->real)->complex`; om]
   GL2_COMPLEX_BOUNDED_WHITTAKER_UNIQUE_PRODUCT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[CX_INJ] THEN
      MP_TAC PI_POS THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `fq:((A->real)->complex^2^2)->complex` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`xa:(A->real)->complex^2^2`; `ya:(A->real)->complex^2^2`] THEN
      DISCH_TAC THEN FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      MATCH_MP_TAC RSAB_FAMILY_CONG THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`i:A->real`; `xa:(A->real)->complex^2^2`;
      `wf:complex^2^2->complex`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)))) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [slice_tac 1; slice_tac 2];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:complex` (X_CHOOSE_THEN `c2:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prop")))) THEN
  MAP_EVERY EXISTS_TAC [`c1:complex`; `c2:complex`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC yv THEN DISCH_TAC THEN
  REMOVE_THEN "prop" (MP_TAC o SPEC ycomp) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x1:rsab_ad^2^2->complex`; `g1:rsab_ad^2^2`; yv]
   RSAB_FAMILY_VALUE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `x2:rsab_ad^2^2->complex`; `g2:rsab_ad^2^2`; yv]
   RSAB_FAMILY_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* End: the abbreviations of this file are removed and the interface is put  *)
(* back.                                                                     *)
(* ------------------------------------------------------------------------- *)

the_implicit_types := rsab_saved_implicit_types;;
remove_type_abbrev "rsab_ad";;
remove_type_abbrev "rsab_ia";;
the_interface := cbd_rs_arch_saved_interface;;
type_invention_error := cbd_rs_arch_saved_tie;;
