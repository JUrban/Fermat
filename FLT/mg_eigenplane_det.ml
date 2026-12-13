(* ========================================================================= *)
(* The determinant of a Frobenius element on the eigenplane of a newform in  *)
(* the Tate module of J_0(M), and with it the eigenplane statement without a *)
(* determinant antecedent.                                                   *)
(*                                                                           *)
(* Let T be the Tate module of J_0(M) at a prime lam, fK a field of          *)
(* characteristic 0 over the lam-adic integers and wl the common eigenspace  *)
(* in fK (x) T of the Hecke operators at the good primes with the            *)
(* eigenvalues of a newform (a plane, FLT/mg_eigenplane_core.ml). A          *)
(* Frobenius element at a prime q other than lam has determinant q on wl     *)
(* (MG_EIGENPLANE_DET). The proof passes to the rational Tate module V, a    *)
(* module with a basis of two elements over its Hecke algebra                *)
(* (RATIONAL_RANK_TWO_CYCLOTOMIC_FAMILY of FLT/mg_jzero_ranktwo.ml,          *)
(* where J_0(M) is not trivial: it is not, because wl is a plane) in which   *)
(* the matrix of the Frobenius element has determinant q                     *)
(* (FROBENIUS_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JZERO_OF_NE of      *)
(* FLT/mg_jzero_coorddet_all.ml), and                                        *)
(* applies BASE_CHANGE_FRAMED_EIGENPLANE_DET (FLT/mg_framed_plane.ml).       *)
(*                                                                           *)
(* 1. The Tate module inside the rational Tate module: Q_p (x) T is the      *)
(*    rational Tate module (RATIONAL_TATE_MODULE_BASE_CHANGE); a finite      *)
(*    basis of T over the p-adic integers is a basis of the rational Tate    *)
(*    module over the p-adic numbers                                         *)
(*    (TATE_MODULE_BASIS_RATIONAL_TATE_MODULE): FLT/                         *)
(*    mg_tate_in_rational.ml.                                                *)
(* 2. A homomorphism of the p-adic integers into a field of                  *)
(*    characteristic 0 extends to the p-adic numbers; a linear map that      *)
(*    carries a finite basis to a basis without repetition is an             *)
(*    isomorphism.                                                           *)
(* 3. The bridge: fK (x)_Zp T is fK (x)_Qp V, compatibly with the base       *)
(*    changes of componentwise maps (TATE_MODULE_BASE_CHANGE_BRIDGE).        *)
(* 4. The determinant for a group with a Hecke module structure              *)
(*    (EIGENPLANE_DET_TATE_MODULE_ABSTRACT), for J_0(M) (MG_EIGENPLANE_DET), *)
(*    and the eigenplane statement.                                          *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "FLT/mg_j0_reduction.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/eiskernelkills.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_eigenplane.ml";;
type_invention_error := false;;
needs "FLT/mg_e_jzero2.ml";;
needs "FLT/modcurve_jzerotate.ml";;
needs "FLT/ml_inputs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/valuation_algebra_lemmas.ml";;
needs "FLT/dsreseigen.ml";;
needs "FLT/mf_ecclass.ml";;
needs "FLT/mf_heckecoh.ml";;
needs "FLT/mf_parlattice.ml";;
needs "FLT/jzeromtorsionlevel.ml";;
needs "FLT/ribbon.ml";;
needs "FLT/curvegluedpic0.ml";;
needs "FLT/mf_heckeintegral.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/moduleendeigen.ml";;
needs "FLT/dvrstackedbasis.ml";;
needs "FLT/tatemodulefree.ml";;
type_invention_error := false;;
needs "FLT/moduletracedet.ml";;
needs "FLT/valuationtr23.ml";;
needs "FLT/mg_newform_dual.ml";;
needs "FLT/localfield_topology.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/jonetatecomm.ml";;
needs "FLT/modcurve_regdiffint.ml";;
needs "FLT/eisquotient.ml";;
needs "FLT/eigenplanedet.ml";;
needs "FLT/mf_newformnotions.ml";;
needs "FLT/complexaux.ml";;
needs "FLT/modcurve_periodbasis.ml";;
needs "FLT/jzerofrobmodl.ml";;
needs "FLT/modcurve_heckeprime.ml";;
needs "FLT/localfield_qbarp.ml";;
needs "FLT/jonehyp.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
needs "FLT/toricdichotomy.ml";;
prioritize_num();;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
needs "FLT/mf_heckealgkring.ml";;
needs "FLT/mf_heckechartwo.ml";;
needs "FLT/mf_intstructtwo.ml";;
needs "FLT/mf_heckeperiodint.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
needs "FLT/mf_heckeempty.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
needs "FLT/adicresidue.ml";;
needs "ANT/local_fields.ml";;
needs "FLT/localfield_cyclo.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_jzero_tatehecke.ml";;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
type_invention_error := false;;
needs "FLT/mf_heckealgebra.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_transport.ml";;
type_invention_error := false;;
needs "Library/tensor.ml";;
type_invention_error := false;;
needs "Library/linear_algebra.ml";;
type_invention_error := false;;
needs "FLT/cohperiodlattice.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeproj.ml";;
type_invention_error := false;;
needs "FLT/mg_e_jzero3.ml";;
type_invention_error := false;;
needs "FLT/mg_bridge_hecke.ml";;
type_invention_error := false;;
needs "FLT/mg_jzero_coorddet_all.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_eigenplane_good.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_real();;
prioritize_num();;
needs "FLT/mg_eigenplane_lin.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
needs "FLT/mg_eigenplane_lat.ml";;
needs "FLT/mg_eigenplane_desc.ml";;
needs "FLT/mg_eigenplane_core.ml";;
needs "FLT/mg_e_jzero1.ml";;
needs "FLT/mg_framed_plane.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveweilrec.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvepic0.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvegaloiscover.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvekummer.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvekummergcd.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curveweilpair.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_trivial_tate.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_jzero_ranktwo.ml";;
needs "FLT/mg_rb_jzero.ml";;
needs "FLT/mg_tate_in_rational.ml";;

let mg_eigenplane_det_saved_interface = !the_interface;;
let mg_eigenplane_det_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* Type abbreviations for this file only (removed at the end): the p-adic   *)
(* integers, the p-adic numbers, and the elements of the base change to the  *)
(* p-adic numbers of a module of sequences in A over the p-adic integers.    *)

new_type_abbrev("mgd_zp",`:num->int->bool`);;
new_type_abbrev("mgd_qp",`:(num->int->bool)#(num->int->bool)->bool`);;
new_type_abbrev("mgd_qt",
 `:(((num->int->bool)#(num->int->bool)->bool)#(num->A)->num->int->bool)->
   bool`);;

(* The elements of the base changes to a field on C of the Tate module and  *)
(* of the rational Tate module of a group on A.                              *)

new_type_abbrev("mgd_kt",`:(C#(num->A)->num->int->bool)->bool`);;
new_type_abbrev("mgd_kv",
 `:(C#(num->A)->(num->int->bool)#(num->int->bool)->bool)->bool`);;

(* ------------------------------------------------------------------------- *)
(* 2. A homomorphism of the p-adic integers into a field of characteristic 0 *)
(* extends to the p-adic numbers.                                            *)
(* A linear map of vector spaces that carries a finite basis to a basis      *)
(* without repetition is an isomorphism.                                     *)
(* ------------------------------------------------------------------------- *)

let PADIC_NUMBER_FIELD_HOMOMORPHISM_EXTENDS = prove
 (`!p (fK:C ring) j0.
        prime p /\ field fK /\ ring_char fK = 0 /\
        ring_homomorphism (padic_integer_ring p,fK) j0
        ==> ?jq. ring_homomorphism (padic_number_field p,fK) jq /\
                 !a. a IN ring_carrier(padic_integer_ring p)
                     ==> jq (padic_integer_inclusion p a) = j0 a`,
  REPEAT GEN_TAC THEN INTRO_TAC "pr fk ch hj" THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(padic_integer_ring p)
        ==> (j0:(num->int->bool)->C) x IN ring_carrier fK`
  (LABEL_TAC "jin") THENL
   [USE_THEN "hj" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `padic_number_field p`;
    `padic_integer_inclusion p`; `fK:C ring`; `j0:(num->int->bool)->C`]
   FIELD_OF_FRACTIONS_UNIVERSAL) THEN
  ASM_SIMP_TAC[PADIC_NUMBER_FIELD; FIELD_UNIT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:num->int->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xnz")) THEN
  MG_LSIMP_TAC ["jin"; "xin"] [] THEN
  DISCH_THEN(LABEL_TAC "jz") THEN
  MP_TAC(SPECL [`p:num`; `x:num->int->bool`] PADIC_INTEGER_DIVIDES_P_POW) THEN
  ASM_REWRITE_TAC[ring_divides; RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:num->int->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "win")
     (MP_TAC o AP_TERM `j0:(num->int->bool)->C`)))) THEN
  USE_THEN "hj" (fun th -> MG_LSIMP_TAC ["jin"; "jz"; "xin"; "win"]
   [MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
    MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL_LZERO]) THEN
  USE_THEN "ch" (fun th ->
    REWRITE_TAC[GEN_REWRITE_RULE I [RING_CHAR_EQ_0] th]) THEN
  REWRITE_TAC[EXP_EQ_0] THEN
  USE_THEN "pr" (MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN SIMP_TAC[]);;

let MODULE_ISOMORPHISM_MATCHED_BASIS = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C)) u b.
        field r /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u /\
        FINITE b /\ module_basis r M b /\
        module_basis r N (IMAGE u b) /\
        (!x y. x IN b /\ y IN b /\ u x = u y ==> x = y)
        ==> module_isomorphism r (M,N) u`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `u:B->C`; `b:B->bool`] THEN
  INTRO_TAC "fr mg mh uh fin bg bh inj" THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r:A ring`; `\a:A. a`; `G:B group`; `e:A->B->B`;
    `H:C group`; `f:A->C->C`; `u:B->C`; `b:B->bool`]
   MODULE_SEMILINEAR_MATCHED_INJECTIVE) THEN
  REWRITE_TAC[ETA_AX; RING_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mono")] THEN
  USE_THEN "bg" (fun th ->
    let t = REWRITE_RULE[module_basis] th in
    LABEL_TAC "bgs" (CONJUNCT2 t) THEN
    LABEL_TAC "bsub"
     (MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET (CONJUNCT1 t))) THEN
  USE_THEN "bh" (LABEL_TAC "bhs" o CONJUNCT2 o
    REWRITE_RULE[module_basis]) THEN
  REWRITE_TAC[module_isomorphism; GROUP_ISOMORPHISM] THEN
  USE_THEN "uh" (fun th -> REWRITE_TAC
   [th; CONJUNCT1(REWRITE_RULE[module_homomorphism] th)]) THEN
  CONJ_TAC THENL
   [USE_THEN "bgs" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    USE_THEN "bhs" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
    MATCH_MP_TAC MODULE_SPAN_HOMOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
    USE_THEN "mono" (ACCEPT_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_monomorphism])]);;

(* ------------------------------------------------------------------------- *)
(* 3. The bridge: for a field fK over the p-adic numbers, fK (x) T over the  *)
(* p-adic integers is fK (x) V over the p-adic numbers (V the rational Tate  *)
(* module), by c (x) x -> c (x) x, and the base changes of a componentwise   *)
(* endomorphism correspond.                                                  *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_BASE_CHANGE_BRIDGE = prove
 (`!(gp:A group) p (fK:C ring) j0 jq bs.
     prime p /\ abelian_group gp /\ field fK /\
     ring_homomorphism (padic_integer_ring p,fK) j0 /\
     ring_homomorphism (padic_number_field p,fK) jq /\
     (!a. a IN ring_carrier(padic_integer_ring p)
          ==> jq (padic_integer_inclusion p a) = j0 a) /\
     FINITE bs /\
     module_basis (padic_integer_ring p)
       (tate_module gp p,tate_module_smul gp p) bs
     ==> ?ph. module_isomorphism fK
               (base_change_module (padic_integer_ring p,fK) j0
                 (tate_module gp p,tate_module_smul gp p),
                base_change_module (padic_number_field p,fK) jq
                 (rational_tate_module gp p)) ph /\
              !u. group_homomorphism (gp,gp) u
                  ==> !z. z IN group_carrier
                            (FST(base_change_module
                                  (padic_integer_ring p,fK) j0
                                  (tate_module gp p,
                                   tate_module_smul gp p)))
                          ==> base_change_map (padic_number_field p,fK) jq
                               (rational_tate_module gp p,
                                rational_tate_module gp p)
                               (\y (n:num). u (y n)) (ph z) =
                              ph (base_change_map
                                   (padic_integer_ring p,fK) j0
                                   ((tate_module gp p,
                                     tate_module_smul gp p),
                                    (tate_module gp p,
                                     tate_module_smul gp p))
                                   (\x (n:num). u (x n)) z)`,
  REPEAT GEN_TAC THEN INTRO_TAC "pr ab fk hj hq cmp fin bas" THEN
  USE_THEN "pr" (fun th -> LABEL_TAC "ih"
   (CONJUNCT2(CONJUNCT2(CONJUNCT2
     (MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM
       (MATCH_MP PADIC_NUMBER_FIELD th)))))) THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`] MODULE_PADIC_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mt") THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`] MODULE_RATIONAL_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mv") THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`]
    TATE_MODULE_INCLUSION_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inch") THEN
  (* The semilinear map ph with ph (c (x) x) = c (x) x; the hypotheses of *)
  (* its existence stay among the assumptions as they are.               *)
  W(fun _ ->
    let sm = ISPECL
     [`padic_integer_ring p`; `padic_number_field p`; `fK:C ring`;
      `fK:C ring`; `j0:mgd_zp->C`; `jq:mgd_qp->C`;
      `padic_integer_inclusion p`; `\c:C. c`;
      `(tate_module (gp:A group) p,tate_module_smul gp p)`;
      `rational_tate_module (gp:A group) p`; `\x:num->A. x`]
     BASE_CHANGE_SEMILINEAR_MAP in
    SUBGOAL_THEN (lhand(concl sm)) (fun th ->
      MAP_EVERY ASSUME_TAC (CONJUNCTS th) THEN MP_TAC(MP sm th))) THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:mgd_kt->mgd_kv`
   (CONJUNCTS_THEN2 (LABEL_TAC "phraw") (CONJUNCTS_THEN2 (LABEL_TAC "pht")
     (K ALL_TAC)))) THEN
  USE_THEN "phraw" (fun th -> ASSUME_TAC(REWRITE_RULE[FST]
   (CONJUNCT1(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th)))) THEN
  EXISTS_TAC `ph:mgd_kt->mgd_kv` THEN
  MATCH_MP_TAC(TAUT `b /\ a ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `u:A->A` THEN DISCH_THEN(LABEL_TAC "uh") THEN
    MP_TAC(ISPECL [`gp:A group`; `p:num`; `u:A->A`]
      TATE_MODULE_COMPONENTWISE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`gp:A group`; `gp:A group`; `p:num`; `u:A->A`]
      RATIONAL_TATE_MODULE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`; `padic_number_field p`; `fK:C ring`;
      `fK:C ring`; `j0:mgd_zp->C`; `jq:mgd_qp->C`;
      `padic_integer_inclusion p`; `\c:C. c`;
      `(tate_module (gp:A group) p,tate_module_smul gp p)`;
      `rational_tate_module (gp:A group) p`; `\x:num->A. x`;
      `ph:mgd_kt->mgd_kv`;
      `\(x:num->A) (n:num). (u:A->A) (x n)`;
      `\(y:num->A) (n:num). (u:A->A) (y n)`]
     BASE_CHANGE_SEMILINEAR_MAP_INTERTWINE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE REWRITE_TAC[]);
      DISCH_THEN MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  (* ph is an isomorphism: it carries a basis to a basis. *)
  USE_THEN "phraw" (LABEL_TAC "phh" o REWRITE_RULE[ETA_AX; PAIR]) THEN
  USE_THEN "pht" (LABEL_TAC "phn" o REWRITE_RULE[FST]) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `fK:C ring`; `j0:mgd_zp->C`;
    `(tate_module (gp:A group) p,tate_module_smul gp p)`]
   MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mxt") THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `fK:C ring`; `jq:mgd_qp->C`;
    `rational_tate_module (gp:A group) p`]
   MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mxv") THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`; `fK:C ring`; `j0:mgd_zp->C`;
    `(tate_module (gp:A group) p,tate_module_smul gp p)`;
    `bs:(num->A)->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "bT" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`gp:A group`; `p:num`; `bs:(num->A)->bool`]
    TATE_MODULE_BASIS_RATIONAL_TATE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "bsV")] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `fK:C ring`; `jq:mgd_qp->C`;
    `rational_tate_module (gp:A group) p`; `bs:(num->A)->bool`]
   MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "fk" (fun th ->
    REWRITE_TAC[MATCH_MP FIELD_IMP_NONTRIVIAL_RING th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bV") (LABEL_TAC "iV")) THEN
  SUBGOAL_THEN
   `!x:num->A. x IN bs ==> x IN group_carrier(tate_module gp p)`
  (LABEL_TAC "bsin") THENL
   [USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ph:mgd_kt->mgd_kv`;
    `module_tensor (padic_integer_ring p)
      (algebra_module (padic_integer_ring p,(fK:C ring)) (j0:mgd_zp->C),
       (tate_module (gp:A group) p,tate_module_smul gp p)) (ring_1 fK)`;
    `module_tensor (padic_number_field p)
      (algebra_module (padic_number_field p,(fK:C ring)) (jq:mgd_qp->C),
       rational_tate_module (gp:A group) p) (ring_1 fK)`;
    `bs:(num->A)->bool`] IMAGE_INJECTIVE_VIA_COMPOSITION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
      USE_THEN "phn" MATCH_MP_TAC THEN REWRITE_TAC[RING_1] THEN
      USE_THEN "bsin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "iV" ACCEPT_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "imeq") (LABEL_TAC "iph"))] THEN
  MP_TAC(ISPECL
   [`fK:C ring`;
    `base_change_module (padic_integer_ring p,(fK:C ring)) (j0:mgd_zp->C)
      (tate_module (gp:A group) p,tate_module_smul gp p)`;
    `base_change_module (padic_number_field p,(fK:C ring)) (jq:mgd_qp->C)
      (rational_tate_module (gp:A group) p)`;
    `ph:mgd_kt->mgd_kv`;
    `IMAGE (module_tensor (padic_integer_ring p)
             (algebra_module (padic_integer_ring p,(fK:C ring))
               (j0:mgd_zp->C),
              (tate_module (gp:A group) p,tate_module_smul gp p))
             (ring_1 fK)) (bs:(num->A)->bool)`]
   MODULE_ISOMORPHISM_MATCHED_BASIS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "imeq" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMAGE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An isomorphism of modules that carries operators opg i to operators oph   *)
(* i carries the common eigenspace of the opg i to that of the oph i; and    *)
(* an isomorphism that carries a submodule s to t and an endomorphism fm     *)
(* stabilising s to gm carries a basis of s to a basis of t, with equal      *)
(* determinants.                                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_COMMON_EIGENSPACE_IMAGE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (f:A->C->C) ph
    (idx:K->bool) opg oph c.
        module r (G,e) /\ module r (H,f) /\
        module_isomorphism r ((G,e),(H,f)) ph /\
        (!i. i IN idx ==> c i IN ring_carrier r) /\
        (!i x. i IN idx /\ x IN group_carrier G
               ==> opg i x IN group_carrier G /\
                   oph i (ph x) = ph (opg i x))
        ==> IMAGE ph {x | x IN group_carrier G /\
                          !i. i IN idx ==> opg i x = e (c i) x} =
            {y | y IN group_carrier H /\
                 !i. i IN idx ==> oph i y = f (c i) y}`,
  REPEAT GEN_TAC THEN INTRO_TAC "mg mh iso cin tw" THEN
  USE_THEN "iso" (MP_TAC o
    REWRITE_RULE[module_isomorphism; GROUP_ISOMORPHISM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "phh") (CONJUNCTS_THEN2
   (LABEL_TAC "phg") (CONJUNCTS_THEN2 (LABEL_TAC "sur")
     (LABEL_TAC "inj")))) THEN
  USE_THEN "phh" (LABEL_TAC "phs" o CONJUNCT2 o
    REWRITE_RULE[module_homomorphism]) THEN
  USE_THEN "phg" (LABEL_TAC "phin" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  USE_THEN "mg" (LABEL_TAC "sg" o MATCH_MP MODULE_SMUL) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xe")) THEN
    CONJ_TAC THENL
     [USE_THEN "phin" MATCH_MP_TAC THEN USE_THEN "xin" ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
    MG_INST_THEN "tw" [`i:K`; `x:B`] ["iin"; "xin"]
     (fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    USE_THEN "xe" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(i:K) IN idx`)]) THEN
    MG_INST_THEN "cin" [`i:K`] ["iin"] (LABEL_TAC "ci") THEN
    MG_INST_THEN "phs" [`(c:K->A) i`; `x:B`] ["ci"; "xin"] ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `y:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yin") (LABEL_TAC "ye")) THEN
  USE_THEN "yin" MP_TAC THEN USE_THEN "sur" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "yx") (LABEL_TAC "xin"))) THEN
  EXISTS_TAC `x:B` THEN REPEAT CONJ_TAC THENL
   [USE_THEN "yx" ACCEPT_TAC; USE_THEN "xin" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:K` THEN DISCH_THEN(LABEL_TAC "iin") THEN
  MG_INST_THEN "cin" [`i:K`] ["iin"] (LABEL_TAC "ci") THEN
  MG_INST_THEN "tw" [`i:K`; `x:B`] ["iin"; "xin"] (fun th ->
    LABEL_TAC "oin" (CONJUNCT1 th) THEN LABEL_TAC "twi" (CONJUNCT2 th)) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "oin" ACCEPT_TAC;
    MG_LSIMP_TAC ["sg"; "ci"; "xin"] [];
    ALL_TAC] THEN
  USE_THEN "twi" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MG_INST_THEN "phs" [`(c:K->A) i`; `x:B`] ["ci"; "xin"]
   (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "yx" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "ye" (fun th -> ACCEPT_TAC(MATCH_MP th (ASSUME `(i:K) IN idx`))));;

let MODULE_DET_ISOMORPHIC_SUBMODULE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (f:A->C->C) ph s t
    fm gm cs.
        module r (G,e) /\ module r (H,f) /\
        module_isomorphism r ((G,e),(H,f)) ph /\
        submodule r (G,e) s /\ IMAGE ph s = t /\
        module_homomorphism r ((G,e),(G,e)) fm /\
        module_homomorphism r ((H,f),(H,f)) gm /\
        (!x. x IN s ==> fm x IN s) /\
        (!x. x IN group_carrier G ==> gm (ph x) = ph (fm x)) /\
        FINITE cs /\ module_basis r (subgroup_generated G s,e) cs
        ==> submodule r (H,f) t /\
            module_basis r (subgroup_generated H t,f) (IMAGE ph cs) /\
            (!x y. x IN cs /\ y IN cs /\ ph x = ph y ==> x = y) /\
            module_det r (subgroup_generated H t,f) gm =
            module_det r (subgroup_generated G s,e) fm`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "mg mh iso sub im fh gh stab tw fin bas" THEN
  USE_THEN "iso" (LABEL_TAC "phh" o CONJUNCT1 o
    REWRITE_RULE[module_isomorphism]) THEN
  SUBGOAL_THEN `submodule r (H,f:A->C->C) t` (LABEL_TAC "subt") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
      `ph:B->C`; `s:B->bool`] SUBMODULE_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `ph:B->C`; `s:B->bool`; `t:C->bool`]
   MODULE_ISOMORPHISM_BETWEEN_SUBMODULES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "siso")] THEN
  USE_THEN "mg" (fun m -> USE_THEN "sub" (fun sb ->
    LABEL_TAC "ms" (MATCH_MP MODULE_SUBMODULE (CONJ m sb)))) THEN
  USE_THEN "mh" (fun m -> USE_THEN "subt" (fun sb ->
    LABEL_TAC "mt" (MATCH_MP MODULE_SUBMODULE (CONJ m sb)))) THEN
  USE_THEN "sub" (fun th ->
    LABEL_TAC "cars" (MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
      (MATCH_MP SUBMODULE_IMP_SUBGROUP th)) THEN
    LABEL_TAC "ssub" (REWRITE_RULE[SUBSET]
      (MATCH_MP SUBMODULE_IMP_SUBSET th))) THEN
  USE_THEN "subt" (fun th ->
    LABEL_TAC "cart" (MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
      (MATCH_MP SUBMODULE_IMP_SUBGROUP th))) THEN
  SUBGOAL_THEN `!y:C. y IN t ==> (gm:C->C) y IN t` (LABEL_TAC "stabt") THENL
   [USE_THEN "im" (SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xs") THEN
    MG_INST_THEN "ssub" [`x:B`] ["xs"] (LABEL_TAC "xg") THEN
    MG_INST_THEN "tw" [`x:B`] ["xg"] (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "stab" MATCH_MP_TAC THEN
    USE_THEN "xs" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((subgroup_generated G s,e:A->B->B),(subgroup_generated G s,e))
     (fm:B->B) /\
    module_homomorphism r
     ((subgroup_generated H t,f:A->C->C),(subgroup_generated H t,f))
     (gm:C->C)`
  (CONJUNCTS_THEN2 (LABEL_TAC "fs") (LABEL_TAC "gs")) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `(subgroup_generated G s:B group,e:A->B->B)`;
        `(G:B group,e:A->B->B)`; `s:B->bool`; `fm:B->B`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "cars" (fun th ->
        REWRITE_TAC[th; SUBSET; FORALL_IN_IMAGE]) THEN
      CONJ_TAC THENL [ALL_TAC; USE_THEN "stab" ACCEPT_TAC] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
        `s:B->bool`; `fm:B->B`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "fh" ACCEPT_TAC;
      MP_TAC(ISPECL
       [`r:A ring`; `(subgroup_generated H t:C group,f:A->C->C)`;
        `(H:C group,f:A->C->C)`; `t:C->bool`; `gm:C->C`]
       MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "cart" (fun th ->
        REWRITE_TAC[th; SUBSET; FORALL_IN_IMAGE]) THEN
      CONJ_TAC THENL [ALL_TAC; USE_THEN "stabt" ACCEPT_TAC] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `(H:C group,f:A->C->C)`; `(H:C group,f:A->C->C)`;
        `t:C->bool`; `gm:C->C`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
      REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "gh" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN cs ==> x IN s` (LABEL_TAC "css") THENL
   [USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    USE_THEN "cars" (fun th -> REWRITE_TAC[th; SUBSET]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`subgroup_generated G s:B group`; `e:A->B->B`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xc") (CONJUNCTS_THEN2
     (LABEL_TAC "yc") (LABEL_TAC "pxy"))) THEN
    USE_THEN "iso" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      REWRITE_RULE[module_isomorphism; GROUP_ISOMORPHISM]) THEN
    USE_THEN "pxy" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN USE_THEN "ssub" MATCH_MP_TAC THEN
    USE_THEN "css" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `(subgroup_generated G s:B group,e:A->B->B)`;
      `(subgroup_generated H t:C group,f:A->C->C)`; `fm:B->B`; `gm:C->C`;
      `ph:B->C`; `cs:B->bool`] MODULE_DET_ISOMORPHISM) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "cars" (fun th -> ASM_REWRITE_TAC[th]) THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(LABEL_TAC "xs") THEN
    USE_THEN "tw" MATCH_MP_TAC THEN USE_THEN "ssub" MATCH_MP_TAC THEN
    USE_THEN "xs" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* 4. The determinant on the eigenplane.                                     *)
(* ------------------------------------------------------------------------- *)

(* Rewriting with the abbreviations (assumptions t = v) of the variables    *)
(* with the names ns.                                                        *)

let MG_ABBREV_REWRITE_TAC (ns:string list) : tactic =
  fun (asl,w) ->
    let isab th =
      let cn = concl th in
      is_eq cn && is_var(rand cn) && mem (fst(dest_var(rand cn))) ns in
    PURE_REWRITE_TAC (filter isab (map snd asl)) (asl,w);;

(* The same for a theorem that is passed on to ttac.                         *)

let MG_ABBREV_THEN (ns:string list) (ttac:thm_tactic) (th:thm) : tactic =
  fun (asl,w) ->
    let isab th =
      let cn = concl th in
      is_eq cn && is_var(rand cn) && mem (fst(dest_var(rand cn))) ns in
    ttac (PURE_REWRITE_RULE (filter isab (map snd asl)) th) (asl,w);;

(* The abstract form: a group jg with a module structure hm over hecke_alg   *)
(* and an endomorphism ga commuting with it, whose Tate module T has a       *)
(* finite basis; the rational Tate module has a basis {b0,b1} over its Hecke *)
(* algebra in which every matrix of ga has determinant q. If the common      *)
(* eigenspace wl of the operators hm (hecke_gen l), l in gl, in fK (x) T is  *)
(* a plane stable under ga, the determinant of ga on it is q.                *)

let EIGENPLANE_DET_TATE_MODULE_ABSTRACT = prove
 (`!(jg:A group) (hm:((num->num)->int)->A->A) (ga:A->A) p (fK:C ring)
    (j0:mgd_zp->C) (gl:num->bool) (ev:num->C) b0 b1 q bc gk wl.
     prime p /\ abelian_group jg /\ module hecke_alg (jg,hm) /\
     group_homomorphism (jg,jg) ga /\
     (!t x. t IN ring_carrier hecke_alg /\ x IN group_carrier jg
            ==> ga (hm t x) = hm t (ga x)) /\
     field fK /\ ring_char fK = 0 /\
     ring_homomorphism (padic_integer_ring p,fK) j0 /\
     (?bs. FINITE bs /\
           module_basis (padic_integer_ring p)
            (tate_module jg p,tate_module_smul jg p) bs) /\
     (!l. l IN gl
          ==> hecke_gen l IN ring_carrier hecke_alg /\
              ev l IN ring_carrier fK) /\
     ~(b0 = b1) /\
     module_basis (rational_hecke_algebra jg p hm)
      (FST(rational_tate_module jg p),(\t y. t y)) {b0,b1} /\
     (!a b c d.
        a IN ring_carrier(rational_hecke_algebra jg p hm) /\
        b IN ring_carrier(rational_hecke_algebra jg p hm) /\
        c IN ring_carrier(rational_hecke_algebra jg p hm) /\
        d IN ring_carrier(rational_hecke_algebra jg p hm) /\
        (\n:num. ga (b0 n)) =
        group_mul (FST(rational_tate_module jg p)) (a b0) (c b1) /\
        (\n:num. ga (b1 n)) =
        group_mul (FST(rational_tate_module jg p)) (b b0) (d b1)
        ==> ring_sub (rational_hecke_algebra jg p hm)
             (ring_mul (rational_hecke_algebra jg p hm) a d)
             (ring_mul (rational_hecke_algebra jg p hm) b c) =
            ring_of_num (rational_hecke_algebra jg p hm) q) /\
     bc = base_change_module (padic_integer_ring p,fK) j0
           (tate_module jg p,tate_module_smul jg p) /\
     gk = base_change_map (padic_integer_ring p,fK) j0
           ((tate_module jg p,tate_module_smul jg p),
            (tate_module jg p,tate_module_smul jg p))
           (\x (n:num). ga (x n)) /\
     wl = {w | w IN group_carrier(FST bc) /\
               !l. l IN gl
                   ==> base_change_map (padic_integer_ring p,fK) j0
                        ((tate_module jg p,tate_module_smul jg p),
                         (tate_module jg p,tate_module_smul jg p))
                        (\x (n:num). hm (hecke_gen l) (x n)) w =
                       SND bc (ev l) w} /\
     submodule fK bc wl /\
     (!w. w IN wl ==> gk w IN wl) /\
     (?cs. cs HAS_SIZE 2 /\
           module_basis fK (subgroup_generated (FST bc) wl,SND bc) cs)
     ==> module_det fK (subgroup_generated (FST bc) wl,SND bc) gk =
         ring_of_num fK q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "pr ab mh gah gcm fk ch hj bsx fam b01 bas deth bceq geq weq sub stab csx"
  THEN
  MAP_EVERY (fun l -> REMOVE_THEN l SUBST_ALL_TAC) ["weq"; "geq"; "bceq"] THEN
  (* The homomorphism jq of the p-adic numbers and the bridge ph. *)
  MP_TAC(ISPECL [`p:num`; `fK:C ring`; `j0:mgd_zp->C`]
    PADIC_NUMBER_FIELD_HOMOMORPHISM_EXTENDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `jq:mgd_qp->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "hq") (LABEL_TAC "cmp"))) THEN
  REMOVE_THEN "bsx" (X_CHOOSE_THEN `bs:(num->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "bbas"))) THEN
  MP_TAC(ISPECL
   [`jg:A group`; `p:num`; `fK:C ring`; `j0:mgd_zp->C`; `jq:mgd_qp->C`;
    `bs:(num->A)->bool`] TATE_MODULE_BASE_CHANGE_BRIDGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:mgd_kt->mgd_kv`
   (CONJUNCTS_THEN2 (LABEL_TAC "piso") (LABEL_TAC "ptw"))) THEN
  (* The Hecke algebra hk of the rational Tate module. *)
  MP_TAC(ISPECL [`jg:A group`; `p:num`; `hm:((num->num)->int)->A->A`]
    RATIONAL_HECKE_ALGEBRA_STRUCTURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DESTRUCT_TAC "s1 s2 s3 s4 s5") THEN
  MP_TAC(ISPECL [`jg:A group`; `p:num`; `hm:((num->num)->int)->A->A`]
    RATIONAL_HECKE_REP_FAMILY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DESTRUCT_TAC "mv rhl rhc") THEN
  MP_TAC(ISPECL [`jg:A group`; `jg:A group`; `p:num`; `ga:A->A`]
    RATIONAL_TATE_MODULE_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "rl")] THEN
  SUBGOAL_THEN
   `!(y:num->A) n. y IN group_carrier(FST(rational_tate_module jg p))
                   ==> y n IN group_carrier jg`
  (LABEL_TAC "vin") THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "ab" (fun th ->
      REWRITE_TAC[MATCH_MP IN_RATIONAL_TATE_MODULE th]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* The rational Tate module as a pair (vg,vs); rho is ga componentwise. *)
  ABBREV_TAC `rho = \(y:num->A) (n:num). (ga:A->A) (y n)` THEN
  X_CHOOSE_THEN `vg:(num->A)group`
   (X_CHOOSE_THEN `vs:mgd_qp->(num->A)->num->A` (LABEL_TAC "veq"))
   (ISPEC `rational_tate_module (jg:A group) p` PAIR_SURJECTIVE) THEN
  REMOVE_THEN "veq" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th; FST; SND]) THEN
    REWRITE_TAC[th; FST; SND] THEN LABEL_TAC "veq" th) THEN
  SUBGOAL_THEN
   `!y:num->A. (rho:(num->A)->num->A) y = (\n. (ga:A->A) (y n))`
  (LABEL_TAC "rhod") THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "rl" (fun th ->
    let cj = REWRITE_RULE[module_homomorphism] th in
    LABEL_TAC "rg" (CONJUNCT1 cj)) THEN
  USE_THEN "rg" (LABEL_TAC "rin" o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `module_homomorphism (rational_hecke_algebra jg p hm)
     ((vg,(\(t:(num->A)->num->A) (y:num->A). t y)),(vg,(\t y. t y)))
     (rho:(num->A)->num->A)`
  (LABEL_TAC "rhk") THENL
   [REWRITE_TAC[module_homomorphism] THEN CONJ_TAC THENL
     [USE_THEN "rg" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:(num->A)->num->A`; `y:num->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "yin")) THEN
    CONV_TAC SYM_CONV THEN
    MG_INST_THEN "s1" [`x:(num->A)->num->A`] ["xin"]
     (MP_TAC o SPEC `rho:(num->A)->num->A` o CONJUNCT2 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "rl" ACCEPT_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`t:(num->num)->int`; `z:num->A`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") (LABEL_TAC "zin")) THEN
      REWRITE_TAC[rational_hecke_rep] THEN
      USE_THEN "rhod" (fun th -> REWRITE_TAC[th; FUN_EQ_THM]) THEN
      X_GEN_TAC `n:num` THEN USE_THEN "gcm" MATCH_MP_TAC THEN
      USE_THEN "tin" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "vin" MATCH_MP_TAC THEN USE_THEN "zin" ACCEPT_TAC;
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "yin" ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "rhod" (fun th ->
    LABEL_TAC "rb0" (GSYM(SPEC `b0:num->A` th)) THEN
    LABEL_TAC "rb1" (GSYM(SPEC `b1:num->A` th))) THEN
  (* The matrix a, b, c, d of rho in the basis {b0,b1}. *)
  USE_THEN "bas" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "b0in") (LABEL_TAC "b1in")) THEN
  MP_TAC(ISPECL
   [`rational_hecke_algebra (jg:A group) p hm`; `vg:(num->A)group`;
    `\(t:(num->A)->num->A) (y:num->A). t y`; `b0:num->A`; `b1:num->A`]
   MODULE_BASIS_DOUBLETON_COORDINATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:(num->A)->(num->A)->num->A`
   (X_CHOOSE_THEN `c1:(num->A)->(num->A)->num->A`
     (LABEL_TAC "cexp" o REWRITE_RULE[] o CONJUNCT1))) THEN
  MG_INST_THEN "rin" [`b0:num->A`] ["b0in"] (LABEL_TAC "rb0in") THEN
  MG_INST_THEN "rin" [`b1:num->A`] ["b1in"] (LABEL_TAC "rb1in") THEN
  MG_INST_THEN "cexp" [`(rho:(num->A)->num->A) b0`] ["rb0in"] MP_TAC THEN
  MG_INST_THEN "cexp" [`(rho:(num->A)->num->A) b1`] ["rb1in"] MP_TAC THEN
  ABBREV_TAC
   `a = (c0:(num->A)->(num->A)->num->A) ((rho:(num->A)->num->A) b0)` THEN
  ABBREV_TAC
   `c = (c1:(num->A)->(num->A)->num->A) ((rho:(num->A)->num->A) b0)` THEN
  ABBREV_TAC
   `b = (c0:(num->A)->(num->A)->num->A) ((rho:(num->A)->num->A) b1)` THEN
  ABBREV_TAC
   `d = (c1:(num->A)->(num->A)->num->A) ((rho:(num->A)->num->A) b1)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bin") (CONJUNCTS_THEN2
   (LABEL_TAC "din") (LABEL_TAC "r1"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ain") (CONJUNCTS_THEN2
   (LABEL_TAC "cin") (LABEL_TAC "r0"))) THEN
  (* The determinant of the matrix, and its form on the elements of vg. *)
  USE_THEN "deth" (MP_TAC o SPECL
   [`a:(num->A)->num->A`; `b:(num->A)->num->A`; `c:(num->A)->num->A`;
    `d:(num->A)->num->A`]) THEN
  ANTS_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l (fun th -> REWRITE_TAC[th]))
     ["ain"; "bin"; "cin"; "din"; "rb0"; "rb1"] THEN
    CONJ_TAC THENL [USE_THEN "r0" ACCEPT_TAC; USE_THEN "r1" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "dt")] THEN
  SUBGOAL_THEN
   `!v:num->A. v IN group_carrier vg
        ==> (a:(num->A)->num->A) ((d:(num->A)->num->A) v) =
            group_mul vg (b ((c:(num->A)->num->A) v))
             ((vs:mgd_qp->(num->A)->num->A)
               (ring_of_num (padic_number_field p) q) v)`
  (LABEL_TAC "drel") THENL
   [X_GEN_TAC `v:num->A` THEN DISCH_THEN(LABEL_TAC "vv") THEN
    USE_THEN "s5" (fun th ->
      LABEL_TAC "hadd" (REWRITE_RULE[] (MATCH_MP MODULE_ADD_SMUL th)) THEN
      LABEL_TAC "hmul" (REWRITE_RULE[] (MATCH_MP MODULE_MUL_SMUL th))) THEN
    USE_THEN "s4" (fun th -> USE_THEN "vv" (fun vv ->
      LABEL_TAC "rnv" (REWRITE_RULE[RESTRICTION; vv]
       (AP_THM (SPEC `q:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th))
               `v:num->A`)))) THEN
    SUBGOAL_THEN
     `ring_mul (rational_hecke_algebra (jg:A group) p hm) b c IN
      ring_carrier (rational_hecke_algebra jg p hm) /\
      ring_of_num (rational_hecke_algebra jg p hm) q IN
      ring_carrier (rational_hecke_algebra jg p hm)`
    (CONJUNCTS_THEN2 (LABEL_TAC "bcin") (LABEL_TAC "qhin")) THENL
     [MG_LSIMP_TAC ["bin"; "cin"] [RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
    MG_INST_THEN "hmul"
     [`a:(num->A)->num->A`; `d:(num->A)->num->A`; `v:num->A`]
     ["ain"; "din"; "vv"] (SUBST1_TAC o SYM) THEN
    MG_INST_THEN "hmul"
     [`b:(num->A)->num->A`; `c:(num->A)->num->A`; `v:num->A`]
     ["bin"; "cin"; "vv"] (SUBST1_TAC o SYM) THEN
    USE_THEN "rnv" SUBST1_TAC THEN
    MG_INST_THEN "hadd"
     [`ring_mul (rational_hecke_algebra (jg:A group) p hm) b c`;
      `ring_of_num (rational_hecke_algebra (jg:A group) p hm) q`;
      `v:num->A`]
     ["bcin"; "qhin"; "vv"] (SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN USE_THEN "dt" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE `x = ring_add r y (ring_sub r x y):A`) THEN
    MG_LSIMP_TAC ["ain"; "bin"; "cin"; "din"] [RING_MUL];
    ALL_TAC] THEN
  (* The base changes of T and of the rational Tate module are modules over *)
  (* fK, and the base change of a componentwise map is linear on each.      *)
  USE_THEN "ab" (fun ab -> USE_THEN "pr" (fun pr ->
    LABEL_TAC "mt" (MATCH_MP MODULE_PADIC_TATE_MODULE (CONJ ab pr)))) THEN
  USE_THEN "hj" (fun hj -> USE_THEN "mt" (fun mt ->
    LABEL_TAC "mtk" (MATCH_MP MODULE_BASE_CHANGE_MODULE (CONJ hj mt)))) THEN
  USE_THEN "hq" (fun hq -> USE_THEN "mv" (fun mv ->
    LABEL_TAC "mvk" (MATCH_MP MODULE_BASE_CHANGE_MODULE (CONJ hq mv)))) THEN
  SUBGOAL_THEN
   `!u:A->A.
      group_homomorphism (jg,jg) u
      ==> module_homomorphism fK
           (base_change_module (padic_integer_ring p,fK) (j0:mgd_zp->C)
             (tate_module jg p,tate_module_smul jg p),
            base_change_module (padic_integer_ring p,fK) j0
             (tate_module jg p,tate_module_smul jg p))
           (base_change_map (padic_integer_ring p,fK) j0
             ((tate_module jg p,tate_module_smul jg p),
              (tate_module jg p,tate_module_smul jg p))
             (\x (n:num). u (x n))) /\
          module_homomorphism fK
           (base_change_module (padic_number_field p,fK) (jq:mgd_qp->C)
             (vg:(num->A)group,vs:mgd_qp->(num->A)->num->A),
            base_change_module (padic_number_field p,fK) jq (vg,vs))
           (base_change_map (padic_number_field p,fK) jq
             ((vg,vs),(vg,vs)) (\y (n:num). u (y n)))`
  (LABEL_TAC "uf") THENL
   [X_GEN_TAC `u:A->A` THEN DISCH_THEN(LABEL_TAC "uh") THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`padic_integer_ring p`; `fK:C ring`; `j0:mgd_zp->C`;
        `tate_module (jg:A group) p`; `tate_module_smul (jg:A group) p`;
        `tate_module (jg:A group) p`; `tate_module_smul (jg:A group) p`;
        `\(x:num->A) (n:num). (u:A->A) (x n)`] BASE_CHANGE_MAP) THEN
      ANTS_TAC THENL
       [MG_LSIMP_TAC ["hj"; "mt"] [] THEN
        USE_THEN "uh" (fun uh -> USE_THEN "ab" (fun ab -> USE_THEN "pr"
         (fun pr -> ACCEPT_TAC(CONJUNCT1(MATCH_MP
           TATE_MODULE_COMPONENTWISE_HOMOMORPHISM
           (CONJ ab (CONJ pr uh)))))));
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      MP_TAC(ISPECL
       [`padic_number_field p`; `fK:C ring`; `jq:mgd_qp->C`;
        `vg:(num->A)group`; `vs:mgd_qp->(num->A)->num->A`;
        `vg:(num->A)group`; `vs:mgd_qp->(num->A)->num->A`;
        `\(y:num->A) (n:num). (u:A->A) (y n)`] BASE_CHANGE_MAP) THEN
      ANTS_TAC THENL
       [MG_LSIMP_TAC ["hq"; "mv"] [] THEN
        USE_THEN "uh" (fun uh -> USE_THEN "ab" (fun ab -> USE_THEN "pr"
         (fun pr -> USE_THEN "veq" (fun veq ->
           ACCEPT_TAC(REWRITE_RULE[veq] (MATCH_MP
             RATIONAL_TATE_MODULE_HOMOMORPHISM
             (CONJ pr (CONJ ab (CONJ ab uh)))))))));
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
    ALL_TAC] THEN
  (* The two base changes as pairs (tk,tks) and (vk,vks); their maps bmt   *)
  (* and bmv; the eigenspaces wlt and evs.                                  *)
  X_CHOOSE_THEN `tk:mgd_kt group`
   (X_CHOOSE_THEN `tks:C->mgd_kt->mgd_kt` (LABEL_TAC "teq"))
   (ISPEC `base_change_module (padic_integer_ring p,(fK:C ring))
            (j0:mgd_zp->C)
            (tate_module (jg:A group) p,tate_module_smul jg p)`
     PAIR_SURJECTIVE) THEN
  REMOVE_THEN "teq" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th; FST; SND]) THEN
    REWRITE_TAC[th; FST; SND] THEN LABEL_TAC "teq" th) THEN
  X_CHOOSE_THEN `vk:mgd_kv group`
   (X_CHOOSE_THEN `vks:C->mgd_kv->mgd_kv` (LABEL_TAC "keq"))
   (ISPEC `base_change_module (padic_number_field p,(fK:C ring))
            (jq:mgd_qp->C)
            (vg:(num->A)group,vs:mgd_qp->(num->A)->num->A)`
     PAIR_SURJECTIVE) THEN
  REMOVE_THEN "keq" (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th; FST; SND]) THEN
    REWRITE_TAC[th; FST; SND] THEN LABEL_TAC "keq" th) THEN
  ABBREV_TAC
   `bmt = base_change_map (padic_integer_ring p,(fK:C ring)) (j0:mgd_zp->C)
           ((tate_module (jg:A group) p,tate_module_smul jg p),
            (tate_module jg p,tate_module_smul jg p))` THEN
  ABBREV_TAC
   `bmv = base_change_map (padic_number_field p,(fK:C ring)) (jq:mgd_qp->C)
           ((vg:(num->A)group,vs:mgd_qp->(num->A)->num->A),(vg,vs))` THEN
  W(fun (asl,w) ->
    let st = rand(lhand(rand(rator(lhand w)))) in
    ABBREV_TAC(mk_eq(mk_var("wlt",type_of st),st))) THEN
  ABBREV_TAC
   `evs = {y:mgd_kv | y IN group_carrier vk /\
                      !l. l IN gl
                          ==> (bmv:((num->A)->num->A)->mgd_kv->mgd_kv)
                               (rational_hecke_rep
                                 (hm:((num->num)->int)->A->A) (hecke_gen l))
                               y =
                              (vks:C->mgd_kv->mgd_kv) (ev l) y}` THEN
  (* The Hecke operators at the primes of gl on the two sides. *)
  SUBGOAL_THEN
   `!l z. l IN gl /\ z IN group_carrier (tk:mgd_kt group)
          ==> (bmt:((num->A)->num->A)->mgd_kt->mgd_kt)
               (\x (n:num). (hm:((num->num)->int)->A->A) (hecke_gen l) (x n))
               z IN group_carrier tk /\
              (bmv:((num->A)->num->A)->mgd_kv->mgd_kv)
               (rational_hecke_rep hm (hecke_gen l))
               ((ph:mgd_kt->mgd_kv) z) =
              ph (bmt (\x (n:num). hm (hecke_gen l) (x n)) z)`
  (LABEL_TAC "htw") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `z:mgd_kt`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin") (LABEL_TAC "zin")) THEN
    MG_INST_THEN "fam" [`l:num`] ["lin"] (LABEL_TAC "hg" o CONJUNCT1) THEN
    USE_THEN "mh" (fun mh -> USE_THEN "hg" (fun hg ->
      LABEL_TAC "uh" (CONJUNCT1(GEN_REWRITE_RULE I [module_homomorphism]
        (MATCH_MP MODULE_HOMOMORPHISM_SCALAR (CONJ mh hg)))))) THEN
    MG_INST_THEN "uf" [`(hm:((num->num)->int)->A->A) (hecke_gen l)`] ["uh"]
     (LABEL_TAC "ut" o CONJUNCT1) THEN
    MG_INST_THEN "ptw" [`(hm:((num->num)->int)->A->A) (hecke_gen l)`] ["uh"]
     (LABEL_TAC "tw") THEN
    CONJ_TAC THENL
     [USE_THEN "ut" (MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
        CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o CONJUNCT1 o
        GEN_REWRITE_RULE I [module_homomorphism]) THEN
      USE_THEN "zin" ACCEPT_TAC;
      REWRITE_TAC[rational_hecke_rep] THEN
      MG_INST_THEN "tw" [`z:mgd_kt`] ["zin"] ACCEPT_TAC];
    ALL_TAC] THEN
  (* The map rho on the two sides. *)
  MG_INST_THEN "uf" [`ga:A->A`] ["gah"]
   (MG_ABBREV_THEN ["rho"] (CONJUNCTS_THEN2
     (LABEL_TAC "rth") (LABEL_TAC "rvh"))) THEN
  MG_INST_THEN "ptw" [`ga:A->A`] ["gah"]
   (MG_ABBREV_THEN ["rho"] (LABEL_TAC "rtw")) THEN
  SUBGOAL_THEN `!l:num. l IN gl ==> (ev:num->C) l IN ring_carrier fK`
  (LABEL_TAC "evin") THENL
   [X_GEN_TAC `l:num` THEN DISCH_THEN(LABEL_TAC "lin") THEN
    MG_INST_THEN "fam" [`l:num`] ["lin"] (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  (* The isomorphism ph carries the eigenspace wlt onto evs. *)
  MP_TAC(ISPECL
   [`fK:C ring`; `tk:mgd_kt group`; `tks:C->mgd_kt->mgd_kt`;
    `vk:mgd_kv group`; `vks:C->mgd_kv->mgd_kv`; `ph:mgd_kt->mgd_kv`;
    `gl:num->bool`;
    `\l:num. (bmt:((num->A)->num->A)->mgd_kt->mgd_kt)
              (\x (n:num). (hm:((num->num)->int)->A->A) (hecke_gen l) (x n))`;
    `\l:num. (bmv:((num->A)->num->A)->mgd_kv->mgd_kv)
              (rational_hecke_rep (hm:((num->num)->int)->A->A)
                (hecke_gen l))`;
    `ev:num->C`] MODULE_ISOMORPHISM_COMMON_EIGENSPACE_IMAGE) THEN
  REWRITE_TAC[] THEN MG_ABBREV_REWRITE_TAC ["wlt"; "evs"] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "mtk" ACCEPT_TAC; USE_THEN "mvk" ACCEPT_TAC;
      USE_THEN "piso" ACCEPT_TAC; USE_THEN "evin" ACCEPT_TAC;
      USE_THEN "htw" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "imwl")] THEN
  (* The determinant on wlt is the determinant on evs. *)
  REMOVE_THEN "csx" (X_CHOOSE_THEN `cs:mgd_kt->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "csz") (LABEL_TAC "cbas"))) THEN
  USE_THEN "csz" (LABEL_TAC "cfin" o CONJUNCT1 o
    GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  MP_TAC(ISPECL
   [`fK:C ring`; `tk:mgd_kt group`; `tks:C->mgd_kt->mgd_kt`;
    `vk:mgd_kv group`; `vks:C->mgd_kv->mgd_kv`; `ph:mgd_kt->mgd_kv`;
    `wlt:mgd_kt->bool`; `evs:mgd_kv->bool`;
    `(bmt:((num->A)->num->A)->mgd_kt->mgd_kt) rho`;
    `(bmv:((num->A)->num->A)->mgd_kv->mgd_kv) rho`;
    `cs:mgd_kt->bool`] MODULE_DET_ISOMORPHIC_SUBMODULE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "mtk" ACCEPT_TAC; USE_THEN "mvk" ACCEPT_TAC;
      USE_THEN "piso" ACCEPT_TAC; USE_THEN "sub" ACCEPT_TAC;
      USE_THEN "imwl" ACCEPT_TAC; USE_THEN "rth" ACCEPT_TAC;
      USE_THEN "rvh" ACCEPT_TAC; USE_THEN "stab" ACCEPT_TAC;
      USE_THEN "rtw" ACCEPT_TAC; USE_THEN "cfin" ACCEPT_TAC;
      USE_THEN "cbas" ACCEPT_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "subt") (CONJUNCTS_THEN2
     (LABEL_TAC "ibas") (CONJUNCTS_THEN2 (LABEL_TAC "cinj")
       (LABEL_TAC "deteq"))))] THEN
  (* The determinant on evs, by the framed plane over the Hecke algebra. *)
  MP_TAC(ISPECL
   [`padic_number_field p`; `fK:C ring`; `jq:mgd_qp->C`;
    `vg:(num->A)group`; `vs:mgd_qp->(num->A)->num->A`;
    `rational_hecke_algebra (jg:A group) p hm`;
    `\(t:(num->A)->num->A) (y:num->A). t y`;
    `b0:num->A`; `b1:num->A`; `rho:(num->A)->num->A`;
    `a:(num->A)->num->A`; `b:(num->A)->num->A`; `c:(num->A)->num->A`;
    `d:(num->A)->num->A`; `ring_of_num (padic_number_field p) q`;
    `gl:num->bool`;
    `\l:num. rational_hecke_rep (hm:((num->num)->int)->A->A) (hecke_gen l)`;
    `ev:num->C`] BASE_CHANGE_FRAMED_EIGENPLANE_DET) THEN
  REWRITE_TAC[] THEN
  USE_THEN "keq" (fun th -> REWRITE_TAC[th; FST; SND]) THEN
  MG_ABBREV_REWRITE_TAC ["bmv"] THEN MG_ABBREV_REWRITE_TAC ["evs"] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "fk" ACCEPT_TAC;
      USE_THEN "hq" ACCEPT_TAC;
      USE_THEN "mv" ACCEPT_TAC;
      USE_THEN "s5" ACCEPT_TAC;
      X_GEN_TAC `m:(num->A)->num->A` THEN DISCH_THEN(LABEL_TAC "min") THEN
      REWRITE_TAC[ETA_AX] THEN
      MG_INST_THEN "s1" [`m:(num->A)->num->A`] ["min"]
       (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
      X_GEN_TAC `s:mgd_qp` THEN DISCH_THEN(LABEL_TAC "sin") THEN
      EXISTS_TAC
       `RESTRICTION (group_carrier (vg:(num->A)group))
         ((vs:mgd_qp->(num->A)->num->A) s)` THEN
      CONJ_TAC THENL
       [MG_INST_THEN "s2" [`s:mgd_qp`] ["sin"] ACCEPT_TAC;
        SIMP_TAC[RESTRICTION]];
      USE_THEN "b01" ACCEPT_TAC;
      USE_THEN "bas" ACCEPT_TAC;
      USE_THEN "rl" ACCEPT_TAC;
      USE_THEN "rhk" ACCEPT_TAC;
      USE_THEN "ain" ACCEPT_TAC;
      USE_THEN "bin" ACCEPT_TAC;
      USE_THEN "cin" ACCEPT_TAC;
      USE_THEN "din" ACCEPT_TAC;
      USE_THEN "r0" ACCEPT_TAC;
      USE_THEN "r1" ACCEPT_TAC;
      REWRITE_TAC[RING_OF_NUM];
      USE_THEN "drel" ACCEPT_TAC;
      X_GEN_TAC `l:num` THEN DISCH_THEN(LABEL_TAC "lin") THEN
      MG_INST_THEN "fam" [`l:num`] ["lin"] (fun th ->
        LABEL_TAC "hg" (CONJUNCT1 th) THEN
        LABEL_TAC "evl" (CONJUNCT2 th)) THEN
      REPEAT CONJ_TAC THENL
       [MG_INST_THEN "rhl" [`hecke_gen l`] ["hg"] ACCEPT_TAC;
        USE_THEN "evl" ACCEPT_TAC;
        EXISTS_TAC
         `RESTRICTION (group_carrier (vg:(num->A)group))
           (rational_hecke_rep (hm:((num->num)->int)->A->A)
             (hecke_gen l))` THEN
        CONJ_TAC THENL
         [MG_INST_THEN "s3" [`hecke_gen l`] ["hg"] ACCEPT_TAC;
          SIMP_TAC[RESTRICTION]]];
      EXISTS_TAC `IMAGE (ph:mgd_kt->mgd_kv) cs` THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN CONJ_TAC THENL
         [USE_THEN "cinj" ACCEPT_TAC; USE_THEN "csz" ACCEPT_TAC];
        USE_THEN "ibas" ACCEPT_TAC]];
    DISCH_THEN(LABEL_TAC "detv")] THEN
  USE_THEN "deteq" (fun th -> REWRITE_TAC[GSYM th]) THEN
  USE_THEN "detv" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "hq" (fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]));;

(* ------------------------------------------------------------------------- *)
(* 5. The determinant on the eigenplane of a newform in the Tate module of   *)
(* J_0(M), and the eigenplane statement.                                     *)
(* ------------------------------------------------------------------------- *)

(* The elements of J_0(M) over a field on B, and of the base change of its  *)
(* Tate module to a field on C.                                              *)

new_type_abbrev("mgd_jz",
 `:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;
new_type_abbrev("mgd_kz",`:(C#(num->mgd_jz)->num->int->bool)->bool`);;

(* The parts of a goal module_det fK (subgroup_generated (FST bc) wl,SND bc) *)
(* (bm (\x n. ga (x n))) = c: the terms bc, wl, bm (\x n. ga (x n)), ga.     *)

let mg_det_parts (w:term) : term * term * term * term =
  let gk = rand(lhand w) in
  let sgen = lhand(rand(rator(lhand w))) in
  let ga = rator(snd(dest_abs(snd(dest_abs(rand gk))))) in
  (rand(rand(rator sgen)),rand sgen,gk,ga);;

(* The determinant statement.                                                *)

let MG_EIGENPLANE_DET = prove
 (`!(k:B ring) (h:real->B) (M:num) (fm:complex->complex) (lam:num)
   (ps:num->bool) (fK:C ring) (j0:(num->int->bool)->C) (ph:complex->C)
   (q:num) v m sg.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ normnew M 2 fm /\ prime lam /\ FINITE ps /\
    field fK /\ ring_char fK = 0 /\
    ring_homomorphism (padic_integer_ring lam,fK) j0 /\
    ring_homomorphism
     (subring_generated complex_ring
        {qcoefficient (&1) fm l | prime l /\ ~(l divides M) /\ ~(l IN ps)},fK)
            ph /\
    prime q /\ ~(q = lam) /\ valuation_lies_over k (v,m) q /\
    is_frobenius_at (rational_field,k) h (v,m) q sg
    ==> module_det fK
         (subgroup_generated
           (FST(base_change_module (padic_integer_ring lam,fK) j0
                 (tate_module (jzero k h M) lam,
                  tate_module_smul (jzero k h M) lam)))
           {w | w IN group_carrier
                      (FST(base_change_module (padic_integer_ring lam,fK) j0
                            (tate_module (jzero k h M) lam,
                             tate_module_smul (jzero k h M) lam))) /\
                !l. prime l /\ ~(l divides M) /\ ~(l IN ps)
                    ==> base_change_map (padic_integer_ring lam,fK) j0
                         ((tate_module (jzero k h M) lam,
                           tate_module_smul (jzero k h M) lam),
                          (tate_module (jzero k h M) lam,
                           tate_module_smul (jzero k h M) lam))
                         (\x (n:num). hecke_module_bar k h M (hecke_gen l)
                                        (x n)) w =
                        SND(base_change_module (padic_integer_ring lam,fK) j0
                             (tate_module (jzero k h M) lam,
                              tate_module_smul (jzero k h M) lam))
                         (ph (qcoefficient (&1) fm l)) w},
          SND(base_change_module (padic_integer_ring lam,fK) j0
               (tate_module (jzero k h M) lam,
                tate_module_smul (jzero k h M) lam)))
         (base_change_map (padic_integer_ring lam,fK) j0
           ((tate_module (jzero k h M) lam,
             tate_module_smul (jzero k h M) lam),
            (tate_module (jzero k h M) lam,
             tate_module_smul (jzero k h M) lam))
           (\x (n:num). IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) (x n))) =
        ring_of_num fK q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "acf alg mz nn pl fps fk ch hj hph pq ql vl frob" THEN
  SUBGOAL_THEN
   `field (k:B ring) /\ ring_homomorphism (rational_field,k) (h:real->B)`
  (DESTRUCT_TAC "fld hom") THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      USE_THEN "acf" ACCEPT_TAC;
      USE_THEN "alg" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [algebraic_extension]) THEN
      REWRITE_TAC[field_extension] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        CONJUNCT2 o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(jzero (k:B ring) (h:real->B) M)`
  (LABEL_TAC "ab") THENL
   [REWRITE_TAC[jzero] THEN MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN
    REWRITE_TAC[modular_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "mh") THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] CB1_J0_COMM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comm") THEN
  SUBGOAL_THEN
   `!r. prime r ==> hecke_inputs_along (k:B ring) (h:real->B) M r`
  (LABEL_TAC "inp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INPUTS_ALONG_OF_PRIME THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `lam:num`]
    JZERO_TATE_MODULE_PERIOD_LATTICE_ISOGENY) THEN
  ASM_REWRITE_TAC[tate_hecke_rep] THEN DISCH_THEN(LABEL_TAC "pe") THEN
  (* The Frobenius element lies in the Galois group; it acts on J_0(M) by a *)
  (* homomorphism that commutes with the Hecke operators.                   *)
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (rational_field,k) (h:real->B))`
  (LABEL_TAC "sgin") THENL
   [USE_THEN "frob" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [is_frobenius_at]) THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`]
    GALOIS_GROUP_JZERO_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gah") THEN
  SUBGOAL_THEN
   `!t x. t IN ring_carrier hecke_alg /\
          x IN group_carrier(jzero (k:B ring) (h:real->B) M)
          ==> IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k,k) sg)))
                    (hecke_module_bar k h M t x) =
              hecke_module_bar k h M t
               (IMAGE (frag_extend (frag_of o
                         IMAGE (laurent_coeffmap (k,k) sg))) x)`
  (LABEL_TAC "gcm") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The eigenspace is a plane, stable under the Galois group. *)
  W(fun (asl,w) ->
    let bc,wl,gk,ga = mg_det_parts w in
    let sgv = `sg:B->B` in
    let hekk = mk_abs(`t:(num->num)->int`,mk_comb(rator gk,
      `\(x:num->mgd_jz) (n:num).
          hecke_module_bar (k:B ring) (h:real->B) M t (x n)`)) in
    MP_TAC(ISPECL
     [`M:num`; `fm:complex->complex`; `ps:num->bool`;
      `{l | prime l /\ ~(l divides M) /\ ~(l IN ps)}`; `lam:num`;
      `jzero (k:B ring) (h:real->B) M`;
      `hecke_module_bar (k:B ring) (h:real->B) M`;
      `group_carrier(galois_group (rational_field,(k:B ring)) (h:real->B))`;
      mk_abs(sgv,ga); `fK:C ring`; `j0:(num->int->bool)->C`;
      `ph:complex->C`; bc; mk_abs(sgv,gk); hekk; wl]
     EIGENPLANE_TATE_MODULE_ABSTRACT)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `s1:B->B` THEN DISCH_TAC THEN
      MATCH_MP_TAC GALOIS_GROUP_JZERO_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SMUL_COMM_CLASS_JZERO_OF_HECKE_OPERATORS_COMMUTE_BAR THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th ->
      let cj = CONJUNCTS th in
      LABEL_TAC "sub" (el 4 cj) THEN LABEL_TAC "pb" (el 5 cj) THEN
      LABEL_TAC "stab" (el 6 cj))] THEN
  (* A finite basis of the Tate module over the lam-adic integers: J_0(M)   *)
  (* has finitely many classes killed by lam.                               *)
  SUBGOAL_THEN
   `?bs. FINITE bs /\
         module_basis (padic_integer_ring lam)
          (tate_module (jzero (k:B ring) (h:real->B) M) lam,
           tate_module_smul (jzero k h M) lam) bs`
  (LABEL_TAC "bsx") THENL
   [MP_TAC(ISPECL [`jzero (k:B ring) (h:real->B) M`; `lam:num`]
      TATE_MODULE_FINITE_FREE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "ab" ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "pl" ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC JZERO_TORSION_FINITE THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "acf" ACCEPT_TAC; USE_THEN "alg" ACCEPT_TAC;
        USE_THEN "mz" ACCEPT_TAC;
        USE_THEN "pl" (ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ)];
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
    ALL_TAC] THEN
  (* J_0(M) is not trivial, because the eigenspace is a plane; so the      *)
  (* rational Tate module has a basis over its Hecke algebra; the          *)
  (* determinant of the matrix of the Frobenius element in it.             *)
  SUBGOAL_THEN `~(trivial_group(jzero (k:B ring) (h:real->B) M))`
   (fun ntr -> MP_TAC(REWRITE_RULE[ntr]
     (ISPECL [`k:B ring`; `h:real->B`; `M:num`; `lam:num`]
       RATIONAL_RANK_TWO_CYCLOTOMIC_FAMILY))) THENL
   [USE_THEN "pb" (CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(MP_TAC o SPEC `2` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] TATE_MODULE_BASE_CHANGE_PLANE_NONTRIVIAL)) THEN
    ASM_SIMP_TAC[LE_REFL; MODULE_PADIC_TATE_MODULE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rational_rank_two_cyclotomic;
                  rational_rank_two_cyclotomic_of] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:num->mgd_jz` (X_CHOOSE_THEN `b1:num->mgd_jz`
   (CONJUNCTS_THEN2 (LABEL_TAC "b01") (LABEL_TAC "bas" o CONJUNCT1)))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `lam:num`; `b0:num->mgd_jz`;
    `b1:num->mgd_jz`; `q:num`; `v:B->bool`; `m:B->bool`; `sg:B->B`]
   FROBENIUS_COORD_DET_EQ_OF_BASIS_RATIONAL_TATE_MODULE_JZERO_OF_NE) THEN
  ASM_REWRITE_TAC[rational_galois_rep] THEN DISCH_THEN(LABEL_TAC "deth") THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
        ==> hecke_gen l IN ring_carrier hecke_alg /\
            (ph:complex->C) (qcoefficient (&1) fm l) IN ring_carrier fK`
  (LABEL_TAC "famh") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[hecke_alg; hecke_gen; POLY_VAR; IN_ELIM_THM];
      USE_THEN "hph" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [ring_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The determinant. *)
  W(fun (asl,w) ->
    let bc,wl,gk,ga = mg_det_parts w in
    MP_TAC(ISPECL
     [`jzero (k:B ring) (h:real->B) M`;
      `hecke_module_bar (k:B ring) (h:real->B) M`; ga; `lam:num`;
      `fK:C ring`; `j0:(num->int->bool)->C`;
      `{l | prime l /\ ~(l divides M) /\ ~(l IN ps)}`;
      `\l:num. (ph:complex->C) (qcoefficient (&1) fm l)`;
      `b0:num->mgd_jz`; `b1:num->mgd_jz`; `q:num`; bc; gk; wl]
     EIGENPLANE_DET_TATE_MODULE_ABSTRACT)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (X_GEN_TAC `w:mgd_kz` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]));
    DISCH_THEN ACCEPT_TAC]);;

(* The eigenplane statement: for a newform of level M and a complete         *)
(* discrete valuation ring oo over the lam-adic integers there are the ring  *)
(* b, the plane with its basis of size 2, its Galois stability, the          *)
(* eigenvalues, the trace of a Frobenius element at a good prime (from its   *)
(* determinant and the Frobenius quadratic of the Tate module), the          *)
(* eigen-ideal off the level and the Hecke operators at the primes of the    *)
(* level, in the terms of FLT/mg_eigenplane.ml. In words: let k be an        *)
(* algebraically closed field that is algebraic over the rationals, fm a     *)
(* newform of weight 2 and level M with first coefficient 1, lam a prime, ps *)
(* a finite set of primes that holds lam and the primes of M, oo a complete  *)
(* discrete valuation ring of characteristic 0 with finite residue field and *)
(* lam in its maximal ideal, and iota a homomorphism into oo from the ring   *)
(* of the coefficients of fm at the primes outside ps. Then there is a       *)
(* complete discrete valuation ring b of characteristic 0 with finite        *)
(* residue field on the type num->P, finite over oo by an injective local    *)
(* homomorphism, with a homomorphism from the lam-adic integers, such that   *)
(* over every field of fractions fK of b the base change to fK of the Tate   *)
(* module of J_0(M) at lam has a submodule wl with a basis of size 2 that    *)
(* the Galois group of k over the rationals maps to itself, on which the     *)
(* Hecke operator at a prime l outside ps is the scalar of the l-th          *)
(* coefficient and a Frobenius element at l has that coefficient as trace,   *)
(* which the eigen-ideal of fm off the level kills, on which a Frobenius     *)
(* element at any prime q other than lam has determinant q, and on which the *)
(* Hecke operator at a prime q of the level is the scalar of the q-th        *)
(* coefficient, an integer in {0,1,-1}. The elements of J_0(M) over a field  *)
(* on B and of the base change of its Tate module to a field on C have       *)
(* abbreviations for this theorem only.                                      *)

new_type_abbrev("mgt_jz",
 `:((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;
new_type_abbrev("mgt_kz",`:(C#(num->mgt_jz)->num->int->bool)->bool`);;

do_list remove_type_abbrev ["mgt_jz"; "mgt_kz"];;

do_list remove_type_abbrev
 ["mgd_zp"; "mgd_qp"; "mgd_qt"; "mgd_kt"; "mgd_kv"; "mgd_jz"; "mgd_kz"];;
the_interface := mg_eigenplane_det_saved_interface;;
type_invention_error := mg_eigenplane_det_saved_tie;;
