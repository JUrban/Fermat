(* ========================================================================= *)
(* The places of the q-expansion function field of Gamma_H(M) over j = j0,   *)
(* for an algebraically closed field k in which M is invertible, are the     *)
(* orbits of the automorphisms of a curve E0 with j(E0) = j0 on the classes  *)
(* of its points of exact order M modulo +-H; the order of j - j0 at a place *)
(* is the size of its orbit.                                                 *)
(*                                                                           *)
(* The classes of points of order M of the curve of j-invariant t over a     *)
(* finite Galois extension of k(t) are the embeddings of the field of        *)
(* Gamma_H(M) over k(t); the places over j0 are the restrictions of one      *)
(* place W of the big field along these embeddings, two of them equal when   *)
(* the embeddings differ by the decomposition group of W; and the reduction  *)
(* at W carries the points of order M and the decomposition group to the     *)
(* points of order M of E0 and, up to sign, onto its automorphisms.          *)
(*                                                                           *)
(*   EC_POINT_EXACT_ORDER_EXISTS   a point of exact order n over an          *)
(*       algebraically closed field in which n is invertible.                *)
(*   GROUP_TORSION_SURJECTIVE_OF_INJECTIVE, GROUP_ELEMENT_ORDER_HOMOMORPHIC_ *)
(*   PREIMAGE, GROUP_HOMOMORPHISM_TORSION_BIJECTIVE   a homomorphism with no *)
(*       n-torsion in its kernel between groups with equally many n-torsion  *)
(*       elements is bijective on the n-torsion and lifts the elements of    *)
(*       order n.                                                            *)
(*   EXISTS_ALGCLOSED_OVER_TRANSCENDENTAL   an algebraically closed field,   *)
(*       algebraic over k(t) with t transcendental over k.                   *)
(*   FIELD_EXTENSION_TRANSCENDENTAL_SUBFIELD_GENERATED, EC_OFJ_SUBFIELD_     *)
(*   GENERATED_COEFFS   the curve of invariant t over the subfields that     *)
(*       contain t.                                                          *)
(*   TORSION_ORBIT_PLACES_QEXP_FIELD_GAMMAH_OF_TRANSC_J   the statement for  *)
(*       any algebraically closed field l algebraic over k(t), with the      *)
(*       places characterised directly.                                      *)
(*   EXISTS_ORBITMAP_TORSION_ORBIT_PLACES_QEXP_FIELD_GAMMAH   the            *)
(*       statement at the algebraic closure of k(j) inside an algebraic      *)
(*       closure of the field of Laurent series over k.                      *)
(* ========================================================================= *)

let mg_ram_orbits_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_mod_descent.ml";;
type_invention_error := false;;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/ecinertiared.ml";;
type_invention_error := false;;
needs "FLT/ecofjplacered.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "Multivariate/gamma.ml";;
prioritize_int();; prioritize_complex();;
prioritize_num();; prioritize_real();;
needs "Examples/mangoldt.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "100/dirichlet.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/mf_analysis.ml";;
needs "FLT/mf_level1.ml";;
needs "FLT/mf_structure.ml";;
needs "FLT/mf_gamma0.ml";;
needs "FLT/mf_hecke.ml";;
needs "FLT/mf_ramanujan.ml";;
needs "FLT/mf_lseries.ml";;
needs "FLT/mf_level.ml";;
needs "FLT/mf_heckealg.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_character.ml";;
needs "FLT/mf_heckechar.ml";;
needs "FLT/mf_eulerlevel.ml";;
needs "FLT/mf_lfunction.ml";;
needs "FLT/mf_lfunlevel.ml";;
needs "FLT/mf_lfunchar.ml";;
needs "FLT/mf_newform_late.ml";;
needs "FLT/mf_weil.ml";;
needs "FLT/mf_eulerconv.ml";;
needs "FLT/mf_heckesmall.ml";;
needs "FLT/mf_eischar.ml";;
needs "FLT/mf_eisspace.ml";;
needs "FLT/mf_eisconst.ml";;
needs "FLT/mf_eisbasis.ml";;
needs "FLT/mf_eisdim.ml";;
needs "FLT/mf_weierstrass.ml";;
needs "FLT/mf_eis2.ml";;
needs "FLT/mf_eis2char.ml";;
needs "FLT/mf_eis2basis.ml";;
needs "FLT/mf_eishecke.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/zsigmondy.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/mf_gamma0idx.ml";;
needs "FLT/mf_gamma02.ml";;
needs "FLT/mf_newform_level.ml";;
needs "FLT/mf_poincare.ml";;
needs "FLT/mf_serre.ml";;
needs "FLT/mf_ramanujanode.ml";;
needs "FLT/mf_taurec.ml";;
needs "FLT/mf_sturmcong.ml";;
needs "FLT/mf_leancore.ml";;
needs "FLT/mf_parhoms.ml";;
needs "FLT/mf_gamma0genus.ml";;
needs "FLT/mf_arith.ml";;
prioritize_num();; prioritize_real();;
prioritize_complex();; prioritize_int();;
needs "FLT/mf_gammah.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/mg_ram_classes.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "Algebra/dimension.ml";;
needs "Permutation/morelist.ml";;
needs "Permutation/permuted.ml";;
needs "Algebra/regular.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/dvr.ml";;
needs "Algebra/flatness.ml";;
needs "Library/sl2z.ml";;
needs "FLT/complexorders.ml";;
needs "FLT/riemannsurface.ml";;
needs "FLT/complexresidues.ml";;
needs "FLT/curveresdata.ml";;
needs "FLT/curvetracediff.ml";;
needs "FLT/curveresthm.ml";;
needs "FLT/curvetransport.ml";;
needs "FLT/curveweil.ml";;
needs "FLT/curvebcfibre.ml";;
needs "FLT/curvekahlerrr.ml";;
needs "FLT/curvehurwitz.ml";;
needs "FLT/curvebcplaces.ml";;
needs "FLT/curvebcnewplaces.ml";;
needs "FLT/curvebcgenus.ml";;
needs "FLT/curvedegree.ml";;
needs "FLT/curvemaps.ml";;
needs "FLT/curveplacevalues.ml";;
needs "FLT/localrings.ml";;
needs "FLT/curvetaylor.ml";;
needs "FLT/curvecomplex.ml";;
needs "FLT/modcurve_laurent.ml";;
needs "FLT/modcurve_jq.ml";;
needs "FLT/modcurve_x0.ml";;
needs "FLT/mf_jexpansion.ml";;
needs "FLT/mf_jpoly.ml";;
needs "FLT/mf_modpoly.ml";;
needs "FLT/mf_dedpsi.ml";;
needs "FLT/mf_modpolymin.ml";;
needs "FLT/mf_etaunit.ml";;
needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_x1.ml";;
needs "FLT/modcurve_jqcoeff.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/modcurve_frobplaces.ml";;
needs "FLT/modcurve_qexpfrobplace.ml";;
needs "FLT/modcurve_qexparithfrob.ml";;
prioritize_int();; prioritize_num();;
prioritize_real();; prioritize_complex();;
needs "FLT/ecsupersingj.ml";;
needs "FLT/mf_levelaut.ml";;
needs "FLT/cohlevel.ml";;
needs "FLT/mf_gamma0counts.ml";;
needs "FLT/modcurve_laurentindep.ml";;
needs "FLT/exterior.ml";;
needs "FLT/twochart.ml";;
needs "FLT/mf_levelhgauss.ml";;
needs "FLT/mf_fldefs.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
needs "FLT/modcurve_charlplace.ml";;
needs "FLT/ecssjperfect.ml";;
needs "Library/agm.ml";;
needs "FLT/xhdrdiamondfrob.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
type_invention_error := true;;

let mg_ram_orbits_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* The conjunct of a theorem that mentions the constant named s; and the     *)
(* elimination of a variable named s by an assumption "term = s".            *)

let MGRO_CONJ_WITH s th =
  find (fun c ->
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl c))
   (CONJUNCTS th);;

let MGRO_SUBST_VAR_TAC s =
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    let c = concl th in
    is_eq c && is_var(rand c) && fst(dest_var(rand c)) = s));;

(* ------------------------------------------------------------------------- *)
(* A point of exact order n on a curve over an algebraically closed          *)
(* field in which n is invertible.                                           *)
(* ------------------------------------------------------------------------- *)

let EC_POINT_EXACT_ORDER_EXISTS = prove
 (`!f a1 a2 a3 a4 a6:A n.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ ~(ring_char f divides n)
        ==> ?p. p IN group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
                group_element_order (ec_group(f,a1,a2,a3,a4,a6)) p = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORSION_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `n:num`]
    EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[ec_tors] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
    `{p | ec_curve(f:A ring,a1,a2,a3,a4,a6) p /\
          group_pow (ec_group(f,a1,a2,a3,a4,a6)) p n = NONE}`; `n:num`]
   TMA_ZBASIS) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(A#A)option` (X_CHOOSE_THEN `v:(A#A)option`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ind"))))) THEN
  SUBGOAL_THEN
   `(u:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `u:(A#A)option` THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE] THEN
  X_GEN_TAC `m:num` THEN EQ_TAC THEN DISCH_TAC THENL
   [REMOVE_THEN "ind" (MP_TAC o SPECL [`&m:int`; `&0:int`]) THEN
    ASM_SIMP_TAC[GROUP_NPOW; GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_ID;
                 GROUP_POW] THEN
    REWRITE_TAC[GSYM num_divides] THEN SIMP_TAC[];
    ASM_SIMP_TAC[GROUP_POW_EQ_ID] THEN
    TRANS_TAC DIVIDES_TRANS `n:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID] THEN ASM_SIMP_TAC[EC_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism between groups with finite n-torsion of the same size that *)
(* is injective on the n-torsion is onto the n-torsion.                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_TORSION_SURJECTIVE_OF_INJECTIVE = prove
 (`!(G:A group) (G':B group) (f:A->B) n.
     group_homomorphism (G,G') f /\
     FINITE {x | x IN group_carrier G /\ group_pow G x n = group_id G} /\
     FINITE {y | y IN group_carrier G' /\ group_pow G' y n = group_id G'} /\
     CARD {x | x IN group_carrier G /\ group_pow G x n = group_id G} =
     CARD {y | y IN group_carrier G' /\ group_pow G' y n = group_id G'} /\
     (!x y. x IN group_carrier G /\ y IN group_carrier G /\
            group_pow G x n = group_id G /\ group_pow G y n = group_id G /\
            f x = f y
            ==> x = y)
     ==> !y. y IN group_carrier G' /\ group_pow G' y n = group_id G'
             ==> ?x. x IN group_carrier G /\
                     group_pow G x n = group_id G /\ f x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{x:A | x IN group_carrier G /\ group_pow G x n = group_id G}`;
    `{y:B | y IN group_carrier G' /\ group_pow G' y n = group_id G'}`;
    `f:A->B`] SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; IN_IMAGE]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
    ASM_SMT_TAC[group_homomorphism];
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [ASM_MESON_TAC[]; MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* An algebraically closed field l over k with an element t transcendental   *)
(* over k such that l is algebraic over k(t): the algebraic closure of       *)
(* k(j) in an algebraic closure of the field of Laurent series over k.       *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ALGCLOSED_OVER_TRANSCENDENTAL = prove
 (`!(k:A ring).
     field k
     ==> ?(l:((((1->num)->A)#((1->num)->A)->bool)#num) ring) h t.
            algebraically_closed_field l /\ field_extension (k,l) h /\
            transcendental_over (k,l) h t /\
            algebraic_extension
             (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `field_extension (k,laurent_field k) (laurent_const (k:A ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_HOMOMORPHISM_IMP_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` MODULAR_JQ_TRANSCENDENTAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `laurent_field (k:A ring)`
    ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring`
   (X_CHOOSE_THEN
     `f:(((1->num)->A)#((1->num)->A)->bool)->
        (((1->num)->A)#((1->num)->A)->bool)#num`
     STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `h = (f:(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)#num) o laurent_const k` THEN
  ABBREV_TAC
   `t = (f:(((1->num)->A)#((1->num)->A)->bool)->
           (((1->num)->A)#((1->num)->A)->bool)#num) (modular_jq k)` THEN
  SUBGOAL_THEN
   `field_extension (k:A ring,l0) h /\
    (t:(((1->num)->A)#((1->num)->A)->bool)#num) IN ring_carrier l0 /\
    transcendental_over (k,l0) h t`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "t"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TRANSCENDENTAL_OVER_FIELD_EXTENSION_IMAGE THEN
      EXISTS_TAC `laurent_field (k:A ring)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated
          (l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring)
          (t INSERT
           IMAGE (h:A->(((1->num)->A)#((1->num)->A)->bool)#num)
                 (ring_carrier k))` THEN
  SUBGOAL_THEN
   `field_extension
     (kt,l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring) I`
  ASSUME_TAC THENL
   [EXPAND_TAC "kt" THEN ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ABBREV_TAC
   `l = subfield_generated
         (l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring)
         {z | algebraic_over (kt,l0) I z}` THEN
  SUBGOAL_THEN
   `{z | algebraic_over (kt,l0) I z} =
    ring_carrier (l:((((1->num)->A)#((1->num)->A)->bool)#num) ring)`
  (LABEL_TAC "cl") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "l" THEN
    MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    MATCH_MP_TAC SUBFIELD_OF_ALGEBRAIC_OVER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:(((1->num)->A)#((1->num)->A)->bool)#num) INSERT
    IMAGE (h:A->(((1->num)->A)#((1->num)->A)->bool)#num) (ring_carrier k)
    SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS
     `ring_carrier
       (kt:((((1->num)->A)#((1->num)->A)->bool)#num) ring)` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "kt" THEN
      MP_TAC(ISPECL
       [`l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
        `(t:(((1->num)->A)#((1->num)->A)->bool)#num) INSERT
         IMAGE (h:A->(((1->num)->A)#((1->num)->A)->bool)#num)
               (ring_carrier k)`] SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
      MATCH_MP_TAC(SET_RULE
       `(s:B->bool) SUBSET c ==> c INTER s SUBSET u ==> s SUBSET u`) THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; IN_IMAGE];
      MP_TAC(ISPECL
       [`I:(((1->num)->A)#((1->num)->A)->bool)#num->
           (((1->num)->A)#((1->num)->A)->bool)#num`;
        `kt:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
        `l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring`]
       ALGEBRAIC_OVER_IMAGE_SUBSET) THEN
      ASM_REWRITE_TAC[IMAGE_I]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension
     (k:A ring,l:((((1->num)->A)#((1->num)->A)->bool)#num) ring)
     (h:A->(((1->num)->A)#((1->num)->A)->bool)#num)`
  ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (l:((((1->num)->A)#((1->num)->A)->bool)#num) ring,
      l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN EXPAND_TAC "l" THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`l:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
    `h:A->(((1->num)->A)#((1->num)->A)->bool)#num`;
    `t:(((1->num)->A)#((1->num)->A)->bool)#num`] THEN
  SUBGOAL_THEN
   `subfield_generated
     (l:((((1->num)->A)#((1->num)->A)->bool)#num) ring)
     (t INSERT IMAGE (h:A->(((1->num)->A)#((1->num)->A)->bool)#num)
                     (ring_carrier k)) = kt`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
      `(t:(((1->num)->A)#((1->num)->A)->bool)#num) INSERT
       IMAGE (h:A->(((1->num)->A)#((1->num)->A)->bool)#num)
             (ring_carrier k)`;
      `{z | algebraic_over
             (kt,l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring)
             I z}`] SUBFIELD_GENERATED_IDEMPOT_GEN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "l" THEN MATCH_MP_TAC ALGEBRAIC_CLOSURE_SUBFIELD_ALGCLOSED THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[transcendental_over] THEN CONJ_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`h:A->(((1->num)->A)#((1->num)->A)->bool)#num`;
      `I:(((1->num)->A)#((1->num)->A)->bool)#num->
         (((1->num)->A)#((1->num)->A)->bool)#num`;
      `k:A ring`;
      `l:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
      `l0:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
      `t:(((1->num)->A)#((1->num)->A)->bool)#num`]
     ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM SET_TAC[];
        ASM_SMT_TAC[field_extension; ring_monomorphism];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SMT_TAC[transcendental_over]];
    EXPAND_TAC "l" THEN
    MATCH_MP_TAC ALGEBRAIC_EXTENSION_SUBFIELD_GENERATED_ALGEBRAIC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* An element with x^n = 1 whose image under a homomorphism has order n has  *)
(* order n; and a homomorphism of an abelian group with no n-torsion in its  *)
(* kernel, between groups with equally many n-torsion elements, is           *)
(* bijective on the n-torsion and lifts every element of order n to an       *)
(* element of order n.                                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_ELEMENT_ORDER_HOMOMORPHIC_PREIMAGE = prove
 (`!(G:A group) (G':B group) (f:A->B) n x.
     group_homomorphism (G,G') f /\ x IN group_carrier G /\
     group_pow G x n = group_id G /\ group_element_order G' (f x) = n
     ==> group_element_order G x = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_ELEMENT_ORDER_HOMOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[]]);;

let GROUP_HOMOMORPHISM_TORSION_BIJECTIVE = prove
 (`!(G:A group) (G':B group) (f:A->B) n.
     abelian_group G /\ group_homomorphism (G,G') f /\
     (!x. x IN group_carrier G /\ group_pow G x n = group_id G /\
          f x = group_id G'
          ==> x = group_id G) /\
     FINITE {x | x IN group_carrier G /\ group_pow G x n = group_id G} /\
     FINITE {y | y IN group_carrier G' /\ group_pow G' y n = group_id G'} /\
     CARD {x | x IN group_carrier G /\ group_pow G x n = group_id G} =
     CARD {y | y IN group_carrier G' /\ group_pow G' y n = group_id G'}
     ==> (!x y. x IN group_carrier G /\ y IN group_carrier G /\
                group_pow G x n = group_id G /\ group_pow G y n = group_id G /\
                f x = f y
                ==> x = y) /\
         (!y. y IN group_carrier G' /\ group_pow G' y n = group_id G'
              ==> ?x. x IN group_carrier G /\
                      group_pow G x n = group_id G /\ f x = y) /\
         (!y. y IN group_carrier G' /\ group_element_order G' y = n
              ==> ?x. x IN group_carrier G /\
                      group_element_order G x = n /\ f x = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ker") STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G /\
          group_pow G x n = group_id G /\ group_pow G y n = group_id G /\
          (f:A->B) x = f y
          ==> x = y`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`] GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "ker" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[group_div; ABELIAN_GROUP_MUL_POW; GROUP_INV;
                   GSYM GROUP_INV_POW; GROUP_INV_ID; GROUP_MUL_LID;
                   GROUP_ID];
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
      ASM_SMT_TAC[GROUP_DIV_REFL; group_homomorphism; SUBSET; IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G' /\ group_pow G' y n = group_id G'
        ==> ?x. x IN group_carrier G /\
                group_pow G x n = group_id G /\ (f:A->B) x = y`
  (LABEL_TAC "surj") THENL
   [MATCH_MP_TAC GROUP_TORSION_SURJECTIVE_OF_INJECTIVE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  REMOVE_THEN "surj" (MP_TAC o SPEC `y:B`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_ELEMENT_ORDER_HOMOMORPHIC_PREIMAGE THEN
  MAP_EVERY EXISTS_TAC [`G':B group`; `f:A->B`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element t transcendental over k stays so in every subfield generated   *)
(* by a set that contains t and the constants; and the members of a set of   *)
(* extensions of homomorphisms.                                              *)
(* ------------------------------------------------------------------------- *)

let FIELD_EXTENSION_TRANSCENDENTAL_SUBFIELD_GENERATED = prove
 (`!(k:A ring) (l:B ring) h t u.
     field_extension (k,l) h /\ transcendental_over (k,l) h t /\
     t INSERT IMAGE h (ring_carrier k) SUBSET u
     ==> field_extension (k,subfield_generated l u) h /\
         transcendental_over (k,subfield_generated l u) h t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,subfield_generated (l:B ring) u) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier (subfield_generated l u)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `u:B->bool`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[transcendental_over];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[transcendental_over] THEN
  MP_TAC(ISPECL
   [`h:A->B`; `I:B->B`; `k:A ring`; `subfield_generated (l:B ring) u`;
    `l:B ring`; `t:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
  REWRITE_TAC[I_O_ID; I_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      MATCH_MP_TAC FIELD_EXTENSION_IMP_MONOMORPHISM THEN
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[transcendental_over]]);;

let IN_RING_HOMOMORPHISM_EXTENSIONS_IMP = prove
 (`!(k:A ring) (l:B ring) (m:C ring) h sg f.
     f IN ring_homomorphism_extensions (k,l,m) (h,sg)
     ==> ring_homomorphism (l,m) f /\
         (!x. x IN ring_carrier k ==> f (h x) = sg x) /\
         (!x. ~(x IN ring_carrier l) ==> f x = ARB)`,
  REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM; IN_EXTENSIONAL] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A function that is ARB outside s and agrees with f on s is the            *)
(* restriction of f to s.                                                    *)
(* ------------------------------------------------------------------------- *)

let RESTRICTION_EQ_OF_EXTENSIONAL = prove
 (`!s (f:A->B) sg.
     (!x. ~(x IN s) ==> sg x = ARB) /\ (!x. x IN s ==> f x = sg x)
     ==> RESTRICTION s f = sg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let EXTENSIONAL_EQ_RESTRICTION = prove
 (`!s (f:A->B) sg.
     (!x. ~(x IN s) ==> sg x = ARB) /\ (!x. x IN s ==> sg x = f x)
     ==> sg = RESTRICTION s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The curve of invariant t, t not 0 or 1728, has the same coefficients      *)
(* over any two subfields of l that contain t.                               *)
(* ------------------------------------------------------------------------- *)

let EC_OFJ_SUBFIELD_GENERATED_COEFFS = prove
 (`!(l:A ring) u v t.
     field l /\ ~(t = ring_0 l) /\ ~(t = ring_of_num l 1728) /\
     t IN ring_carrier (subfield_generated l u) /\
     t IN ring_carrier (subfield_generated l v)
     ==> ?c1 c2 c3 c4 c6.
           ec_ofj (subfield_generated l u) t =
           (subfield_generated l u,c1,c2,c3,c4,c6) /\
           ec_ofj (subfield_generated l v) t =
           (subfield_generated l v,c1,c2,c3,c4,c6) /\
           c1 IN ring_carrier (subfield_generated l u) /\
           c2 IN ring_carrier (subfield_generated l u) /\
           c3 IN ring_carrier (subfield_generated l u) /\
           c4 IN ring_carrier (subfield_generated l u) /\
           c6 IN ring_carrier (subfield_generated l u) /\
           c1 IN ring_carrier (subfield_generated l v) /\
           c2 IN ring_carrier (subfield_generated l v) /\
           c3 IN ring_carrier (subfield_generated l v) /\
           c4 IN ring_carrier (subfield_generated l v) /\
           c6 IN ring_carrier (subfield_generated l v)`,
  let lemma = prove
   (`!(f:A ring) t.
        t IN ring_carrier f
        ==> ring_sub f t (ring_of_num f 1728) IN ring_carrier f /\
            ring_0 f IN ring_carrier f /\
            ring_mul f (ring_neg f (ring_of_num f 36))
                       (ring_pow f (ring_sub f t (ring_of_num f 1728)) 3)
            IN ring_carrier f /\
            ring_neg f (ring_pow f (ring_sub f t (ring_of_num f 1728)) 5)
            IN ring_carrier f`,
    SIMP_TAC[RING_SUB; RING_OF_NUM; RING_0; RING_MUL; RING_NEG; RING_POW])
  and ops = [CONJUNCT2 SUBFIELD_GENERATED; RING_SUB_SUBFIELD_GENERATED;
             RING_OF_NUM_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub l (t:A) (ring_of_num l 1728)`; `ring_0 (l:A ring)`;
    `ring_0 (l:A ring)`;
    `ring_mul l (ring_neg l (ring_of_num l 36))
                (ring_pow l (ring_sub l (t:A) (ring_of_num l 1728)) 3)`;
    `ring_neg l (ring_pow l (ring_sub l (t:A) (ring_of_num l 1728)) 5)`] THEN
  MP_TAC(ISPECL [`subfield_generated (l:A ring) u`; `t:A`] lemma) THEN
  MP_TAC(ISPECL [`subfield_generated (l:A ring) v`; `t:A`] lemma) THEN
  MP_TAC(ISPECL [`subfield_generated (l:A ring) u`; `t:A`]
    EC_OFJ_GENERIC) THEN
  MP_TAC(ISPECL [`subfield_generated (l:A ring) v`; `t:A`]
    EC_OFJ_GENERIC) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC(ec_ofj_generic :: ops) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement over any algebraically closed field l that is algebraic     *)
(* over k(t), t transcendental over k. The reduction of the curve of         *)
(* invariant t at a place W0 over j0 of a finite Galois extension om of      *)
(* k(t) is bijective on the M-torsion and carries the decomposition group    *)
(* of W0 onto the automorphisms of E0 up to sign; the points of order M of   *)
(* the curve over om give the embeddings of the field of Gamma_H(M) into om  *)
(* over k(t), and the places over j0 are the restrictions of W0 along the    *)
(* embeddings, with the order of j - j0 counting the embeddings of a place.  *)
(* ------------------------------------------------------------------------- *)

let TORSION_ORBIT_PLACES_QEXP_FIELD_GAMMAH_OF_TRANSC_J = prove
 (`!(k:A ring) (l:B ring) h t M (H:num->bool) a1 a2 a3 a4 a6.
     algebraically_closed_field k /\ algebraically_closed_field l /\
     field_extension (k,l) h /\ transcendental_over (k,l) h t /\
     algebraic_extension
      (subfield_generated l (t INSERT IMAGE h (ring_carrier k)),l) I /\
     ~(M = 0) /\ ~(ring_of_num k M = ring_0 k) /\ zmod_unit_subgroup M H /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
     modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H))
     ==> ?plc.
          (!s. (?P. P IN ec_points (k,a1,a2,a3,a4,a6) /\
                    group_element_order (ec_group (k,a1,a2,a3,a4,a6)) P = M /\
                    s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) P u |
                         u | ?v. v IN H /\
                                 ((&u:int == &v) (mod &M) \/
                                  (&u:int == -- &v) (mod &M))})
               ==> curve_place (k,qexp_function_field_c k (gammaH M H))
                               (laurent_const k) (plc s) /\
                   &0 < curve_ord (qexp_function_field_c k (gammaH M H))
                          (plc s)
                          (ring_sub (laurent_field k) (modular_jq k)
                            (laurent_const k
                              (ec_jinv (k,a1,a2,a3,a4,a6))))) /\
          (!w. curve_place (k,qexp_function_field_c k (gammaH M H))
                           (laurent_const k) w /\
               &0 < curve_ord (qexp_function_field_c k (gammaH M H)) w
                      (ring_sub (laurent_field k) (modular_jq k)
                        (laurent_const k (ec_jinv (k,a1,a2,a3,a4,a6))))
               ==> ?s. (?P. P IN ec_points (k,a1,a2,a3,a4,a6) /\
                            group_element_order
                             (ec_group (k,a1,a2,a3,a4,a6)) P = M /\
                            s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) P u |
                                 u | ?v. v IN H /\
                                         ((&u:int == &v) (mod &M) \/
                                          (&u:int == -- &v) (mod &M))}) /\
                       plc s = w) /\
          (!s s'. (?P. P IN ec_points (k,a1,a2,a3,a4,a6) /\
                       group_element_order
                        (ec_group (k,a1,a2,a3,a4,a6)) P = M /\
                       s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) P u |
                            u | ?v. v IN H /\
                                    ((&u:int == &v) (mod &M) \/
                                     (&u:int == -- &v) (mod &M))}) /\
                  (?P. P IN ec_points (k,a1,a2,a3,a4,a6) /\
                       group_element_order
                        (ec_group (k,a1,a2,a3,a4,a6)) P = M /\
                       s' = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) P u |
                             u | ?v. v IN H /\
                                     ((&u:int == &v) (mod &M) \/
                                      (&u:int == -- &v) (mod &M))})
                  ==> (plc s = plc s' <=>
                       ?c. c IN ec_covs k /\
                           ec_cov (k,a1,a2,a3,a4,a6) c = (k,a1,a2,a3,a4,a6) /\
                           !P. P IN s ==> ec_cov_point k c P IN s')) /\
          (!s. (?P. P IN ec_points (k,a1,a2,a3,a4,a6) /\
                    group_element_order (ec_group (k,a1,a2,a3,a4,a6)) P = M /\
                    s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) P u |
                         u | ?v. v IN H /\
                                 ((&u:int == &v) (mod &M) \/
                                  (&u:int == -- &v) (mod &M))})
               ==> curve_ord (qexp_function_field_c k (gammaH M H)) (plc s)
                     (ring_sub (laurent_field k) (modular_jq k)
                        (laurent_const k (ec_jinv (k,a1,a2,a3,a4,a6)))) =
                   &(CARD {s' | (?P. P IN ec_points (k,a1,a2,a3,a4,a6) /\
                                     group_element_order
                                      (ec_group (k,a1,a2,a3,a4,a6)) P = M /\
                                     s' = {group_pow
                                            (ec_group (k,a1,a2,a3,a4,a6)) P u |
                                           u | ?v. v IN H /\
                                                   ((&u:int == &v) (mod &M) \/
                                                    (&u:int == -- &v)
                                                    (mod &M))}) /\
                                plc s' = plc s}))`,
  REPEAT GEN_TAC THEN
  (* The exponents: the residues +-h, h in H, as a set hp. *)
  SUBGOAL_THEN
   `?hp. !u. (?v. v IN (H:num->bool) /\
                  ((&u:int == &v) (mod &M) \/ (&u:int == -- &v) (mod &M))) <=>
             u IN hp`
  (X_CHOOSE_THEN `hp:num->bool`
    (fun th -> REWRITE_TAC[th] THEN LABEL_TAC "hpdef" th))
  THENL
   [EXISTS_TAC
     `{u | ?v. v IN (H:num->bool) /\
               ((&u:int == &v) (mod &M) \/ (&u:int == -- &v) (mod &M))}` THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`M:num`; `H:num->bool`; `hp:num->bool`]
    ZMOD_UNIT_SUBGROUP_PM_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The fields k, l, the element t and the field KT = k(t). *)
  SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier l /\ ~(t = ring_0 l) /\
    ~(t = ring_of_num l 1728)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
    SUBGOAL_THEN `!c. c IN ring_carrier k ==> ~(t = (h:A->B) c)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ALGEBRAIC_OVER_IMAGE; transcendental_over]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `ring_0 (k:A ring)`);
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_of_num (k:A ring) 1728`)] THEN
    REWRITE_TAC[RING_0; RING_OF_NUM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ec_jinv (k:A ring,a1,a2,a3,a4,a6) IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_jinv; ec_c4; ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN
    RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides M)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC
   `KT = subfield_generated (l:B ring)
          (t INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`;
                 `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
    FIELD_EXTENSION_TRANSCENDENTAL_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN STRIP_TAC THEN
  (* The finite Galois extension om of KT with the M-torsion and the       *)
  (* reduction at every place.                                             *)
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `M:num`]
    EXISTS_EQUIVARIANT_TORSION_REDUCTION_OFJ_FORALL_PLACE_REDUCEHOM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sf:B->bool` (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fino") (CONJUNCTS_THEN2 (LABEL_TAC "cardo")
      (LABEL_TAC "place"))))) THEN
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I] THEN STRIP_TAC THEN
  ABBREV_TAC `om = subfield_generated (l:B ring) sf` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `sf:B->bool`]
    FIELD_EXTENSION_TRANSCENDENTAL_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier KT`
  ASSUME_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[transcendental_over];
      ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_carrier (KT:B ring) SUBSET ring_carrier (om:B ring)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `sf:B->bool`]
      CARRIER_SUBFIELD_GENERATED_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier om`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated (om:B ring)
      (t INSERT IMAGE (h:A->B) (ring_carrier k)) = KT`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["om"; "KT"] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field (KT:B ring) /\ field (om:B ring) /\
    (t:B) IN ring_carrier KT /\ t IN ring_carrier om /\
    ring_homomorphism (k:A ring,KT) h /\ ring_homomorphism (k,om) h /\
    ring_monomorphism (KT,om) (I:B->B) /\
    ring_homomorphism (KT,om) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; transcendental_over;
                  FINITE_IMP_FIELD_EXTENSION; FIELD_EXTENSION_IMP_MONOMORPHISM;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  (* The curve of invariant t: the same coefficients over KT and om. *)
  MP_TAC(ISPECL [`l:B ring`; `sf:B->bool`;
                 `(t:B) INSERT IMAGE (h:A->B) (ring_carrier k)`; `t:B`]
    EC_OFJ_SUBFIELD_GENERATED_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:B` (X_CHOOSE_THEN `c2:B` (X_CHOOSE_THEN `c3:B`
   (X_CHOOSE_THEN `c4:B` (X_CHOOSE_THEN `c6:B`
     (CONJUNCTS_THEN2 (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
       (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `~(ec_disc (om:B ring,c1,c2,c3,c4,c6) = ring_0 om) /\
    ~(ec_disc (KT:B ring,c1,c2,c3,c4,c6) = ring_0 KT) /\
    ec_jinv (KT:B ring,c1,c2,c3,c4,c6) = t`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`om:B ring`; `t:B`] EC_OFJ_DISC_UNIT) THEN
    MP_TAC(ISPECL [`KT:B ring`; `t:B`] EC_OFJ_DISC_UNIT) THEN
    MP_TAC(ISPECL [`KT:B ring`; `t:B`] EC_OFJ_JINV) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* Normal forms: the points are the members of ec_points, the unit of    *)
  (* the groups is NONE.                                                   *)
  SUBGOAL_THEN
   `group_carrier (ec_group (om:B ring,c1,c2,c3,c4,c6)) =
    ec_points (om,c1,c2,c3,c4,c6) /\
    group_id (ec_group (om:B ring,c1,c2,c3,c4,c6)) = NONE /\
    group_carrier (ec_group (k:A ring,a1,a2,a3,a4,a6)) =
    ec_points (k,a1,a2,a3,a4,a6) /\
    group_id (ec_group (k:A ring,a1,a2,a3,a4,a6)) = NONE`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[EC_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!P. ec_curve (om:B ring,c1,c2,c3,c4,c6) P <=>
         P IN ec_points (om,c1,c2,c3,c4,c6)) /\
    (!P. ec_curve (k:A ring,a1,a2,a3,a4,a6) P <=>
         P IN ec_points (k,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN] THEN
    ASM_SIMP_TAC[EC_POINTS_NONSINGULAR; ec_nonsingular];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P | P IN ec_points (om:B ring,c1,c2,c3,c4,c6) /\
                group_pow (ec_group (om,c1,c2,c3,c4,c6)) P M = NONE} /\
    CARD {P | P IN ec_points (om:B ring,c1,c2,c3,c4,c6) /\
              group_pow (ec_group (om,c1,c2,c3,c4,c6)) P M = NONE} =
    M EXP 2`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "fino" MP_TAC THEN REMOVE_THEN "cardo" MP_TAC THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `M:num`]
    EC_TORSION_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (ec_group (om:B ring,c1,c2,c3,c4,c6))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* A place W0 of om over j0, with its maximal ideal. *)
  MP_TAC(ISPECL [`k:A ring`; `om:B ring`; `h:A->B`; `t:B`;
                 `ec_jinv (k:A ring,a1,a2,a3,a4,a6)`]
    CURVE_PLACE_EXISTS_ORD_POS_SUB_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_SEPARABLE_EXTENSION]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W0:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?m0. maximal_ideal (subring_generated (om:B ring) W0) m0`
  (X_CHOOSE_TAC `m0:B->bool`) THENL
   [ASM_MESON_TAC[CURVE_PLACE_MAXIMAL_IDEAL]; ALL_TAC] THEN
  (* The reduction theta at W0 and the map rho of the decomposition group. *)
  SUBGOAL_THEN
   `?(theta:(B#B)option->(A#A)option) (rho:(B->B)->A#A#A#A).
      group_homomorphism
       (ec_group (om:B ring,c1,c2,c3,c4,c6),
        ec_group (k:A ring,a1,a2,a3,a4,a6)) theta /\
      (!P. P IN ec_points (om,c1,c2,c3,c4,c6) /\
           group_pow (ec_group (om,c1,c2,c3,c4,c6)) P M = NONE /\
           theta P = NONE
           ==> P = NONE) /\
      (!sg. sg IN group_carrier (galois_group (KT:B ring,om) I) /\
           IMAGE sg (W0:B->bool) = W0
           ==> rho sg IN ec_aut (k,a1,a2,a3,a4,a6)) /\
      (!sg P. (sg IN group_carrier (galois_group (KT,om) I) /\
              IMAGE sg W0 = W0) /\
             P IN ec_points (om,c1,c2,c3,c4,c6)
             ==> ec_cov_point k (rho sg) (theta P) = theta (ec_map sg P)) /\
      (!c. c IN ec_aut (k,a1,a2,a3,a4,a6)
           ==> ?sg. (sg IN group_carrier (galois_group (KT,om) I) /\
                    IMAGE sg W0 = W0) /\
                   ((!P. P IN ec_points (om,c1,c2,c3,c4,c6)
                         ==> ec_cov_point k c (theta P) =
                             theta (ec_map sg P)) \/
                    (!P. P IN ec_points (om,c1,c2,c3,c4,c6)
                         ==> ec_cov_point k c (theta P) =
                             group_inv (ec_group (k,a1,a2,a3,a4,a6))
                                       (theta (ec_map sg P)))))`
  (X_CHOOSE_THEN `theta:(B#B)option->(A#A)option`
    (X_CHOOSE_THEN `rho:(B->B)->A#A#A#A`
      (CONJUNCTS_THEN2 (LABEL_TAC "thom") (CONJUNCTS_THEN2 (LABEL_TAC "ker")
        (CONJUNCTS_THEN2 (LABEL_TAC "rhoaut")
          (CONJUNCTS_THEN2 (LABEL_TAC "equi") (LABEL_TAC "pm")))))))
  THENL
   [REMOVE_THEN "place" (MP_TAC o SPECL
     [`ec_jinv (k:A ring,a1,a2,a3,a4,a6)`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
      `a6:A`; `W0:B->bool`; `m0:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`b1:B`; `b2:B`; `b3:B`; `b4:B`; `b6:B`; `kappa:B#B#B#B`;
      `e:(B->bool)->A`; `gma:A#A#A#A`; `theta:(B#B)option->(A#A)option`;
      `rho:(B->B)->A#A#A#A`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; ec_tors] THEN
    DISCH_THEN(fun th ->
      MAP_EVERY EXISTS_TAC
       [`theta:(B#B)option->(A#A)option`; `rho:(B->B)->A#A#A#A`] THEN
      REWRITE_TAC[th] THEN
      MP_TAC(SPEC `M:num` (MGRO_CONJ_WITH "ring_char" th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* theta is bijective on the M-torsion and lifts the points of order M. *)
  MP_TAC(ISPECL
   [`ec_group (om:B ring,c1,c2,c3,c4,c6)`;
    `ec_group (k:A ring,a1,a2,a3,a4,a6)`;
    `theta:(B#B)option->(A#A)option`; `M:num`]
   GROUP_HOMOMORPHISM_TORSION_BIJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inj")
    (CONJUNCTS_THEN2 (LABEL_TAC "surj") (LABEL_TAC "lift"))) THEN
  (* The Galois group acts on the points and keeps the orders. *)
  SUBGOAL_THEN
   `!sg x. sg IN group_carrier (galois_group (KT:B ring,om:B ring) I) /\
          x IN ec_points (om,c1,c2,c3,c4,c6)
          ==> ec_map sg x IN ec_points (om,c1,c2,c3,c4,c6) /\
              group_element_order (ec_group (om,c1,c2,c3,c4,c6))
                                  (ec_map sg x) =
              group_element_order (ec_group (om,c1,c2,c3,c4,c6)) x`
  (LABEL_TAC "gmap") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`KT:B ring`; `om:B ring`; `I:B->B`; `c1:B`; `c2:B`;
                   `c3:B`; `c4:B`; `c6:B`; `sg:B->B`]
      EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[group_automorphism] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  (* The embeddings of the field of Gamma_H(M) given by the points of      *)
  (* order M.                                                              *)
  MP_TAC(ISPECL
   [`k:A ring`; `M:num`; `H:num->bool`; `KT:B ring`; `om:B ring`; `h:A->B`;
    `I:B->B`; `c1:B`; `c2:B`; `c3:B`; `c4:B`; `c6:B`]
   EXISTS_NATURAL_DIAMOND_ALGHOM_QEXP_FIELD_GAMMAH_OF_TRANSC_J) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `Ps:(B#B)option->(((1->num)->A)#((1->num)->A)->bool)->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "ps1") (CONJUNCTS_THEN2 (LABEL_TAC "ps2")
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ps4")
       (CONJUNCTS_THEN2 (LABEL_TAC "ps5") (LABEL_TAC "ps6"))))))) THEN
  (* The field of Gamma_H(M) over k, and one embedding. *)
  SUBGOAL_THEN
   `field_extension (k:A ring,qexp_function_field_c k (gammaH M H))
                    (laurent_const k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    REWRITE_TAC[SUBSET_UNION] THEN
    MATCH_MP_TAC FIELD_HOMOMORPHISM_IMP_EXTENSION THEN
    ASM_SIMP_TAC[LAURENT_FIELD; LAURENT_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k:A ring,qexp_function_field_c k (gammaH M H))
                      (laurent_const k) /\
    ring_sub (qexp_function_field_c (k:A ring) (gammaH M H)) =
    ring_sub (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[QEXP_FUNCTION_FIELD_C; RING_SUB_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Q0. Q0 IN ec_points (om:B ring,c1,c2,c3,c4,c6) /\
         group_element_order (ec_group (om,c1,c2,c3,c4,c6)) Q0 = M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `M:num`] EC_POINT_EXACT_ORDER_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "lift" (fun th -> SMT_TAC[th]);
    ALL_TAC] THEN
  MGRO_USE_TAC "ps1" [`Q0:(B#B)option`] THEN STRIP_TAC THEN
  (* Every embedding is algebraic, and pulls W0 back to a place. *)
  SUBGOAL_THEN
   `!sg. ring_homomorphism
         (qexp_function_field_c (k:A ring) (gammaH M H),om:B ring) sg /\
        (!c. c IN ring_carrier k ==> sg (laurent_const k c) = (h:A->B) c) /\
        sg (modular_jq k) = t
        ==> algebraic_extension (qexp_function_field_c k (gammaH M H),om) sg`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    MP_TAC(ISPECL
     [`k:A ring`; `qexp_function_field_c (k:A ring) (gammaH M H)`;
      `om:B ring`; `laurent_const (k:A ring)`; `h:A->B`;
      `modular_jq (k:A ring)`; `t:B`;
      `sg:(((1->num)->A)#((1->num)->A)->bool)->B`]
     CURVE_GALOIS_EMBEDDING_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. ring_homomorphism
         (qexp_function_field_c (k:A ring) (gammaH M H),om:B ring) sg /\
        (!c. c IN ring_carrier k ==> sg (laurent_const k c) = (h:A->B) c) /\
        sg (modular_jq k) = t
        ==> curve_place (k,qexp_function_field_c k (gammaH M H))
              (laurent_const k)
              {y | y IN ring_carrier (qexp_function_field_c k (gammaH M H)) /\
                   sg y IN (W0:B->bool)}`
  (LABEL_TAC "cvp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `qexp_function_field_c (k:A ring) (gammaH M H)`;
      `om:B ring`; `laurent_const (k:A ring)`; `h:A->B`;
      `modular_jq (k:A ring)`; `t:B`; `ec_jinv (k:A ring,a1,a2,a3,a4,a6)`;
      `sg:(((1->num)->A)#((1->num)->A)->bool)->B`; `W0:B->bool`]
     CURVE_GALOIS_EMBEDDING_PLACE) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* The places of the field over j0 through the embeddings. *)
  MP_TAC(ISPECL
   [`k:A ring`; `qexp_function_field_c (k:A ring) (gammaH M H)`;
    `om:B ring`; `laurent_const (k:A ring)`; `h:A->B`;
    `modular_jq (k:A ring)`; `t:B`; `ec_jinv (k:A ring,a1,a2,a3,a4,a6)`;
    `(Ps:(B#B)option->(((1->num)->A)#((1->num)->A)->bool)->B) Q0`;
    `W0:B->bool`]
   CURVE_GALOIS_COVER_PLACES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cv2")
    (CONJUNCTS_THEN2 (LABEL_TAC "cv3") (CONJUNCTS_THEN2 (LABEL_TAC "cv4")
      (LABEL_TAC "cv5"))))) THEN
  (* The bookkeeping: classes of points of order M of E0 and places. *)
  MP_TAC(ISPECL
   [`ec_group (om:B ring,c1,c2,c3,c4,c6)`;
    `ec_group (k:A ring,a1,a2,a3,a4,a6)`;
    `theta:(B#B)option->(A#A)option`; `M:num`; `hp:num->bool`;
    `{sg | sg IN group_carrier (galois_group (KT:B ring,om:B ring) I) /\
          IMAGE sg (W0:B->bool) = W0}`;
    `ec_map:(B->B)->(B#B)option->(B#B)option`;
    `ec_aut (k:A ring,a1,a2,a3,a4,a6)`;
    `ec_cov_point (k:A ring)`;
    `rho:(B->B)->A#A#A#A`;
    `{g' | g' IN ring_homomorphism_extensions
                  (k:A ring,qexp_function_field_c k (gammaH M H),om:B ring)
                  (laurent_const k,(h:A->B)) /\
           g' (modular_jq k) = (t:B)}`;
    `\x. RESTRICTION
          (ring_carrier (qexp_function_field_c (k:A ring) (gammaH M H)))
          ((Ps:(B#B)option->(((1->num)->A)#((1->num)->A)->bool)->B) x)`;
    `\(sg:B->B) (psi:(((1->num)->A)#((1->num)->A)->bool)->B).
        RESTRICTION
         (ring_carrier (qexp_function_field_c (k:A ring) (gammaH M H)))
         (sg o psi)`;
    `\(psi:(((1->num)->A)#((1->num)->A)->bool)->B).
        {y | y IN ring_carrier
                   (qexp_function_field_c (k:A ring) (gammaH M H)) /\
             psi y IN (W0:B->bool)}`;
    `{w | curve_place (k:A ring,qexp_function_field_c k (gammaH M H))
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (ring_sub (laurent_field k) (modular_jq k)
                    (laurent_const k (ec_jinv (k,a1,a2,a3,a4,a6))))}`;
    `\w. curve_ord (qexp_function_field_c (k:A ring) (gammaH M H)) w
           (ring_sub (laurent_field k) (modular_jq k)
              (laurent_const k (ec_jinv (k,a1,a2,a3,a4,a6))))`]
   TORSION_ORBIT_PLACES_ASSEMBLE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [(* the exponents; theta on the M-torsion *)
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      (* the decomposition group acts on the points of order M *)
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`sg:B->B`; `x:(B#B)option`] THEN STRIP_TAC THEN
      MGRO_USE_TAC "gmap" [`sg:B->B`; `x:(B#B)option`] THEN STRIP_TAC THEN
      MGRO_USE_TAC "equi" [`sg:B->B`; `x:(B#B)option`] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
      ASM_REWRITE_TAC[];
      (* the automorphisms of E0 act by homomorphisms *)
      X_GEN_TAC `c:A#A#A#A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                     `c:A#A#A#A`] EC_AUT_POINTS) THEN
      ASM_REWRITE_TAC[group_automorphism] THEN
      MESON_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
      (* every automorphism is +-(the image of a decomposition element) *)
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A#A#A#A` THEN DISCH_TAC THEN
      MGRO_USE_TAC "pm" [`c:A#A#A#A`] THEN SMT_TAC[];
      (* the embedding of a point of order M *)
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(B#B)option` THEN STRIP_TAC THEN
      MGRO_USE_TAC "ps1" [`x:(B#B)option`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
      ASM_REWRITE_TAC[];
      (* it is equivariant *)
      ASM_REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
      MAP_EVERY X_GEN_TAC [`sg:B->B`; `x:(B#B)option`] THEN STRIP_TAC THEN
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MGRO_USE_TAC "ps2"
       [`sg:B->B`; `x:(B#B)option`;
        `y:((1->num)->A)#((1->num)->A)->bool`];
      (* it is constant on the classes *)
      ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      MAP_EVERY X_GEN_TAC [`u:num`; `x:(B#B)option`] THEN STRIP_TAC THEN
      X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      MGRO_USE_TAC "ps4"
       [`u:num`; `x:(B#B)option`; `y:((1->num)->A)#((1->num)->A)->bool`];
      (* and separates them *)
      ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      MAP_EVERY X_GEN_TAC [`x:(B#B)option`; `x':(B#B)option`] THEN
      STRIP_TAC THEN
      MGRO_USE_TAC "ps5" [`x:(B#B)option`; `x':(B#B)option`] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `v:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "hpdef" (fun th -> REWRITE_TAC[GSYM th]) THEN
      EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[];
      (* every embedding comes from a point of order M *)
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `psi:(((1->num)->A)#((1->num)->A)->bool)->B` THEN
      STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP IN_RING_HOMOMORPHISM_EXTENSIONS_IMP) THEN
      MGRO_USE_TAC "ps6" [`psi:(((1->num)->A)#((1->num)->A)->bool)->B`] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:(B#B)option` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RESTRICTION_EQ_OF_EXTENSIONAL THEN ASM_REWRITE_TAC[];
      (* the place of an embedding lies over j0 *)
      X_GEN_TAC `psi:(((1->num)->A)#((1->num)->A)->bool)->B` THEN
      STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP IN_RING_HOMOMORPHISM_EXTENSIONS_IMP) THEN
      CONJ_TAC THENL
       [MGRO_USE_TAC "cvp" [`psi:(((1->num)->A)#((1->num)->A)->bool)->B`];
        MGRO_USE_TAC "cv2" [`psi:(((1->num)->A)#((1->num)->A)->bool)->B`]];
      (* every place over j0 is the place of an embedding *)
      X_GEN_TAC `w:(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
      STRIP_TAC THEN
      MGRO_USE_TAC "cv3" [`w:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
      DISCH_THEN(X_CHOOSE_THEN `sg:(((1->num)->A)#((1->num)->A)->bool)->B`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `RESTRICTION
         (ring_carrier (qexp_function_field_c (k:A ring) (gammaH M H)))
         (sg:(((1->num)->A)#((1->num)->A)->bool)->B)` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[RESTRICTION];
        MGRO_SUBST_VAR_TAC "w" THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; RESTRICTION] THEN
        X_GEN_TAC `y:((1->num)->A)#((1->num)->A)->bool` THEN
        ASM_CASES_TAC
         `(y:((1->num)->A)#((1->num)->A)->bool) IN
          ring_carrier (qexp_function_field_c (k:A ring) (gammaH M H))` THEN
        ASM_REWRITE_TAC[]];
      (* two embeddings have the same place exactly when they differ by   *)
      (* the decomposition group                                           *)
      MAP_EVERY X_GEN_TAC
       [`psi:(((1->num)->A)#((1->num)->A)->bool)->B`;
        `psi':(((1->num)->A)#((1->num)->A)->bool)->B`] THEN
      STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP IN_RING_HOMOMORPHISM_EXTENSIONS_IMP)) THEN
      MGRO_USE_TAC "cv4"
       [`psi:(((1->num)->A)#((1->num)->A)->bool)->B`;
        `psi':(((1->num)->A)#((1->num)->A)->bool)->B`] THEN
      DISCH_THEN SUBST1_TAC THEN
      EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC EXTENSIONAL_EQ_RESTRICTION THEN ASM_REWRITE_TAC[o_THM];
        SIMP_TAC[RESTRICTION; o_THM]];
      (* the order of j - j0 counts the embeddings with the same place *)
      X_GEN_TAC `psi:(((1->num)->A)#((1->num)->A)->bool)->B` THEN
      STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP IN_RING_HOMOMORPHISM_EXTENSIONS_IMP) THEN
      MGRO_USE_TAC "cv5" [`psi:(((1->num)->A)#((1->num)->A)->bool)->B`] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_EC_AUT_GEN; GSYM CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The statement at the algebraic closure of k(j) inside an algebraic        *)
(* closure of the field of Laurent series over k.                            *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ORBITMAP_TORSION_ORBIT_PLACES_QEXP_FIELD_GAMMAH =
 prove
 (`!(k:A ring) M (H:num->bool) a1 a2 a3 a4 a6 sp.
     algebraically_closed_field k /\ ~(M = 0) /\
     ~(ring_of_num k M = ring_0 k) /\ zmod_unit_subgroup M H /\
     a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
     a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
     ~(ec_disc (k,a1,a2,a3,a4,a6) = ring_0 k) /\
     modular_jq k IN ring_carrier(qexp_function_field_c k (gammaH M H)) /\
     FINITE sp /\
     (!w. w IN sp <=>
          curve_place (k,qexp_function_field_c k (gammaH M H))
                      (laurent_const k) w /\
          &0 < curve_ord (qexp_function_field_c k (gammaH M H)) w
                 (ring_sub (laurent_field k) (modular_jq k)
                    (laurent_const k (ec_jinv (k,a1,a2,a3,a4,a6)))))
     ==> ?orb plc.
          (!s. orb s <=>
               ?P. P IN ec_points (k,a1,a2,a3,a4,a6) /\
                   group_element_order (ec_group (k,a1,a2,a3,a4,a6)) P = M /\
                   s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) P u |
                        u | ?t. t IN H /\
                                ((&u:int == &t) (mod &M) \/
                                 (&u:int == -- &t) (mod &M))}) /\
          (!s. orb s ==> plc s IN sp) /\
          (!w. w IN sp ==> ?s. orb s /\ plc s = w) /\
          (!s s'. orb s /\ orb s'
                  ==> (plc s = plc s' <=>
                       ?c. c IN ec_covs k /\
                           ec_cov (k,a1,a2,a3,a4,a6) c = (k,a1,a2,a3,a4,a6) /\
                           !P. P IN s ==> ec_cov_point k c P IN s')) /\
          (!s. orb s
               ==> curve_ord (qexp_function_field_c k (gammaH M H)) (plc s)
                     (ring_sub (laurent_field k) (modular_jq k)
                        (laurent_const k (ec_jinv (k,a1,a2,a3,a4,a6)))) =
                   &(CARD {s' | orb s' /\ plc s' = plc s}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` EXISTS_ALGCLOSED_OVER_TRANSCENDENTAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`l:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
    `h:A->(((1->num)->A)#((1->num)->A)->bool)#num`;
    `tj:(((1->num)->A)#((1->num)->A)->bool)#num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:((((1->num)->A)#((1->num)->A)->bool)#num) ring`;
    `h:A->(((1->num)->A)#((1->num)->A)->bool)#num`;
    `tj:(((1->num)->A)#((1->num)->A)->bool)#num`;
    `M:num`; `H:num->bool`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
   TORSION_ORBIT_PLACES_QEXP_FIELD_GAMMAH_OF_TRANSC_J) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `plc:((A#A)option->bool)->(((1->num)->A)#((1->num)->A)->bool)->bool`) THEN
  EXISTS_TAC
   `\s. ?P. P IN ec_points (k:A ring,a1,a2,a3,a4,a6) /\
            group_element_order (ec_group (k,a1,a2,a3,a4,a6)) P = M /\
            s = {group_pow (ec_group (k,a1,a2,a3,a4,a6)) P u |
                 u | ?t. t IN (H:num->bool) /\
                         ((&u:int == &t) (mod &M) \/
                          (&u:int == -- &t) (mod &M))}` THEN
  EXISTS_TAC
   `plc:((A#A)option->bool)->(((1->num)->A)#((1->num)->A)->bool)->bool` THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_ram_orbits_saved_interface;;
type_invention_error := mg_ram_orbits_saved_tie;;
