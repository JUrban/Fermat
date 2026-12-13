(* ========================================================================= *)
(* Langlands-Tunnell at 3, the two cyclic descents K6 -> K -> Q for GL2 by a *)
(* cuspidal simple trace formula: THE TOP FILE. Its last theorem is          *)
(*                                                                           *)
(*   LT_DESCENT_STAR: for a number field L, Galois over its prime field with *)
(*   a group isomorphic by e to GL2(F3) and with lt_det_dictionary_row L e   *)
(*   (the hypotheses of the pinning theorem): lt_descent_star L e            *)
(*   (FLT/ltlines.ml).                                                       *)
(*                                                                           *)
(* This is the second antecedent of H_LT_OF_RESIDUAL_DESCENT_STAR            *)
(* (FLT/ltlinesproof.ml), which with the residual hypothesis gives the       *)
(* statement of Langlands-Tunnell at 3. The theorem is derived here from the *)
(* statements of the files loaded below:                                     *)
(*                                                                           *)
(*   CMP_STAR (J2): the identity (S) between the twisted class traces over l *)
(*   and the class traces over k, from the two trace formulas                *)
(*   (STF_UNTWISTED, STF_TWISTED) and the elliptic comparison (ORB_ELLIPTIC, *)
(*   ORB_VOLUME, ORB_FINITE_XI, ORB_XI_MODULUS).                             *)
(*   CMP_CLASS (J8): the class identity (SS), from (S), the separation in    *)
(*   the exponent at the regular place (CMP_SEP_N) and the separation of     *)
(*   tables (CMP_SEP_TABLES).                                                *)
(*   D12_D2 (J3): a table over k with nonzero class space whose base change  *)
(*   is the given table, from (SS), the nonvanishing of a twisted trace      *)
(*   (D12_D1) and GPS_PRINCIPAL.                                             *)
(*   D12_DESCENT (J4): the descent of tables along a cyclic extension of     *)
(*   degree 2 or 3, from the choice of levels (D12_LEVELS), D12_D2,          *)
(*   ORB_DATA, ORB_XI_MODULUS and GPS_DOMAIN.                                *)
(*   END_OCCURS (J5): the table over the rationals occurs in the class of    *)
(*   its eigensystem with the type at infinity, from END_LVL and ORB_DATA.   *)
(*   D12_SPHERICAL (J11): the spherical clause goes down along a base change *)
(*   relation where the infinite places split, from LS_K3                    *)
(*   (FLT/cbd_split_k3_join.ml) and LS_K3_ACCEPTED.                          *)
(*   LT_DESCENT_STAR (J1): the chain: the tower (G1_TOWER), the dihedral     *)
(*   form (LT_DIHEDRAL_FORM) and its table over K6 (A1_SEED), simple and     *)
(*   generic (FIB_SIMPLE_K6, AUX_GENERIC_K6); the cubic descent to K         *)
(*   (D12_DESCENT, ORB_XI_POSITIVE, D12_CASIMIR, D12_SPHERICAL); the         *)
(*   invariant table over K (D12_B2), simple and generic (FIB_SIMPLE_K,      *)
(*   AUX_GENERIC_K); the quadratic descent to the rationals (D12_DESCENT,    *)
(*   D12_CASIMIR); the eigensystem over the prime field of L (G1_BC); the    *)
(*   two members (END_OCCURS, END_TWIST3).                                   *)
(*                                                                           *)
(* Loading. The file uses 27 statements of the files named in the needs      *)
(* lines below (the comment at each line names them); LS_K3_SCALE is taken   *)
(* by FLT/cbd_split_k3_join.ml. The files of the tower and of the dihedral   *)
(* form use eta as a variable: FLT/ltdihedralform.ml is loaded with the      *)
(* constant eta hidden (this file loads FLT/cbd_defs.ml first), as           *)
(* FLT/cbd_tower_join.ml loads the tower.                                    *)
(* ========================================================================= *)

let cbd_descent_star_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* LT_DIHEDRAL_FORM.                                                         *)
let cbd_descent_star_eta_hidden_ltdihedralform = is_hidden "eta";;
hide_constant "eta";;
type_invention_error := false;;
needs "FLT/ltdihedralform.ml";;
if not cbd_descent_star_eta_hidden_ltdihedralform then unhide_constant "eta";;
(* G1_TOWER.                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_tower_join.ml";;
(* GPS_DOMAIN.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* GPS_PRINCIPAL.                                                            *)
type_invention_error := false;;
needs "FLT/cbd_gps_levels.ml";;
(* G1_BC.                                                                    *)
type_invention_error := false;;
needs "FLT/cbd_tower_bc_join.ml";;
(* END_TWIST3.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_end_real.ml";;
(* LS_K3_ACCEPTED.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_split_arch_accepted.ml";;
(* D12_LEVELS.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_descent_levels.ml";;
(* ORB_DATA, ORB_VOLUME, ORB_FINITE_XI, ORB_XI_MODULUS, ORB_XI_POSITIVE.     *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
(* ORB_ELLIPTIC.                                                             *)
type_invention_error := false;;
needs "FLT/cbd_orb_elliptic.ml";;
(* A1_SEED.                                                                  *)
type_invention_error := false;;
needs "FLT/cbd_seed_class.ml";;
(* D12_CASIMIR.                                                              *)
type_invention_error := false;;
needs "FLT/cbd_descent_casimir.ml";;
(* END_LVL.                                                                  *)
type_invention_error := false;;
needs "FLT/cbd_end_level.ml";;
(* STF_UNTWISTED.                                                            *)
type_invention_error := false;;
needs "FLT/cbd_stf_trace.ml";;
(* AUX_GENERIC_K6, AUX_GENERIC_K.                                            *)
type_invention_error := false;;
needs "FLT/cbd_aux_generic.ml";;
(* D12_D1.                                                                   *)
type_invention_error := false;;
needs "FLT/cbd_descent_local.ml";;
(* STF_TWISTED.                                                              *)
type_invention_error := false;;
needs "FLT/cbd_stf_twisted_spectral.ml";;
(* CMP_SEP_N.                                                                *)
type_invention_error := false;;
needs "FLT/cbd_cmp_sep_n.ml";;
(* CMP_SEP_TABLES.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_cmp_tables.ml";;
(* FIB_SIMPLE_K6, FIB_SIMPLE_K.                                              *)
type_invention_error := false;;
needs "FLT/cbd_fib_fibre.ml";;
(* D12_B2.                                                                   *)
type_invention_error := false;;
needs "FLT/cbd_descent_invariant.ml";;
needs "FLT/cbd_split_k3_join.ml";;
type_invention_error := true;;

let cbd_descent_star_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* Helpers.                                                                  *)
(* ========================================================================= *)

(* The free variable of the goal with a given name.                          *)

let cbdds_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cbdds_fv: no free variable "^name);;

(* Strip existential quantifiers, with the given names.                      *)

let rec CBDDS_CHOOSE (names:string list) (ttac:thm_tactic) (th:thm) : tactic =
  match names with
    [] -> ttac th
  | n::rest -> let v = fst(dest_exists(concl th)) in
               X_CHOOSE_THEN (mk_var(n,type_of v))
                 (CBDDS_CHOOSE rest ttac) th;;

let CBDDS_ASSUME (th:thm) : tactic = MAP_EVERY ASSUME_TAC (CONJUNCTS th);;

(* Forward step: th is |- !x1 .. xn. P ==> Q; specialize to the terms given  *)
(* by f (from the names of free variables of the goal), prove P from the     *)
(* assumptions by rewriting, and pass |- Q on.                               *)

let CBDDS_STEP (f:(string->term)->term list) (th:thm) (ttac:thm_tactic)
    : tactic =
  fun gl ->
    let th' = SPECL (f (cbdds_fv gl)) th in
    (SUBGOAL_THEN (lhand(concl th')) ASSUME_TAC THENL
      [ASM_REWRITE_TAC[] THEN NO_TAC;
       POP_ASSUM(fun pth -> ttac (MP th' pth))]) gl;;

(* A statement !L e. HYP ==> body, with HYP the assumption labelled hyp.     *)

let CBDDS_LT (th:thm) (ttac:thm_tactic) : tactic =
  USE_THEN "hyp" (fun h gl ->
    ttac (MP (SPECL [cbdds_fv gl "L"; cbdds_fv gl "e"] th) h) gl);;

(* Is a theorem an application of a given constant; unfold such assumptions. *)

let cbdds_is_app (c:string) (th:thm) =
  try fst(dest_const(fst(strip_comb(concl th)))) = c
  with Failure _ -> false;;

let CBDDS_UNFOLD_ASSUMS (c:string) (def:thm) : tactic =
  EVERY_ASSUM(fun th ->
    if cbdds_is_app c th
    then STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [def] th)
    else ALL_TAC);;

(* Split a variable of a product type into a pair of new variables.          *)

let CBDDS_PAIR_VAR (name:string) (n1:string) (n2:string) : tactic =
  fun gl ->
    let v = cbdds_fv gl name in
    let (_,tys) = dest_type(type_of v) in
    (MP_TAC(ISPEC v PAIR_SURJECTIVE) THEN
     DISCH_THEN(X_CHOOSE_THEN (mk_var(n1,el 0 tys))
       (X_CHOOSE_THEN (mk_var(n2,el 1 tys)) SUBST_ALL_TAC))) gl;;

(* ========================================================================= *)
(* Three lemmas on the definitions.                                          *)
(* ========================================================================= *)

(* The base change relation of tables gives agreement of the formal base     *)
(* change away from a finite set.                                            *)

let CBDDS_TABLE_BASE_CHANGE_AGREES = prove
 (`!(k:A ring) (l:B ring) h sg chisk chisl ev chi ch evl chil chl.
     cbd_table_base_change (k,l) h sg chisk chisl (ev,chi,ch) (evl,chil,chl)
     ==> agrees_away_from_finite l
           (formal_base_change (k,l) h complex_ring ev) evl`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_table_base_change; cbd_table_lift;
              formal_base_change; agrees_away_from_finite; FST; SND] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `sl:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sl:(B->bool)->bool` THEN ASM_REWRITE_TAC[]);;

(* The unordered sum over the empty set.                                     *)

let CBDDS_USUM_EMPTY = prove
 (`!f:A->complex. family_sum {} f = Cx(&0)`,
  GEN_TAC THEN REWRITE_TAC[family_sum] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `l:complex` THEN REWRITE_TAC[family_sums; SUBSET_EMPTY] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[GSYM DIST_EQ_0] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
    REWRITE_TAC[DIST_POS_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `dist(l:complex,Cx(&0))`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{}:A->bool`) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY; SUBSET_REFL; VSUM_CLAUSES;
                    COMPLEX_VEC_0] THEN
    REWRITE_TAC[DIST_SYM; REAL_LT_REFL];
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    EXISTS_TAC `{}:A->bool` THEN REWRITE_TAC[FINITE_EMPTY] THEN
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; DIST_REFL]]);;

(* The K-type of weight 0 is in the family.                                  *)

let CBDDS_WEIGHT_TYPE_ZERO_IN_KTYPES = prove
 (`!(k:A ring). cbd_weight_type k (&0) IN cbd_ktypes k`,
  GEN_TAC THEN REWRITE_TAC[cbd_ktypes] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
  REWRITE_TAC[IN_INSERT]);;

(* ========================================================================= *)
(* The joining derivations.                                                  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* J2: the identity (S) from the trace formulas and the elliptic comparison. *)
(* The bad set of the level over k consists of prime ideals (from            *)
(* cbd_level), as STF_TWISTED asks.                                          *)
(* ------------------------------------------------------------------------- *)

let CMP_STAR = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
      alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data k alphak betak s0k nuzk omegak /\
        cbd_measure_data l alphal betal s0l nuzl omegal /\
        hecke_character l xil /\ has_modulus l xil md /\
        (!z. ring_unit (adele_ring l) z
             ==> xil(adele_transport (l,l) sg z) = xil z) /\
        real_infinite_places l = {} /\
        cbd_arch_kind (k,l) h /\
        cbd_comparison_levels (k,l) h sg u s Uk Ul
        ==> ?c. ~(c = Cx(&0)) /\
                (!s1 a a' ph1 ph2 f1 f2.
                   s SUBSET s1 /\
                   cbd_test_fn_above (k,l) h (cbd_ktypes l) Ul s1 ph1 /\
                   cbd_test_fn_above (k,l) h (cbd_ktypes l) Ul s1 ph2 /\
                   cbd_test_fn k (cbd_ktypes k) Uk s1 f1 /\
                   cbd_test_fn k (cbd_ktypes k) Uk s1 f2 /\
                   cbd_annihilated l a md ph1 /\ cbd_annihilated l a md ph2
                       /\
                   cbd_annihilated k a' md f1 /\ cbd_annihilated k a' md f2
                       /\
                   cbd_matching (k,l) h sg (cbd_ktypes k) (cbd_ktypes l) Uk
                       Ul
                     s1 (cbd_convolution l ph1 ph2) (cbd_convolution k f1 f2)
                         /\
                   cbd_twisted_elliptic_only (k,l) h sg
                     (cbd_convolution l ph1 ph2) /\
                   cbd_elliptic_only k (cbd_convolution k f1 f2)
                   ==> family_sum
                         (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h
                             s)
                                      (cbd_ktypes l))
                         (\W. twisted_conv_trace_on l
                                (group_inv (galois_group (k,l) h) sg) W
                                (cbd_convolution l ph1 ph2)) =
                       c * vsum (cbd_norm_characters (k,l) h xil)
                             (\xi. family_sum
                                     (cbd_classes k s0k xi Uk s (cbd_ktypes
                                         k))
                                     (\W. conv_trace_on k W
                                            (cbd_convolution k f1 f2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension] o
    check (cbdds_is_app "cbd_cyclic_extension")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_comparison_levels] o
    check (cbdds_is_app "cbd_comparison_levels")) THEN
  (* the bad set of the level over k consists of prime ideals, as
     STF_TWISTED asks *)
  SUBGOAL_THEN
   `!p. p IN s ==> prime_ideal (ring_of_integers (k:A ring)) p`
  ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s Uk` THEN
    REWRITE_TAC[cbd_level] THEN SMT_TAC[];
    ALL_TAC] THEN
  (* the constant of the elliptic comparison and the two volumes *)
  CBDDS_STEP (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk";
                      v "Ul"; v "alphak"; v "betak"; v "s0k"; v "nuzk";
                      v "omegak"; v "alphal"; v "betal"; v "s0l"; v "nuzl";
                      v "omegal"; v "xil"; v "md"]) ORB_ELLIPTIC
   (CBDDS_CHOOSE ["c0"] (fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "orb" (CONJUNCT2 th))) THEN
  CBDDS_STEP (fun v -> [v "k"; v "alphak"; v "betak"; v "s0k"; v "nuzk";
                      v "omegak"]) ORB_VOLUME ASSUME_TAC THEN
  CBDDS_STEP (fun v -> [v "l"; v "alphal"; v "betal"; v "s0l"; v "nuzl";
                      v "omegal"]) (INST_TYPE [`:B`,`:A`] ORB_VOLUME)
    ASSUME_TAC THEN
  CBDDS_STEP (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "xil"]) ORB_FINITE_XI
    ASSUME_TAC THEN
  EXISTS_TAC
   `c0 * Cx(cbd_central_volume (k:A ring) nuzk omegak alphak betak) /
         Cx(cbd_central_volume (l:B ring) nuzl omegal alphal betal)` THEN
  SUBGOAL_THEN
   `~(Cx(cbd_central_volume (k:A ring) nuzk omegak alphak betak) = Cx(&0)) /\
    ~(Cx(cbd_central_volume (l:B ring) nuzl omegal alphal betal) = Cx(&0))`
  (fun th -> LABEL_TAC "vk" (CONJUNCT1 th) THEN
             LABEL_TAC "vl" (CONJUNCT2 th)) THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_DIV_EQ_0]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the twisted trace formula: level set s, test functions with the set s1 *)
  CBDDS_STEP (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "alphal"; v "betal";
                      v "s0l"; v "nuzl"; v "omegal"; v "xil"; v "md"; v "Ul";
                      v "s"; v "s1"; v "a"; v "ph1"; v "ph2"]) STF_TWISTED
    (LABEL_TAC "tw" o CONJUNCT2) THEN
  (* the trace formula over k for every character *)
  SUBGOAL_THEN
   `!xi. xi IN cbd_norm_characters (k:A ring,l:B ring) h xil
         ==> cbd_elliptic_side k s0k nuzk omegak xi
               (cbd_convolution k f1 f2) =
             Cx(cbd_central_volume k nuzk omegak alphak betak) *
             family_sum (cbd_classes k s0k xi Uk s (cbd_ktypes k))
               (\W. conv_trace_on k W (cbd_convolution k f1 f2))`
  ASSUME_TAC THENL
   [X_GEN_TAC
     `xi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      REWRITE_RULE[cbd_norm_characters; IN_ELIM_THM]) THEN
    CBDDS_STEP (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "xil"; v "md";
                        v "xi"]) ORB_XI_MODULUS ASSUME_TAC THEN
    CBDDS_STEP (fun v -> [v "k"; v "alphak"; v "betak"; v "s0k"; v "nuzk";
                        v "omegak"; v "xi"; v "md"; v "Uk"; v "s"; v "s1";
                        v "a'"; v "f1"; v "f2"]) STF_UNTWISTED
      (fun th -> REWRITE_TAC[CONJUNCT2 th]);
    ALL_TAC] THEN
  (* the elliptic comparison for the pair of products *)
  USE_THEN "orb" (fun th ->
    CBDDS_STEP (fun v ->
      [v "s1";
       mk_comb(mk_comb(mk_comb(
         `cbd_convolution:B ring->
            ((((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)->
            ((((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex)->
            (((B->complex)->complex)#
             ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2->complex`,
         v "l"),v "ph1"),v "ph2");
       mk_comb(mk_comb(mk_comb(
         `cbd_convolution:A ring->
            ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)->
            ((((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)->
            (((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`,
         v "k"),v "f1"),v "f2")]) th (LABEL_TAC "orbeq")) THEN
  SUBGOAL_THEN
   `vsum (cbd_norm_characters (k:A ring,l:B ring) h xil)
         (\xi. cbd_elliptic_side k s0k nuzk omegak xi
                 (cbd_convolution k f1 f2)) =
    Cx(cbd_central_volume k nuzk omegak alphak betak) *
    vsum (cbd_norm_characters (k,l) h xil)
         (\xi. family_sum (cbd_classes k s0k xi Uk s (cbd_ktypes k))
                 (\W. conv_trace_on k W (cbd_convolution k f1 f2)))`
  (LABEL_TAC "sumeq") THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["tw"; "orbeq"; "sumeq"; "vl"] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* J8: the class identity (SS) from (S), the separation in n and the         *)
(* separation of tables. Pure logic: the three constants are chosen in this  *)
(* order, each before the tables and the test functions.                     *)
(* ------------------------------------------------------------------------- *)

let CMP_CLASS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul
      alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data k alphak betak s0k nuzk omegak /\
        cbd_measure_data l alphal betal s0l nuzl omegal /\
        hecke_character l xil /\ has_modulus l xil md /\
        (!z. ring_unit (adele_ring l) z
             ==> xil(adele_transport (l,l) sg z) = xil z) /\
        real_infinite_places l = {} /\
        cbd_comparison_levels (k,l) h sg u s Uk Ul /\
        cbd_arch_kind (k,l) h
        ==> ?c. ~(c = Cx(&0)) /\
                (!M a tbl ph f.
                   cbd_annihilator_pair (k,l) h s Uk Ul M a /\
                   ~(cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h
                       s)
                       (cbd_ktypes l) tbl SUBSET {(\g. Cx(&0))}) /\
                   cbd_seen_by l (h a) tbl /\
                   cbd_table_spherical l (cbd_ktypes l) tbl /\
                   cbd_class_matching (k,l) h sg Uk Ul u s ph f
                   ==> (!xi. xi IN cbd_norm_characters (k,l) h xil
                             ==> family_summable
                                   (cbd_classes_over (k,l) h sg s0k xi Uk s
                                      (cbd_ktypes k) (cbd_ktypes l) tbl)
                                   (\W. conv_trace_on k W f)) /\
                       twisted_conv_trace_on l
                         (group_inv (galois_group (k,l) h) sg)
                         (cbd_class_space l s0l xil Ul
                            (cbd_primes_above (k,l) h s) (cbd_ktypes l) tbl)
                         ph =
                       c * vsum (cbd_norm_characters (k,l) h xil)
                             (\xi. family_sum
                                     (cbd_classes_over (k,l) h sg s0k xi Uk s
                                        (cbd_ktypes k) (cbd_ktypes l) tbl)
                                     (\W. conv_trace_on k W f)))`,
  REPEAT GEN_TAC THEN DISCH_THEN CBDDS_ASSUME THEN
  MP_TAC(SPEC_ALL CMP_STAR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:complex`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL CMP_SEP_N) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c0:complex`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:complex`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL CMP_SEP_TABLES) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `c1:complex`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* J3: D2 at explicit levels from the class form (SS) and D1.                *)
(* ------------------------------------------------------------------------- *)

let D12_D2 = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk0 Ul
      alphak betak s0k nuzk omegak alphal betal s0l nuzl omegal xil md tbl.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_measure_data k alphak betak s0k nuzk omegak /\
        cbd_measure_data l alphal betal s0l nuzl omegal /\
        hecke_character l xil /\ has_modulus l xil md /\
        (!z. ring_unit (adele_ring l) z
             ==> xil(adele_transport (l,l) sg z) = xil z) /\
        real_infinite_places l = {} /\
        cbd_comparison_levels (k,l) h sg u s Uk0 Ul /\
        ~(cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
            (cbd_ktypes l) tbl SUBSET {(\g. Cx(&0))}) /\
        cbd_class_simple l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s)
          (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
             (cbd_ktypes l) tbl) /\
        cbd_sigma_stable l (group_inv (galois_group (k,l) h) sg)
          (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
             (cbd_ktypes l) tbl) /\
        cbd_table_spherical l (cbd_ktypes l) tbl /\ cbd_arch_kind (k,l) h /\
        (extension_degree (k,l) h = 2 \/ extension_degree (k,l) h = 3) /\
        (!M. ring_ideal (ring_of_integers k) M /\ ~(M = {ring_0 k})
             ==> ?a. a IN ring_carrier(ring_of_integers k) /\
                     ~(a = ring_0 k) /\
                     ring_sub k a (ring_1 k) IN M /\
                     (!e. e IN real_embeddings k ==> &0 < Re(e a)) /\
                     (?Ml. cbd_annihilator_element l Ul Ml (h a)) /\
                     (!Q. Q IN cbd_primes_above (k,l) h s ==> ~(h a IN Q)) /\
                     cbd_seen_by l (h a) tbl)
        ==> ?Uk xi ev chi ch.
              cbd_comparison_levels (k,l) h sg u s Uk Ul /\
              xi IN cbd_norm_characters (k,l) h xil /\
              chi IN cbd_ktypes k /\
              ~(cbd_class_space k s0k xi Uk s (cbd_ktypes k) (ev,chi,ch)
                  SUBSET
                {(\g. Cx(&0))}) /\
              cbd_table_lift (k,l) h sg (cbd_ktypes k) (cbd_ktypes l)
                (cbd_primes_above (k,l) h s) (ev,chi,ch) tbl`,
  REPEAT GEN_TAC THEN DISCH_THEN CBDDS_ASSUME THEN
  CBDDS_UNFOLD_ASSUMS "cbd_measure_data" cbd_measure_data THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension] o
    check (cbdds_is_app "cbd_cyclic_extension")) THEN
  (* D1: a pair of the class matching with nonzero twisted trace, and the
     level over k *)
  CBDDS_STEP (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk0";
                      v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil";
                      v "md"; v "tbl"]) D12_D1
   (CBDDS_CHOOSE ["Uk"; "ph"; "f"] CBDDS_ASSUME) THEN
  FIRST_ASSUM(fun th ->
    if cbdds_is_app "cbd_comparison_levels" th &&
       free_in (mk_var("Uk",type_of(rand(rator(concl th))))) (concl th)
    then ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_comparison_levels] th))
    else NO_TAC) THEN
  (* the element of the annihilator, chosen after both levels: the
     hypothesis gives it with the conditions over l and the scalar *)
  CBDDS_STEP (fun v -> [v "k"; v "s"; v "Uk"]) GPS_PRINCIPAL
   (CBDDS_CHOOSE ["M"] CBDDS_ASSUME) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) &&
       fst(dest_var(fst(dest_forall(concl th)))) = "M"
    then CBDDS_STEP (fun v -> [v "M"]) th (CBDDS_CHOOSE ["a"] CBDDS_ASSUME)
    else NO_TAC) THEN
  SUBGOAL_THEN
   `cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a`
  ASSUME_TAC THENL
   [REWRITE_TAC[cbd_annihilator_pair] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[cbd_annihilator_element]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the class form for this level *)
  CBDDS_STEP (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk";
                      v "Ul"; v "alphak"; v "betak"; v "s0k"; v "nuzk";
                      v "omegak"; v "alphal"; v "betal"; v "s0l"; v "nuzl";
                      v "omegal"; v "xil"; v "md"]) CMP_CLASS
   (CBDDS_CHOOSE ["c"] (fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN
      CBDDS_STEP (fun v -> [v "M"; v "a"; v "tbl"; v "ph"; v "f"])
               (CONJUNCT2 th) (ASSUME_TAC o CONJUNCT2))) THEN
  (* a nonzero sum has a nonzero term; a nonzero unordered sum a nonempty
     index set *)
  SUBGOAL_THEN
   `?xi. xi IN cbd_norm_characters (k:A ring,l:B ring) h xil /\
         ~(family_sum (cbd_classes_over (k,l) h sg s0k xi Uk s (cbd_ktypes k)
                   (cbd_ktypes l) tbl)
                (\W. conv_trace_on k W f) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[TAUT `p /\ ~q <=> ~(p ==> q)`] THEN
    REWRITE_TAC[GSYM NOT_FORALL_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP VSUM_EQ_0 o
      REWRITE_RULE[GSYM COMPLEX_VEC_0]) THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(twisted_conv_trace_on (l:B ring)
          (group_inv (galois_group (k:A ring,l) h) sg)
          (cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
             (cbd_ktypes l) tbl) ph = Cx(&0))` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?W. W IN cbd_classes_over (k:A ring,l:B ring) h sg s0k xi Uk s
                (cbd_ktypes k) (cbd_ktypes l) tbl`
  MP_TAC THENL
   [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CBDDS_USUM_EMPTY];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_classes_over; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:((((A->complex)->complex)#
     ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)->bool`
    (CBDDS_CHOOSE ["ev"; "chi"; "ch"] STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  W(fun gl -> let v = cbdds_fv gl in
              MAP_EVERY EXISTS_TAC
               [v "Uk"; v "xi"; v "ev"; v "chi"; v "ch"]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* J4: the descent of tables from the choice of levels and D2.               *)
(* ------------------------------------------------------------------------- *)

let D12_DESCENT = prove
 (`!(k:A ring) (l:B ring) h sg xil evl chil chl.
        cbd_cyclic_extension (k,l) h sg /\
        hecke_character l xil /\ has_modulus l xil (&1) /\
        (!z. ring_unit (adele_ring l) z
             ==> xil(adele_transport (l,l) sg z) = xil z) /\
        real_infinite_places l = {} /\
        chil IN cbd_ktypes l /\
        cbd_cuspidal l xil (cbd_ktypes l) (evl,chil,chl) /\
        cbd_table_invariant l sg (cbd_ktypes l) (evl,chil,chl) /\
        cbd_table_simple l xil (cbd_ktypes l) (evl,chil,chl) /\
        cbd_generic (k,l) h xil (&1) (cbd_ktypes l) (evl,chil,chl) /\
        cbd_table_spherical l (cbd_ktypes l) (evl,chil,chl) /\ cbd_arch_kind
            (k,l)
            h /\
        (extension_degree (k,l) h = 2 \/ extension_degree (k,l) h = 3)
        ==> ?xi N a b wt ch.
              xi IN cbd_norm_characters (k,l) h xil /\
              has_modulus k xi (&1) /\
              (wt = &0 \/ wt = &1 \/ wt = -- &1) /\
              cbd_cuspidal k xi (cbd_ktypes k)
                ((N,a,b),cbd_weight_type k wt,ch) /\
              cbd_table_base_change (k,l) h sg (cbd_ktypes k) (cbd_ktypes l)
                ((N,a,b),cbd_weight_type k wt,ch) (evl,chil,chl) /\
              cbd_weight_type k wt IN cbd_ktypes k`,
  REPEAT GEN_TAC THEN DISCH_THEN CBDDS_ASSUME THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_cyclic_extension] o
    check (cbdds_is_app "cbd_cyclic_extension")) THEN
  CBDDS_STEP (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "xil"; v "evl";
                      v "chil"; v "chl"])
    D12_LEVELS
   (CBDDS_CHOOSE ["u"; "s"; "Uk0"; "Ul"] (fun th ->
      ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "slab" (CONJUNCT2 th))) THEN
  CBDDS_STEP (fun v -> [v "k"]) ORB_DATA
   (CBDDS_CHOOSE ["alphak"; "betak"; "s0k"; "nuzk"; "omegak"] ASSUME_TAC) THEN
  CBDDS_STEP (fun v -> [v "l"]) (INST_TYPE [`:B`,`:A`] ORB_DATA)
   (CBDDS_CHOOSE ["alphal"; "betal"; "s0l"; "nuzl"; "omegal"] ASSUME_TAC) THEN
  CBDDS_UNFOLD_ASSUMS "cbd_measure_data" cbd_measure_data THEN
  USE_THEN "slab" (fun th ->
    CBDDS_STEP (fun v -> [v "alphal"; v "betal"; v "s0l"]) th
      CBDDS_ASSUME) THEN
  FIRST_ASSUM(fun th ->
    if cbdds_is_app "cbd_comparison_levels" th
    then STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [cbd_comparison_levels] th)
    else NO_TAC) THEN
  (* D2 *)
  W(fun gl -> let v = cbdds_fv gl in
     MP_TAC(SPECL [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk0";
                   v "Ul"; v "alphak"; v "betak"; v "s0k"; v "nuzk";
                   v "omegak"; v "alphal"; v "betal"; v "s0l"; v "nuzl";
                   v "omegal"; v "xil"; `&1:real`;
                   mk_pair(v "evl",mk_pair(v "chil",v "chl"))]
                  D12_D2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `M:A->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_generic] o
      check (cbdds_is_app "cbd_generic")) THEN
    DISCH_THEN(fun th -> W(fun gl -> let v = cbdds_fv gl in
      MP_TAC(SPECL [v "Ul";
                    mk_comb(mk_comb(mk_comb(
                      `cbd_primes_above:(A ring#B ring)->(A->B)->
                         ((A->bool)->bool)->(B->bool)->bool`,
                      mk_pair(v "k",v "l")),v "h"),v "s");
                    v "M"] th))) THEN
    ASM_REWRITE_TAC[] THEN
    TRY(MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]));
    ALL_TAC] THEN
  DISCH_THEN(CBDDS_CHOOSE ["Uk"; "xi"; "ev"; "chi"; "ch"] CBDDS_ASSUME) THEN
  FIRST_ASSUM(fun th ->
    if cbdds_is_app "cbd_comparison_levels" th &&
       free_in (mk_var("Uk",type_of(rand(rator(concl th))))) (concl th)
    then ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [cbd_comparison_levels] th))
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE[cbd_norm_characters; IN_ELIM_THM] th))
    ) THEN
  MP_TAC(ISPEC `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
    PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:A->bool` (X_CHOOSE_THEN
    `ab:((A->bool)->complex)#((A->bool)->complex)` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `ab:((A->bool)->complex)#((A->bool)->complex)`
    PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(A->bool)->complex` (X_CHOOSE_THEN
    `b:(A->bool)->complex` SUBST_ALL_TAC)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [cbd_ktypes] o
    check (fun th ->
      try fst(dest_const(rator(rand(concl th)))) = "cbd_ktypes"
      with Failure _ -> false)) THEN
  REWRITE_TAC[IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `wt:int` (CONJUNCTS_THEN2 SUBST_ALL_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `(wt:int) = &0 \/ wt = &1 \/ wt = -- &1` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC TAUT; ALL_TAC] THEN
  W(fun gl -> let v = cbdds_fv gl in
              MAP_EVERY EXISTS_TAC
               [v "xi"; v "N"; v "a"; v "b"; v "wt"; v "ch"]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [CBDDS_STEP (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "xil"; `&1:real`;
                        v "xi"]) ORB_XI_MODULUS ACCEPT_TAC;
    REWRITE_TAC[cbd_cuspidal] THEN
    W(fun gl -> let v = cbdds_fv gl in
                MAP_EVERY EXISTS_TAC [v "Uk"; v "s"]) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`alpha:real`; `beta:real`;
      `s0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->bool`] THEN
    DISCH_TAC THEN
    W(fun gl -> let v = cbdds_fv gl in
      MP_TAC(ISPECL [v "k"; v "alpha"; v "beta"; v "s0"; v "alphak";
                     v "betak"; v "s0k"; v "xi"; v "Uk"; v "s"]
                    GPS_DOMAIN)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    REWRITE_TAC[cbd_table_base_change] THEN
    W(fun gl -> let v = cbdds_fv gl in
      EXISTS_TAC(mk_comb(mk_comb(mk_comb(
                   `cbd_primes_above:(A ring#B ring)->(A->B)->
                      ((A->bool)->bool)->(B->bool)->bool`,
                   mk_pair(v "k",v "l")),v "h"),v "s"))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if cbdds_is_app "cbd_level" th &&
         type_of(rand(rator(rator(concl th)))) = `:B ring`
      then MP_TAC(GEN_REWRITE_RULE I [cbd_level] th) THEN SIMP_TAC[]
      else NO_TAC)]);;

(* ------------------------------------------------------------------------- *)
(* J5: the table over the rationals occurs, at the level of tables.          *)
(* ------------------------------------------------------------------------- *)

let END_OCCURS = prove
 (`!xi N a b wt ch lam.
        hecke_character (subfield_generated real_ring {}) xi /\ has_modulus
            (subfield_generated real_ring {}) xi (&1) /\
        cbd_weight_type (subfield_generated real_ring {}) wt IN cbd_ktypes
            (subfield_generated real_ring {}) /\
        cbd_cuspidal (subfield_generated real_ring {}) xi (cbd_ktypes
            (subfield_generated real_ring {}))
          ((N,a,b),cbd_weight_type (subfield_generated real_ring {}) wt,ch)
              /\
        cbd_table_casimir (subfield_generated real_ring {}) (cbd_ktypes
            (subfield_generated real_ring {}))
          ((N,a,b),cbd_weight_type (subfield_generated real_ring {}) wt,ch)
              lam
        ==> hecke_eigensystem (subfield_generated real_ring {}) complex_ring
              (ring_carrier(ring_of_integers (subfield_generated real_ring
                  {})),a,b) /\
            arch_occurs_in_class_of (subfield_generated real_ring {})
                (general_siegel_domain (subfield_generated real_ring {}))
              (ring_carrier(ring_of_integers (subfield_generated real_ring
                  {})),a,b)
              (\f. !w. w IN real_infinite_places (subfield_generated
                  real_ring {})
                       ==> has_arch_character_at0 (subfield_generated
                           real_ring {}) w
                             (arch_weight_char_real wt) f /\
                           arch_smooth_at (subfield_generated real_ring {}) w
                               f /\
                           !g. g IN group_carrier
                                     (general_linear_group(adele_ring
                                         (subfield_generated real_ring {})))
                               ==> arch_casimir_real (subfield_generated
                                   real_ring {}) w f g = lam * f g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ NUMBER_FIELD_RATIONAL_FIELD th)) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_cuspidal] o
    check (cbdds_is_app "cbd_cuspidal")) THEN
  DISCH_THEN(CBDDS_CHOOSE ["U"; "s"] (fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN LABEL_TAC "slab" (CONJUNCT2 th))) THEN
  MP_TAC(ISPEC `subfield_generated real_ring {}`
    (INST_TYPE [`:real`,`:A`] ORB_DATA)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CBDDS_CHOOSE ["alpha"; "beta"; "s0"; "nuz"; "omega"]
    (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_measure_data])) THEN
  USE_THEN "slab" (fun th ->
    CBDDS_STEP (fun v -> [v "alpha"; v "beta"; v "s0"]) th ASSUME_TAC) THEN
  W(fun gl -> let v = cbdds_fv gl in
    MP_TAC(SPECL [v "alpha"; v "beta"; v "s0"; v "xi"; v "U"; v "s"; v "N";
                  v "a"; v "b"; v "wt"; v "ch"; v "lam"] END_LVL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* J11: the spherical clause goes down along a base change relation of       *)
(* tables where the infinite places split.                                   *)
(* ------------------------------------------------------------------------- *)

let D12_SPHERICAL = prove
 (`!(k:A ring) (l:B ring) h sg tb tbl.
        cbd_cyclic_extension (k,l) h sg /\ real_infinite_places k = {} /\
        cbd_arch_kind (k,l) h /\
        cbd_table_base_change (k,l) h sg (cbd_ktypes k) (cbd_ktypes l) tb tbl
            /\
        cbd_table_spherical l (cbd_ktypes l) tbl
        ==> cbd_table_spherical k (cbd_ktypes k) tb`,
  REPEAT GEN_TAC THEN
  CBDDS_PAIR_VAR "tb" "ev" "cc" THEN CBDDS_PAIR_VAR "cc" "chi" "ch" THEN
  CBDDS_PAIR_VAR "tbl" "evl" "ccl" THEN CBDDS_PAIR_VAR "ccl" "chil" "chl" THEN
  REWRITE_TAC[cbd_table_spherical; cbd_table_base_change; cbd_table_lift] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs] THEN
    CBDDS_CHOOSE ["sl"] (fun th1 ->
      CBDDS_CHOOSE ["c"] (fun th2 ->
        ASSUME_TAC(CONJUNCT1 th2) THEN LABEL_TAC "lift" (CONJUNCT2 th2))
       (CONJUNCT2(CONJUNCT2 th1))) (el 3 cs) THEN
    CBDDS_CHOOSE ["pa0"] CBDDS_ASSUME (el 4 cs)) THEN
  (* the kind of the extension, over a field without real places *)
  SUBGOAL_THEN `?iota. arch_algebra_embedding (k:A ring,l:B ring) h iota`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_arch_kind] o
      check (cbdds_is_app "cbd_arch_kind")) THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN TRY(DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  (* an accepted factor is a bi-invariant element of the algebra *)
  SUBGOAL_THEN
   `pa0 IN cbd_arch_algebra (l:B ring) (cbd_ktypes l) /\
    arch_bi_invariant l pa0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `pa0 IN cbd_arch_accepted (l:B ring)` THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the named partner is the designated partner and is accepted *)
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                `pa0:((B->complex)->complex)^2^2->complex`]
               LS_K3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                `pa0:((B->complex)->complex)^2^2->complex`]
               LS_K3_ACCEPTED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the relation of tables at pa0 *)
  USE_THEN "lift" (MP_TAC o SPECL
   [`pa0:((B->complex)->complex)^2^2->complex`;
    `cbd_split_arch_partner (k:A ring,l:B ring) h sg pa0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `cbd_split_arch_partner (k:A ring,l:B ring) h sg pa0` THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE]);;

(* ------------------------------------------------------------------------- *)
(* J1: the end chain. LT_DIHEDRAL_FORM at the type A.                        *)
(* ------------------------------------------------------------------------- *)

let cbdds_stage_a = INST_TYPE [`:A`,`:B`] LT_DIHEDRAL_FORM;;

let LT_DESCENT_STAR =
  let tL = `L:A ring` and te = `e:(A->A)->int^2^2` in
  let tK = `subfield_generated (L:A ring)
              (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`
  and tK6 = `subfield_generated (L:A ring)
               (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))`
  and tQr = `subfield_generated real_ring {}`
  and tSEED = `eigensystem_map lt_iota
                 (lt_lift_trace_seed (L:A ring) (e:(A->A)->int^2^2)
                    (lt_quat_h L e))`
  and tI = `I:A->A`
  and tquarter = `Cx(&1 / &4)` in
  let wt6 = `cbd_weight_type
               (subfield_generated (L:A ring)
                  (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))) (&0)`
  and wtK w = mk_comb(`cbd_weight_type
               (subfield_generated (L:A ring)
                  (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2))))`,w)
  and wtQ w = mk_comb(`cbd_weight_type (subfield_generated real_ring {})`,w) in
  let tab n a b chi ch = mk_pair(mk_pair(n,mk_pair(a,b)),mk_pair(chi,ch)) in
  let tOQr =
    `ring_carrier(ring_of_integers(subfield_generated real_ring {}))` in
  let dA = INST_TYPE [`:A`,`:B`] D12_DESCENT
  and cA = INST_TYPE [`:A`,`:B`] D12_CASIMIR
  and dR = INST_TYPE [`:real`,`:A`; `:A`,`:B`] D12_DESCENT
  and cR = INST_TYPE [`:real`,`:A`; `:A`,`:B`] D12_CASIMIR
  and sA = INST_TYPE [`:A`,`:B`] D12_SPHERICAL in
  let lemK = INST_TYPE [`:A`,`:B`] CBDDS_TABLE_BASE_CHANGE_AGREES
  and lemQ =
    INST_TYPE [`:real`,`:A`; `:A`,`:B`] CBDDS_TABLE_BASE_CHANGE_AGREES in
  let is_cyc th =
    try fst(dest_const(fst(strip_comb(concl th)))) = "cbd_cyclic_extension"
    with Failure _ -> false in
  prove
   (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> (lt_descent_star (L:A ring) e)`,
    MAP_EVERY X_GEN_TAC [tL; te] THEN DISCH_THEN(LABEL_TAC "hyp") THEN
    (* E1: the tower *)
    CBDDS_LT G1_TOWER (fun th ->
      let cs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC (butlast cs) THEN
      CBDDS_CHOOSE ["sg3"; "hq"; "sgq"] CBDDS_ASSUME (last cs)) THEN
    EVERY_ASSUM(fun th ->
      if is_cyc th
      then STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [cbd_cyclic_extension] th)
      else ALL_TAC) THEN
    (* the K-type of the seed table is in the family (for D12_CASIMIR) *)
    ASSUME_TAC(ISPEC tK6 CBDDS_WEIGHT_TYPE_ZERO_IN_KTYPES) THEN
    (* the dihedral form and the seed table over K6 *)
    CBDDS_LT cbdds_stage_a (CBDDS_CHOOSE ["N6"; "a6"; "b6"] CBDDS_ASSUME) THEN
    CBDDS_LT A1_SEED (fun th ->
      CBDDS_STEP (fun v -> [v "N6"; v "a6"; v "b6"]) th
       (CBDDS_CHOOSE ["xi6"; "ch6"] (fun th ->
          let cs = CONJUNCTS th in
          MAP_EVERY ASSUME_TAC (butlast cs) THEN
          LABEL_TAC "inv6" (last cs)))) THEN
    USE_THEN "inv6" (fun th ->
      CBDDS_STEP (fun v -> [v "sg3"]) th CBDDS_ASSUME) THEN
    (* E5, and the annihilator: simple and generic *)
    CBDDS_LT FIB_SIMPLE_K6 (fun th ->
      CBDDS_STEP (fun v -> [v "xi6"; v "ch6"]) th ASSUME_TAC) THEN
    CBDDS_LT AUX_GENERIC_K6 (fun th ->
      CBDDS_STEP (fun v -> [v "xi6"; v "ch6"]) th ASSUME_TAC) THEN
    (* E6 to E8: the cubic descent *)
    CBDDS_STEP (fun v -> [tK; tK6; tI; v "sg3"; v "xi6";
                        tSEED; wt6; v "ch6"]) dA
     (CBDDS_CHOOSE ["xiK"; "NK"; "aK"; "bK"; "wtK"; "chK"] (fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC cs THEN
        ASSUME_TAC(CONJUNCT1(REWRITE_RULE[cbd_norm_characters; IN_ELIM_THM]
                     (el 0 cs))) THEN
        ASSUME_TAC(MATCH_MP lemK (el 4 cs)))) THEN
    (* the central character over K is positive at infinity (ma1 E1) *)
    CBDDS_STEP (fun v -> [tK; tK6; tI; v "sg3"; v "xi6"; v "xiK"])
      (INST_TYPE [`:A`,`:B`] ORB_XI_POSITIVE) ASSUME_TAC THEN
    CBDDS_STEP (fun v -> [tK; tK6; tI; v "sg3"; v "xiK"; v "xi6";
                        mk_pair(v "NK",mk_pair(v "aK",v "bK"));
                        wtK(v "wtK"); v "chK";
                        tSEED; wt6; v "ch6"; tquarter]) cA
     ASSUME_TAC THEN
    (* the table over K has a bi-invariant factor with nonzero character *)
    CBDDS_STEP (fun v -> [tK; tK6; tI; v "sg3";
                        tab (v "NK") (v "aK") (v "bK") (wtK(v "wtK"))
                            (v "chK");
                        mk_pair(tSEED,mk_pair(wt6,v "ch6"))]) sA
     ASSUME_TAC THEN
    (* E9 to E11: the invariant table over K *)
    CBDDS_LT D12_B2 (fun th ->
      CBDDS_STEP (fun v -> [v "xiK"; v "NK"; v "aK"; v "bK"; v "wtK";
                          v "chK"]) th
       (CBDDS_CHOOSE ["xiK2"; "NK2"; "aK2"; "bK2"; "chK2"] (fun th ->
          let cs = CONJUNCTS th in
          MAP_EVERY ASSUME_TAC (butlast cs) THEN
          LABEL_TAC "invK" (last cs)))) THEN
    USE_THEN "invK" (fun th ->
      CBDDS_STEP (fun v -> [v "sgq"]) th CBDDS_ASSUME) THEN
    (* E12, and the annihilator over K *)
    CBDDS_LT FIB_SIMPLE_K (fun th ->
      CBDDS_STEP (fun v -> [v "xiK2"; v "NK2"; v "aK2"; v "bK2"; v "wtK";
                          v "chK2"]) th ASSUME_TAC) THEN
    CBDDS_LT AUX_GENERIC_K (fun th ->
      CBDDS_STEP (fun v -> [v "hq"; v "sgq"; v "xiK2"; v "NK2"; v "aK2";
                          v "bK2"; v "wtK"; v "chK2"]) th ASSUME_TAC) THEN
    (* E13, E14: the quadratic descent *)
    CBDDS_STEP (fun v -> [tQr; tK; v "hq"; v "sgq"; v "xiK2";
                        mk_pair(v "NK2",mk_pair(v "aK2",v "bK2"));
                        wtK(v "wtK"); v "chK2"]) dR
     (CBDDS_CHOOSE ["xiq"; "Nq"; "aq"; "bq"; "wtq"; "chq"] (fun th ->
        let cs = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC cs THEN
        ASSUME_TAC(CONJUNCT1(REWRITE_RULE[cbd_norm_characters; IN_ELIM_THM]
                     (el 0 cs))) THEN
        ASSUME_TAC(MATCH_MP lemQ (el 4 cs)))) THEN
    CBDDS_STEP (fun v -> [tQr; tK; v "hq"; v "sgq"; v "xiq"; v "xiK2";
                        mk_pair(v "Nq",mk_pair(v "aq",v "bq"));
                        wtQ(v "wtq"); v "chq";
                        mk_pair(v "NK2",mk_pair(v "aK2",v "bK2"));
                        wtK(v "wtK"); v "chK2"; tquarter]) cR
     ASSUME_TAC THEN
    (* E19, E20: the eigensystem over Q0 *)
    CBDDS_LT G1_BC (fun th ->
      CBDDS_STEP (fun v -> [v "hq"; v "sgq"; v "Nq"; v "aq"; v "bq";
                          v "NK2"; v "aK2"; v "bK2"]) th
       (CBDDS_CHOOSE ["N0"; "a0"; "b0"] (fun th ->
          let cs = CONJUNCTS th in
          MAP_EVERY ASSUME_TAC (butlast cs) THEN
          CBDDS_CHOOSE ["s0"] CBDDS_ASSUME (last cs)))) THEN
    (* E15 to E17 for the member c = 1 *)
    CBDDS_STEP (fun v -> [v "xiq"; v "Nq"; v "aq"; v "bq"; v "wtq"; v "chq";
                        tquarter]) END_OCCURS CBDDS_ASSUME THEN
    (* E18 and E15 to E17 for the member c = chi_-3 *)
    CBDDS_STEP (fun v -> [v "xiq"; v "Nq"; v "aq"; v "bq"; v "wtq"; v "chq";
                        tquarter]) END_TWIST3
     (CBDDS_CHOOSE ["xi3"; "N3"; "a3"; "b3"; "ch3"; "s3"] CBDDS_ASSUME) THEN
    CBDDS_STEP (fun v -> [v "xi3"; v "N3"; v "a3"; v "b3"; v "wtq"; v "ch3";
                        tquarter]) END_OCCURS CBDDS_ASSUME THEN
    (* E21: assembly *)
    REWRITE_TAC[lt_descent_star] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    W(fun gl -> let v = cbdds_fv gl in
                MAP_EVERY EXISTS_TAC [v "N0"; v "a0"; v "b0"]) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
       [W(fun gl -> let v = cbdds_fv gl in
                    MAP_EVERY EXISTS_TAC
                     [tOQr; v "aq"; v "bq"; v "s0"; v "wtq"]) THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN ASM_SIMP_TAC[];
        W(fun gl -> let v = cbdds_fv gl in
                    MAP_EVERY EXISTS_TAC
                     [tOQr; v "a3"; v "b3";
                      mk_binop `(UNION):(num->bool)->(num->bool)->(num->bool)`
                               (v "s0") (v "s3");
                      v "wtq"]) THEN
        ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
        ASM_SIMP_TAC[]]]);;

the_interface := cbd_descent_star_saved_interface;;
type_invention_error := cbd_descent_star_saved_tie;;
